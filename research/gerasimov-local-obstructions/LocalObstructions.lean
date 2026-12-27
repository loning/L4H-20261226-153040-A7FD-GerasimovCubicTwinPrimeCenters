import Local

namespace Gerasimov

private theorem mod_center (p m : ℕ) :
    gerasimovCenter m ≡ gerasimovCenter (m % p) [MOD p] := by
  have h := (Nat.mod_modEq m p).symm
  exact ((h.pow 3).mul_left 27).add (h.mul_left 3)

private theorem residue_test {p m r : ℕ} (hm : 1 ≤ m) (hmod : m % p = r) :
    (p ∣ gerasimovCenter m - 1 ↔ gerasimovCenter r % p = 1 % p) ∧
    (p ∣ gerasimovCenter m + 1 ↔ (gerasimovCenter r + 1) % p = 0) := by
  have h := mod_center p m
  rw [hmod] at h
  have hp (n : ℕ) : p ∣ n ↔ n % p = 0 := Nat.dvd_iff_mod_eq_zero
  have he : 1 ≤ gerasimovCenter m := by have x := center_large hm; omega
  constructor
  · rw [← Nat.modEq_iff_dvd' he]
    exact ⟨fun ha ↦ h.symm.trans ha.symm, fun hb ↦ (h.trans hb).symm⟩
  · exact ((h.add (Nat.ModEq.refl 1)).dvd_iff (dvd_refl p)).trans (hp _)

private def noHits (p : ℕ) : Prop :=
  ∀ r : Fin p,
    gerasimovCenter r.val % p ≠ 1 % p ∧ (gerasimovCenter r.val + 1) % p ≠ 0

private theorem noHits_check : noHits 2 ∧ noHits 3 ∧ noHits 5 ∧ noHits 7 ∧ noHits 19 := by
  unfold noHits
  decide +kernel

theorem small_prime_never_divides {m p : ℕ} (hm : 1 ≤ m)
    (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19) :
    ¬p ∣ gerasimovCenter m - 1 ∧ ¬p ∣ gerasimovCenter m + 1 := by
  have hn : noHits p := by
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact noHits_check.1
    · exact noHits_check.2.1
    · exact noHits_check.2.2.1
    · exact noHits_check.2.2.2.1
    · exact noHits_check.2.2.2.2
  have hpp : 0 < p := by rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide
  have hf := hn ⟨m % p, Nat.mod_lt m hpp⟩
  have ht := residue_test hm (rfl : m % p = m % p)
  exact ⟨fun h ↦ hf.1 (ht.1.mp h), fun h ↦ hf.2 (ht.2.mp h)⟩

theorem divisibility_at_eleven {m : ℕ} (hm : 1 ≤ m) :
    (11 ∣ gerasimovCenter m - 1 ↔ m % 11 = 3) ∧
    (11 ∣ gerasimovCenter m + 1 ↔ m % 11 = 8) := by
  have h : ∀ r : Fin 11,
      (gerasimovCenter r.val % 11 = 1 % 11 ↔ r.val = 3) ∧
      ((gerasimovCenter r.val + 1) % 11 = 0 ↔ r.val = 8) := by decide +kernel
  exact ⟨(residue_test hm rfl).1.trans (h ⟨m % 11, Nat.mod_lt m (by decide)⟩).1,
    (residue_test hm rfl).2.trans (h ⟨m % 11, Nat.mod_lt m (by decide)⟩).2⟩

theorem divisibility_at_thirteen {m : ℕ} (hm : 1 ≤ m) :
    (13 ∣ gerasimovCenter m - 1 ↔ m % 13 = 2) ∧
    (13 ∣ gerasimovCenter m + 1 ↔ m % 13 = 11) := by
  have h : ∀ r : Fin 13,
      (gerasimovCenter r.val % 13 = 1 % 13 ↔ r.val = 2) ∧
      ((gerasimovCenter r.val + 1) % 13 = 0 ↔ r.val = 11) := by decide +kernel
  exact ⟨(residue_test hm rfl).1.trans (h ⟨m % 13, Nat.mod_lt m (by decide)⟩).1,
    (residue_test hm rfl).2.trans (h ⟨m % 13, Nat.mod_lt m (by decide)⟩).2⟩

theorem simultaneous_composite_progression {m : ℕ} (hm : 1 ≤ m)
    (h : m % 143 = 102) :
    ¬ (gerasimovCenter m - 1).Prime ∧ ¬ (gerasimovCenter m + 1).Prime := by
  have h11 : m % 11 = 3 := by omega
  have h13 : m % 13 = 11 := by omega
  have hd11 := (divisibility_at_eleven hm).1.mpr h11
  have hd13 := (divisibility_at_thirteen hm).2.mpr h13
  have hl := center_large hm
  constructor
  · intro hp
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp).mp hd11
    omega
  · intro hp
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) hp).mp hd13
    omega

end Gerasimov

#print axioms Gerasimov.small_prime_never_divides
#print axioms Gerasimov.divisibility_at_eleven
#print axioms Gerasimov.divisibility_at_thirteen
#print axioms Gerasimov.simultaneous_composite_progression
