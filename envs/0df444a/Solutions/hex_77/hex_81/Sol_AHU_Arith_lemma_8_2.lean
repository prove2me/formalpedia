-- Prove2me | solution 1 for AHU.Arith.lemma_8_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:49:17.360277+00:00
-- url     : https://prove2.me/submissions/addf855d-d16e-4727-93b6-7d4c926a76da

import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.RingTheory.Coprime.Lemmas

set_option autoImplicit false

theorem solution (k : ℕ) (p : Fin k → ℤ) (hpos : ∀ i, 0 < p i)
    (hcop : Pairwise fun i j => IsCoprime (p i) (p j))
    (d : Fin k → ℤ)
    (hd : ∀ i, d i * (∏ j ∈ Finset.univ.erase i, p j) ≡ 1 [ZMOD p i])
    (hd_range : ∀ i, 0 ≤ d i ∧ d i < p i) (u : ℤ) :
    u ≡ ∑ i, (∏ j ∈ Finset.univ.erase i, p j) * d i * (u % p i)
      [ZMOD ∏ i, p i] := by
  apply Int.modEq_iff_dvd.mpr
  apply Fintype.prod_dvd_of_coprime hcop
  intro i
  apply Int.ModEq.dvd
  apply Int.ModEq.symm
  have hs :
      (∑ j, (∏ t ∈ Finset.univ.erase j, p t) * d j * (u % p j)) ≡
        (∏ t ∈ Finset.univ.erase i, p t) * d i * (u % p i) [ZMOD p i] := by
    apply Int.sum_modEq_single (by simp)
    intro j _ hji
    have hp : p i ∣ ∏ t ∈ Finset.univ.erase j, p t :=
      Finset.dvd_prod_of_mem p (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩)
    exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp (d j)) (u % p j)).modEq_zero_int
  apply hs.trans
  have hi : (∏ t ∈ Finset.univ.erase i, p t) * d i * (u % p i) ≡
      u % p i [ZMOD p i] := by
    simpa only [mul_comm (d i), one_mul] using (hd i).mul_right (u % p i)
  exact hi.trans (Int.mod_modEq u (p i))

