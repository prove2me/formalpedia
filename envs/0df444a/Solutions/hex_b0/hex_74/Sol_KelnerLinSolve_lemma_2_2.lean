-- Prove2me | solution 1 for KelnerLinSolve.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:15:18.034351+00:00
-- url     : https://prove2.me/submissions/fd364e29-7c60-42ff-829c-2573dd15ba67

import Mathlib
import Definitions.hex_28.hex_28.Def_KelnerLinSolve_dixonRes

set_option autoImplicit false

open Matrix KelnerLinSolve

private theorem abs_le_of_natAbs_le_p2m (z : ℤ) (w : ℕ) (h : z.natAbs ≤ w) :
    |z| ≤ (w : ℤ) := by
  simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr h)

private theorem natAbs_le_of_abs_le_p2m (z : ℤ) (w : ℕ) (h : |z| ≤ (w : ℤ)) :
    z.natAbs ≤ w := by
  apply Int.ofNat_le.mp
  simpa only [Int.natCast_natAbs] using h

theorem solution {n : ℕ} (M C : Matrix (Fin n) (Fin n) ℤ) (R : ℤ) (b : Fin n → ℤ)
    (hR : 2 ≤ R) (hMC : ∀ i j, R ∣ (M * C - 1) i j) :
    ∀ j : ℕ, supNormZ (dixonRes M C R b j) ≤ max (supNormZ b) (rowSumNorm M) := by
  let W : ℕ := max (supNormZ b) (rowSumNorm M)
  have hRpos : 0 < R := lt_of_lt_of_le (by decide : (0 : ℤ) < 2) hR
  have hRone : 0 ≤ R - 1 := sub_nonneg.mpr (le_trans (by decide : (1 : ℤ) ≤ 2) hR)
  change ∀ j : ℕ, supNormZ (dixonRes M C R b j) ≤ W
  intro j
  induction j with
  | zero =>
      exact le_max_left (supNormZ b) (rowSumNorm M)
  | succ j ih =>
      let bi : Fin n → ℤ := dixonRes M C R b j
      let d : Fin n → ℤ := dixonDigitOf C R bi
      have hd0 (k : Fin n) : 0 ≤ d k := Int.emod_nonneg _ (ne_of_gt hRpos)
      have hd1 (k : Fin n) : d k ≤ R - 1 :=
        Int.le_sub_one_of_lt (Int.emod_lt_of_pos _ hRpos)
      apply Finset.sup_le
      intro i hi
      change ((bi i - (M *ᵥ d) i) / R).natAbs ≤ W
      have hbiNat : (bi i).natAbs ≤ W :=
        le_trans (Finset.le_sup (s := Finset.univ) (f := fun k : Fin n => (bi k).natAbs)
          (Finset.mem_univ i)) ih
      have hbi : |bi i| ≤ (W : ℤ) := abs_le_of_natAbs_le_p2m _ _ hbiNat
      have hrowNat : (∑ k, (M i k).natAbs) ≤ W :=
        le_trans (Finset.le_sup (s := Finset.univ) (f := fun r : Fin n => ∑ k, (M r k).natAbs)
          (Finset.mem_univ i)) (le_max_right (supNormZ b) (rowSumNorm M))
      have hrow : (∑ k, |M i k|) ≤ (W : ℤ) := by
        have h := Int.ofNat_le.mpr hrowNat
        simpa only [Nat.cast_sum, Int.natCast_natAbs] using h
      have hprod : |(M *ᵥ d) i| ≤ (W : ℤ) * (R - 1) := by
        calc
          |(M *ᵥ d) i| = |∑ k, M i k * d k| := rfl
          _ ≤ ∑ k, |M i k * d k| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k, |M i k| * d k := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [abs_mul, abs_of_nonneg (hd0 k)]
          _ ≤ ∑ k, |M i k| * (R - 1) := by
            apply Finset.sum_le_sum
            intro k hk
            exact mul_le_mul_of_nonneg_left (hd1 k) (abs_nonneg _)
          _ = (∑ k, |M i k|) * (R - 1) := (Finset.sum_mul _ _ _).symm
          _ ≤ (W : ℤ) * (R - 1) := mul_le_mul_of_nonneg_right hrow hRone
      have hnum : |bi i - (M *ᵥ d) i| ≤ (W : ℤ) * R := by
        calc
          |bi i - (M *ᵥ d) i| ≤ |bi i| + |(M *ᵥ d) i| := by
            simpa only [sub_zero, zero_sub, abs_neg] using (abs_sub_le (bi i) 0 ((M *ᵥ d) i))
          _ ≤ (W : ℤ) + (W : ℤ) * (R - 1) := add_le_add hbi hprod
          _ = (W : ℤ) * R := by
            rw [Int.mul_sub, Int.mul_one, ← Int.add_sub_assoc, Int.add_comm (W : ℤ), Int.add_sub_cancel]
      have hlo : -(W : ℤ) ≤ (bi i - (M *ᵥ d) i) / R := by
        apply (Int.le_ediv_iff_mul_le hRpos).mpr
        simpa only [neg_mul] using (abs_le.mp hnum).1
      have hhi : (bi i - (M *ᵥ d) i) / R ≤ (W : ℤ) := by
        apply (Int.ediv_le_iff_le_mul hRpos).mpr
        exact lt_of_le_of_lt (abs_le.mp hnum).2 (lt_add_of_pos_right _ hRpos)
      exact natAbs_le_of_abs_le_p2m _ _ (abs_le.mpr ⟨hlo, hhi⟩)
