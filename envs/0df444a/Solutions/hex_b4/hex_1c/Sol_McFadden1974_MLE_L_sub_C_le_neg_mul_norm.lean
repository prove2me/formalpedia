-- Prove2me | solution 1 for McFadden1974.MLE.L_sub_C_le_neg_mul_norm
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:53.474902+00:00
-- url     : https://prove2.me/submissions/22b5d2ae-add0-4b48-97c7-da3502c32aa7

import Mathlib
import Definitions.hex_bd.hex_67.Def_McFadden1974_MLE_Model
import Definitions.hex_da.hex_d8.Def_McFadden1974_MLE_Axioms

open McFadden1974.MLE
open scoped RealInnerProductSpace

theorem solution
    {K : ℕ} (d : Data K) (h5 : d.Axiom5) (h6 : d.Axiom6) (bstar : ℝ) (hbpos : 0 < bstar)
    (hb : ∀ γ : EuclideanSpace ℝ (Fin K), ‖γ‖ = 1 → bstar ≤ d.b γ)
    (θ : EuclideanSpace ℝ (Fin K)) :
    d.L θ - d.C ≤ -bstar * ‖θ‖ := by
  let T (n : Fin d.N) (i : Fin (d.J n)) :=
    (d.S n i : ℝ) * Real.log (∑ j, Real.exp ⟪d.z n j - d.z n i, θ⟫)
  have hterm (n : Fin d.N) (i j : Fin (d.J n)) :
      (d.S n i : ℝ) * ⟪d.z n j - d.z n i, θ⟫ ≤ T n i := by
    have he : Real.exp ⟪d.z n j - d.z n i, θ⟫ ≤
        ∑ k, Real.exp ⟪d.z n k - d.z n i, θ⟫ :=
      Finset.single_le_sum (f := fun k => Real.exp ⟪d.z n k - d.z n i, θ⟫)
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j)
    have hl := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp] at hl
    exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
  have hT (n : Fin d.N) (i : Fin (d.J n)) : 0 ≤ T n i := by
    simpa only [sub_self, inner_zero_left, mul_zero] using hterm n i i
  have hrow (n : Fin d.N) : 0 ≤ ∑ i, T n i :=
    Finset.sum_nonneg fun i _ => hT n i
  have hsum : 0 ≤ ∑ n, ∑ i, T n i := Finset.sum_nonneg fun n _ => hrow n
  change d.C - (∑ n, ∑ i, T n i) - d.C ≤ -bstar * ‖θ‖
  rw [sub_right_comm, sub_self, zero_sub, neg_mul, neg_le_neg_iff]
  by_cases hθ : θ = 0
  · rw [hθ, norm_zero, mul_zero]
    exact hsum
  have hp := norm_pos_iff.mpr hθ
  apply (le_div_iff₀ hp).mp
  refine (hb _ (NormedSpace.norm_normalize hθ)).trans ?_
  unfold Data.b
  refine Real.iSup_le ?_ (div_nonneg hsum hp.le)
  rintro ⟨n, i, j⟩
  apply (le_div_iff₀ hp).mpr
  rw [mul_assoc, mul_comm _ ‖θ‖, ← real_inner_smul_right, NormedSpace.norm_smul_normalize]
  exact (hterm n i j).trans <|
    (Finset.single_le_sum (fun k _ => hT n k) (Finset.mem_univ i)).trans <|
      Finset.single_le_sum (fun m _ => hrow m) (Finset.mem_univ n)
