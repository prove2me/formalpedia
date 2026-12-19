-- Prove2me | solution 1 for PriorAgnosticAgg.RegM_kong_family_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:20:09.272485+00:00
-- url     : https://prove2.me/submissions/1b3199e8-64af-49c0-88fb-4d1209f1bbda

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
import Theorems.hex_98.hex_6b.Thm_PriorAgnosticAgg_binRegret_le_RegM_mean
import Theorems.hex_38.hex_1c.Thm_PriorAgnosticAgg_binRegret_kong_known_marginal_family_ge

universe u

open PriorAgnosticAgg in
theorem solution :
    (((385/10000 : ℝ)) : EReal) ≤
      ⨅ l ∈ Set.Icc (0:ℝ) 1, RegM.{u} (fun P₁ _ => fun x₁ x₂ =>
          (1 - ∫ x, x ∂P₁) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - ∫ x, x ∂P₁) ^ (2 * l - 1) * x₁ * x₂ + (∫ x, x ∂P₁) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) Instance.IsCI := by
  refine le_iInf₂ fun l hl => ?_
  have h := binRegret_le_RegM_mean.{u} (fun μ x₁ x₂ : ℝ => (1 - μ) ^ (2 * l - 1) * x₁ * x₂ /
      ((1 - μ) ^ (2 * l - 1) * x₁ * x₂ + μ ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) (13/40) 1 (by norm_num [IsStatePair]) (9/20) (7/8) 0 (1/8) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine le_trans (EReal.coe_le_coe_iff.mpr ((by norm_num : (385/10000:ℝ) = 77/2000).trans_le (binRegret_kong_known_marginal_family_ge l hl))) (le_trans h ?_)
  unfold RegM
  exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : J.IsCI) =>
    ((regretM (fun P₁ _ => fun x₁ x₂ =>
          (1 - ∫ x, x ∂P₁) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - ∫ x, x ∂P₁) ^ (2 * l - 1) * x₁ * x₂ + (∫ x, x ∂P₁) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) J : ℝ) : EReal)) I hI.1
