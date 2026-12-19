-- Prove2me | solution 1 for PriorAgnosticAgg.Reg_known01_kong_family_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:05:47.33165+00:00
-- url     : https://prove2.me/submissions/d0c4cd4f-1499-4014-9443-13aa5d6af5a7

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_af.hex_12.Thm_PriorAgnosticAgg_binRegret_le_Reg_two
import Theorems.hex_de.hex_1e.Thm_PriorAgnosticAgg_binRegret_kong_known_ge

universe u

open PriorAgnosticAgg in
theorem solution :
    (((2599/100000 : ℝ)) : EReal) ≤
      ⨅ l ∈ Set.Iic (1:ℝ), Reg.{u} (fun x₁ x₂ : ℝ =>
          (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
            ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  refine le_iInf₂ fun l hl => ?_
  have h := binRegret_le_Reg_two.{u} (fun x₁ x₂ : ℝ =>
          (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
            ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) 0 1 (by norm_num [IsStatePair]) (22/25) 0 (953/1000)
    1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine le_trans (EReal.coe_le_coe_iff.mpr (binRegret_kong_known_ge l hl)) (le_trans h ?_)
  unfold Reg
  exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : J.IsCI ∧ J.θ₁ = 0 ∧ J.θ₂ = 1) =>
    ((regret (fun x₁ x₂ : ℝ =>
          (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
            ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) J : ℝ) : EReal)) I ⟨hI.1, hI.2.1, hI.2.2.1⟩
