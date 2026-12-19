-- Prove2me | solution 1 for PriorAgnosticAgg.RegCI_known01_fAlpha_family_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:34:55.128938+00:00
-- url     : https://prove2.me/submissions/e796d0d5-1e3d-498c-94a7-06551eea5571

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_af.hex_12.Thm_PriorAgnosticAgg_binRegret_le_Reg_two
import Theorems.hex_a6.hex_04.Thm_PriorAgnosticAgg_binRegret_fAlpha_known_family_ge

universe u

open PriorAgnosticAgg in
theorem solution :
    (((2259/100000 : ℝ)) : EReal) ≤
      ⨅ α ∈ Set.Icc (0:ℝ) 1, Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  obtain ⟨lam, a, b, hl, ha, hb, hfam⟩ := binRegret_fAlpha_known_family_ge
  refine le_iInf₂ fun α hα => ?_
  have h := binRegret_le_Reg_two.{u} (fAlpha α) 0 1 (by norm_num [IsStatePair]) lam a b 1 1
    hl ha hb (by norm_num) (by norm_num)
  refine le_trans (EReal.coe_le_coe_iff.mpr (hfam α hα)) (le_trans h ?_)
  unfold Reg
  exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : J.IsCI ∧ J.θ₁ = 0 ∧ J.θ₂ = 1) =>
    ((regret (fAlpha α) J : ℝ) : EReal)) I ⟨hI.1, hI.2.1, hI.2.2.1⟩
