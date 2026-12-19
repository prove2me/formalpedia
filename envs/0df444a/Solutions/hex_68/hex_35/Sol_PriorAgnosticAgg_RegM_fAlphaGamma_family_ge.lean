-- Prove2me | solution 1 for PriorAgnosticAgg.RegM_fAlphaGamma_family_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:22:24.405825+00:00
-- url     : https://prove2.me/submissions/cbdb997c-46dc-4b11-acee-7e0c5142da80

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma
import Theorems.hex_98.hex_6b.Thm_PriorAgnosticAgg_binRegret_le_RegM_mean
import Theorems.hex_b5.hex_ab.Thm_PriorAgnosticAgg_binRegret_fAlphaGamma_family_ge

universe u

open PriorAgnosticAgg in
theorem solution :
    (((2276/100000 : ℝ)) : EReal) ≤
      ⨅ α ∈ Set.Icc (0:ℝ) 1, ⨅ γ : ℝ,
        RegM.{u} (fun P₁ _ => fAlphaGamma α γ (∫ x, x ∂P₁)) Instance.IsCI := by
  obtain ⟨θ₂, lam, v, h0, h1, hl, hv, _, hfam⟩ := binRegret_fAlphaGamma_family_ge
  refine le_iInf₂ fun α hα => le_iInf fun γ => ?_
  have h := binRegret_le_RegM_mean.{u} (fun μ => fAlphaGamma α γ μ) 0 θ₂ ⟨le_rfl, h0, h1⟩ lam 0 v 0 v
    hl ⟨le_rfl, zero_le_one⟩ hv ⟨le_rfl, zero_le_one⟩ hv
  refine le_trans (EReal.coe_le_coe_iff.mpr ((by norm_num : (2276/100000:ℝ) = 569/25000).trans_le (hfam α hα γ))) (le_trans h ?_)
  unfold RegM
  exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : J.IsCI) =>
    ((regretM (fun P₁ _ => fAlphaGamma α γ (∫ x, x ∂P₁)) J : ℝ) : EReal)) I hI.1
