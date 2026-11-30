-- Prove2me | solution 1 for PI.GGConvScalarW.representation_conjugate_gamma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:02:41.646295+00:00
-- url     : https://prove2.me/submissions/9aa71143-396f-4387-a92d-fd60d0c76d9c

import Mathlib
import Definitions.hex_7f.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarConvolutionTrace_CardUNeZero
import Definitions.hex_6c.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarConvolutionTrace_Reindex
import Theorems.hex_c0.hex_df.Thm_PI_GGConvScalarW_representation_conjugation_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.GGConvScalarW
open Formalism.L2.SG.GGMirabolic Finset
namespace PI.GGConvScalarW
theorem _root_.solution : RepGamConj := by
  intro F _ _ k ψ₀ V _ _ π
  apply LinearMap.ext
  intro v
  have hR : ∀ y : GL (Fin k) F, ((π y⁻¹) ∘ₗ projQ ψ₀ π ∘ₗ π y) v =
      ∑ z, ((cardU F k : ℂ)⁻¹ * psiNat ψ₀ (y * z * y⁻¹)) • π z v := by
    intro y
    simp only [projQ, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      map_smul, map_sum]
    rw [← Equiv.sum_comp (MulAut.conj y).toEquiv, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply]
    rw [representation_conjugation_apply, smul_smul]
  simp only [repGam, gam, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_congr rfl fun y _ => hR y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum, Finset.sum_smul]
end PI.GGConvScalarW
