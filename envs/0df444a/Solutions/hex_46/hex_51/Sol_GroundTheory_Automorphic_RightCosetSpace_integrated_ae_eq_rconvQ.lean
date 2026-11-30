-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.integrated_ae_eq_rconvQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:34:31.857922+00:00
-- url     : https://prove2.me/submissions/b1866994-73d1-438a-8fc8-7b776969a9f2

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_23.hex_fa.Thm_GroundTheory_Automorphic_RightCosetSpace_integrable_prod_rightMul
import Theorems.hex_cf.hex_7d.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_eq_integral
import Theorems.hex_10.hex_5e.Thm_GroundTheory_Automorphic_RightCosetSpace_integrable_rconvQ
import Theorems.hex_55.hex_3d.Thm_GroundTheory_Automorphic_MeasurablePartition_IsFine_mono
import Theorems.hex_18.hex_9a.Thm_GroundTheory_Automorphic_RightCosetSpace_coeFn_compactSupportToL1
import Theorems.hex_7a.hex_65.Thm_GroundTheory_Automorphic_RightCosetSpace_coeFn_rightRegularRep
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_43.hex_db.Thm_GroundTheory_Automorphic_UnitaryRep_inner_integrated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply


attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvCLM_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvQ_mk

set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G) [μ.IsMulLeftInvariant]
variable [IsFiniteMeasureOnCompacts μ]
variable [μ.IsMulRightInvariant] [IsFiniteMeasure (quotientMeasure Γ μ)]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (f : CompactlySupportedContinuousMap G ℂ)
    (φ : Lp ℂ 2 (quotientMeasure Γ μ)) :
    ((rightRegularRep Γ μ).integrated μ (UnitaryRep.ccToL1 μ f) φ : RightCosetSpace Γ → ℂ)
      =ᵐ[quotientMeasure Γ μ] rconvQ Γ μ f φ := by
  have hint := integrable_rconvQ Γ μ f φ
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ => ((Lp.memLp _).integrable one_le_two).integrableOn)
    (fun s _ _ => hint.integrableOn) fun s hs hμs => ?_
  rw [← L2.inner_indicatorConstLp_one hs hμs.ne, UnitaryRep.inner_integrated]
  have hcoef : ∀ g, ⟪indicatorConstLp 2 hs hμs.ne (1 : ℂ), rightRegularRep Γ μ g φ⟫_ℂ =
      ∫ x in s, φ (rightMul Γ g x) ∂quotientMeasure Γ μ := by
    intro g
    rw [L2.inner_indicatorConstLp_one]
    exact setIntegral_congr_ae hs ((coeFn_rightRegularRep Γ μ g φ).mono fun x hx _ => hx)
  have hFs : Integrable (uncurry fun (g : G) (x : RightCosetSpace Γ) => f g * φ (rightMul Γ g x))
      (μ.prod ((quotientMeasure Γ μ).restrict s)) := by
    have := (integrable_prod_rightMul Γ μ f φ).restrict (s := univ ×ˢ s)
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at this
  calc ∫ g, (UnitaryRep.ccToL1 μ f) g *
        ⟪indicatorConstLp 2 hs hμs.ne 1, rightRegularRep Γ μ g φ⟫_ℂ ∂μ
      = ∫ g, ∫ x in s, f g * φ (rightMul Γ g x) ∂quotientMeasure Γ μ ∂μ := by
        refine integral_congr_ae ((coeFn_compactSupportToL1 μ f).mono fun g hg => ?_)
        dsimp only
        rw [hg, hcoef, integral_const_mul]
    _ = ∫ x in s, ∫ g, f g * φ (rightMul Γ g x) ∂μ ∂quotientMeasure Γ μ := integral_integral_swap hFs
    _ = ∫ x in s, rconvQ Γ μ f φ x ∂quotientMeasure Γ μ := by simp_rw [rconvQ_eq_integral]
end GroundTheory.Automorphic.RightCosetSpace
