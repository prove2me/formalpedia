-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.integrated_rightRegularRep_eq_kernelOperator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:27:51.250133+00:00
-- url     : https://prove2.me/submissions/2e367bcb-a8ca-4992-836d-6a520f88993c

import Mathlib
import Definitions.hex_67.hex_a7.Def_GroundTheory_AutomorphicForms_QuotientRightRegular
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_d9.hex_70.Thm_GroundTheory_Automorphic_RightCosetSpace_inner_integrated_toLp
import Theorems.hex_0d.hex_9d.Thm_GroundTheory_Automorphic_RightCosetSpace_inner_kernelOperator_toLp
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply


attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk

set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal InnerProductSpace ComplexConjugate Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] (Γ : Subgroup G)
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [DiscreteTopology Γ]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]
variable [CompactSpace (RightCosetSpace Γ)]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (f : CompactlySupportedContinuousMap G ℂ) :
    (rightRegularRep Γ μ).integrated μ (UnitaryRep.ccToL1 μ f) = kernelOperator Γ μ f := by
  set ν := quotientMeasure Γ μ
  have hD : DenseRange (ContinuousMap.toLp 2 ν ℂ : C(RightCosetSpace Γ, ℂ) →L[ℂ] Lp ℂ 2 ν) :=
    ContinuousMap.toLp_denseRange ℂ ν ℂ ENNReal.ofNat_ne_top
  have h2 : ∀ φ : C(RightCosetSpace Γ, ℂ),
      (rightRegularRep Γ μ).integrated μ (UnitaryRep.ccToL1 μ f) (ContinuousMap.toLp 2 ν ℂ φ) =
        kernelOperator Γ μ f (ContinuousMap.toLp 2 ν ℂ φ) := fun φ =>
    ext_inner_left ℂ fun w => hD.induction_on w
      (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
      fun ψ => by rw [inner_integrated_toLp, inner_kernelOperator_toLp]
  refine ContinuousLinearMap.ext fun v => ?_
  exact congrFun (hD.equalizer (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (funext h2)) v
end GroundTheory.Automorphic.RightCosetSpace
