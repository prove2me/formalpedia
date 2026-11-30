-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.exists_bound_tsum_norm_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:36:22.037245+00:00
-- url     : https://prove2.me/submissions/6b195514-476f-44d7-88be-d77fef6afcd3

import Mathlib
import Definitions.hex_51.hex_c4.Def_GroundTheory_AutomorphicForms_KernelTrace
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Theorems.hex_af.hex_04.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_comp_left
import Theorems.hex_31.hex_1d.Thm_GroundTheory_Automorphic_IsTraceClass_comp_left
import Theorems.hex_76.hex_99.Thm_GroundTheory_Automorphic_RightCosetSpace_finite_support_automorphicKernel
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk



set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
variable [CompactSpace (RightCosetSpace Γ)]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (f : CompactlySupportedContinuousMap G ℂ) :
    ∃ M : ℝ, ∀ x : G, ∑' γ : Γ, ‖f (x⁻¹ * γ * x)‖ ≤ M := by
  let fa : CompactlySupportedContinuousMap G ℂ :=
    { toFun := fun x => ((‖f x‖ : ℝ) : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp (continuous_norm.comp f.continuous)
      hasCompactSupport' := f.hasCompactSupport.norm.comp_left Complex.ofReal_zero }
  refine ⟨‖quotientKernelC Γ fa‖, fun x => ?_⟩
  have h1 : ((∑' γ : Γ, ‖f (x⁻¹ * γ * x)‖ : ℝ) : ℂ) =
      quotientKernelC Γ fa (mk Γ x, mk Γ x) := by
    rw [quotientKernelC_apply, quotientKernel_mk,
      ← tsum_eq_finsum (L := SummationFilter.unconditional Γ) (finite_support_automorphicKernel Γ fa (x, x))]
    exact Complex.ofReal_tsum (L := SummationFilter.unconditional Γ) (fun γ : Γ => ‖f (x⁻¹ * γ * x)‖)
  calc ∑' γ : Γ, ‖f (x⁻¹ * γ * x)‖ = ‖((∑' γ : Γ, ‖f (x⁻¹ * γ * x)‖ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun γ : Γ => norm_nonneg (f (x⁻¹ * γ * x)))]
    _ ≤ ‖quotientKernelC Γ fa‖ := by
        rw [h1]
        exact (quotientKernelC Γ fa).norm_coe_le_norm _
end GroundTheory.Automorphic.RightCosetSpace
