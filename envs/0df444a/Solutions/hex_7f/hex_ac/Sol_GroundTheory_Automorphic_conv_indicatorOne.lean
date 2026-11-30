-- Prove2me | solution 1 for GroundTheory.Automorphic.conv_indicatorOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:46:32.416373+00:00
-- url     : https://prove2.me/submissions/6ebf0145-6322-49b5-940e-615d222ea438

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Definitions.hex_a2.hex_bd.Def_GroundTheory_AutomorphicForms_KernelTraceComp
import Definitions.hex_cf.hex_95.Def_GroundTheory_AutomorphicForms_LocallyConstantCompact
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Theorems.hex_1f.hex_c6.Thm_GroundTheory_Automorphic_conv_apply
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_4e.hex_f9.Thm_GroundTheory_Automorphic_indicatorOne_apply
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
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
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply


attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply

set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
namespace GroundTheory.Automorphic
theorem _root_.solution (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (f : CompactlySupportedContinuousMap G ℂ) (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) (x : G) :
    conv μ f (indicatorOne K hK) x = (μ.real (K : Set G) : ℂ) * f x := by
  rw [conv_apply]
  have h : (fun g => f g * indicatorOne K hK (g⁻¹ * x)) =
      (x • (K : Set G)).indicator (fun _ => f x) := by
    funext g
    by_cases hg : g ∈ x • (K : Set G)
    · obtain ⟨k, hk, rfl⟩ := mem_smul_set.1 hg
      have hk' : (x • k)⁻¹ * x ∈ (K : Set G) := by
        rw [smul_eq_mul, mul_inv_rev, inv_mul_cancel_right]
        exact inv_mem hk
      rw [indicatorOne_apply, indicator_of_mem hk', indicator_of_mem hg, smul_eq_mul, hf x k hk,
        Pi.one_apply, mul_one]
    · have hx : g⁻¹ * x ∉ (K : Set G) := fun h => hg (mem_smul_set.2
        ⟨(g⁻¹ * x)⁻¹, inv_mem h, by rw [smul_eq_mul, mul_inv_rev, inv_inv, mul_inv_cancel_left]⟩)
      rw [indicatorOne_apply, indicator_of_notMem hx, indicator_of_notMem hg, mul_zero]
  rw [h, integral_indicator_const _ ((K.isOpen.smul x).measurableSet)]
  have hvol : μ.real (x • (K : Set G)) = μ.real (K : Set G) := by
    simp [Measure.real, measure_smul]
  rw [hvol, Complex.real_smul]
end GroundTheory.Automorphic
