-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.quotientKernel_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:34:01.063004+00:00
-- url     : https://prove2.me/submissions/a4b8757e-3bbb-43e1-a2ad-753c9231d676

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Definitions.hex_a2.hex_bd.Def_GroundTheory_AutomorphicForms_KernelTraceComp
import Definitions.hex_cf.hex_95.Def_GroundTheory_AutomorphicForms_LocallyConstantCompact
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Theorems.hex_1f.hex_c6.Thm_GroundTheory_Automorphic_conv_apply
import Theorems.hex_9e.hex_7a.Thm_GroundTheory_Automorphic_RightCosetSpace_finite_setOf_mem_of_isCompact
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_60.hex_b4.Thm_GroundTheory_Automorphic_RightCosetSpace_integral_mul_rightMul_eq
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



set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (f₁ f₂ : CompactlySupportedContinuousMap G ℂ)
    (x z : RightCosetSpace Γ) :
    quotientKernel Γ (conv μ f₁ f₂) (x, z) =
      ∫ y, quotientKernel Γ f₁ (x, y) * quotientKernel Γ f₂ (y, z) ∂quotientMeasure Γ μ := by
  obtain ⟨a, rfl⟩ := mk_surjective Γ x
  obtain ⟨b, rfl⟩ := mk_surjective Γ z
  let φ : C(RightCosetSpace Γ, ℂ) :=
    ⟨fun y => quotientKernel Γ f₂ (y, mk Γ b),
      (continuous_quotientKernel Γ f₂).comp (continuous_id.prodMk continuous_const)⟩
  have hφ := integral_mul_rightMul_eq Γ μ f₁ φ (mk Γ a)
  simp only [φ, ContinuousMap.coe_mk] at hφ
  rw [← hφ]

  set C : Set G := a • ((tsupport f₁ * tsupport f₂) * {b⁻¹}) with hC
  have hCc : IsCompact C :=
    ((f₁.hasCompactSupport.mul f₂.hasCompactSupport).mul isCompact_singleton).smul a
  have hfin := finite_setOf_mem_of_isCompact Γ hCc
  set S := hfin.toFinset
  have hmem : ∀ δ : Γ, (∃ g, f₁ g * f₂ (g⁻¹ * (a⁻¹ * δ * b)) ≠ 0) → δ ∈ S := by
    rintro δ ⟨g, hg⟩
    rw [Finite.mem_toFinset]
    have h1 : g ∈ tsupport f₁ := subset_tsupport _ (left_ne_zero_of_mul hg)
    have h2 : g⁻¹ * (a⁻¹ * δ * b) ∈ tsupport f₂ := subset_tsupport _ (right_ne_zero_of_mul hg)
    refine ⟨(a⁻¹ * δ * b) * b⁻¹, ⟨a⁻¹ * δ * b, ⟨g, h1, _, h2, by group⟩, b⁻¹, rfl, rfl⟩, ?_⟩
    simp only [smul_eq_mul]
    group
  have hsupp' : (support fun δ : Γ => conv μ f₁ f₂ (a⁻¹ * δ * b)) ⊆ S := by
    intro δ hδ
    rw [mem_support, conv_apply] at hδ
    by_contra hS
    exact hδ (integral_eq_zero_of_ae (Eventually.of_forall fun g => by
      by_contra h
      exact hS (hmem δ ⟨g, h⟩)))
  have hint : ∀ δ : Γ, Integrable (fun g => f₁ g * f₂ (g⁻¹ * (a⁻¹ * δ * b))) μ := fun δ =>
    (by fun_prop : Continuous fun g => f₁ g * f₂ (g⁻¹ * (a⁻¹ * δ * b))).integrable_of_hasCompactSupport
      f₁.hasCompactSupport.mul_right
  rw [quotientKernel_mk, finsum_eq_sum_of_support_subset _ hsupp']
  simp only [conv_apply]
  rw [← integral_finsetSum _ fun δ _ => hint δ]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [rightMul_mk, quotientKernel_mk]
  by_cases hg : f₁ g = 0
  · simp [hg]
  rw [finsum_eq_sum_of_support_subset _ (s := S) ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun δ _ => ?_
    congr 2
    group
  · intro δ hδ
    refine hmem δ ⟨g, mul_ne_zero hg ?_⟩
    rw [mem_support] at hδ
    have : g⁻¹ * (a⁻¹ * δ * b) = (a * g)⁻¹ * δ * b := by group
    rwa [this]
end GroundTheory.Automorphic.RightCosetSpace
