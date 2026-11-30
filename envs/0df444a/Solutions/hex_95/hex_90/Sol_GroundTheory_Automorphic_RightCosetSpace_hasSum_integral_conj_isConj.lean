-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.hasSum_integral_conj_isConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:00:20.034297+00:00
-- url     : https://prove2.me/submissions/65f2b93e-18ee-4588-a812-c34b11c7a9eb

import Mathlib
import Definitions.hex_51.hex_c4.Def_GroundTheory_AutomorphicForms_KernelTrace
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Theorems.hex_a6.hex_e8.Thm_GroundTheory_Automorphic_RightCosetSpace_conjOrbitFun_mk
import Theorems.hex_10.hex_17.Thm_GroundTheory_Automorphic_RightCosetSpace_setIntegral_smul_set
import Theorems.hex_97.hex_3f.Thm_GroundTheory_Automorphic_RightCosetSpace_measure_fundamentalDomain_lt_top
import Theorems.hex_4e.hex_03.Thm_GroundTheory_Automorphic_RightCosetSpace_integrableOn_conj
import Theorems.hex_b8.hex_20.Thm_GroundTheory_Automorphic_RightCosetSpace_summable_integral_norm_conj
import Theorems.hex_5d.hex_cf.Thm_P2M_GroundTheory_Automorphic_RightCosetSpace_mem_smul_set_iff__83e27deb45aa
import Theorems.hex_60.hex_59.Thm_GroundTheory_Automorphic_RightCosetSpace_eq_of_mul_mem_fundamentalDomain
import Theorems.hex_74.hex_4d.Thm_GroundTheory_Automorphic_RightCosetSpace_isFundamentalDomain_iUnion_smul
import Theorems.hex_6c.hex_6d.Thm_GroundTheory_Automorphic_RightCosetSpace_integral_quotientMeasure
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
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
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply


attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.conjOrbitFun_mk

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
omit [μ.IsMulRightInvariant]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (f : CompactlySupportedContinuousMap G ℂ) (γ : Γ) :
    HasSum (fun i : {γ' : Γ // IsConj γ γ'} =>
        ∫ x in fundamentalDomain Γ, f (x⁻¹ * (i.1 : G) * x) ∂μ)
      (∫ x, conjOrbitFun (centralizerIn Γ γ) (centralizerIn_le_centralizer Γ γ) f x
        ∂quotientMeasure (centralizerIn Γ γ) μ) := by
  classical
  have hδ : ∀ i : {γ' : Γ // IsConj γ γ'}, ∃ d : Γ, d⁻¹ * γ * d = i.1 := fun i => by
    obtain ⟨c, hc⟩ := isConj_iff.1 i.2
    exact ⟨c⁻¹, by rw [inv_inv]; exact hc⟩
  choose δ hδ using hδ
  set E : {γ' : Γ // IsConj γ γ'} → Set G := fun i => ((δ i : Γ) : G) • fundamentalDomain Γ
    with hE
  have hD := (measure_fundamentalDomain_lt_top Γ μ).ne
  have hEm : ∀ i, MeasurableSet (E i) := fun i =>
    (measurableSet_fundamentalDomain Γ).const_smul _
  have hEμ : ∀ i, μ (E i) ≠ ∞ := fun i => by rw [hE]; dsimp only; rw [measure_smul]; exact hD
  have hdisj : Pairwise (Disjoint on E) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro y hi hj
    rw [hE, mem_smul_set_iff'] at hi hj
    have h := eq_of_mul_mem_fundamentalDomain Γ (η₁ := (δ i)⁻¹) (η₂ := (δ j)⁻¹)
      (by push_cast; exact hi) (by push_cast; exact hj)
    apply hij
    rw [inv_inj] at h
    apply Subtype.ext
    rw [← hδ i, ← hδ j, h]
  have hconj : ∀ (i : {γ' : Γ // IsConj γ γ'}) (x : G),
      ((δ i : G) * x)⁻¹ * γ * ((δ i : G) * x) = x⁻¹ * (i.1 : G) * x := by
    intro i x
    have := congrArg Subtype.val (hδ i)
    push_cast at this
    rw [← this]
    group
  have hterm : ∀ i, ∫ x in E i, f (x⁻¹ * (γ : G) * x) ∂μ =
      ∫ x in fundamentalDomain Γ, f (x⁻¹ * (i.1 : G) * x) ∂μ := by
    intro i
    rw [hE]
    dsimp only
    rw [setIntegral_smul_set μ]
    simp_rw [hconj]
  have hnorm : ∀ i, ∫ x in E i, ‖f (x⁻¹ * (γ : G) * x)‖ ∂μ =
      ∫ x in fundamentalDomain Γ, ‖f (x⁻¹ * (i.1 : G) * x)‖ ∂μ := by
    intro i
    rw [hE]
    dsimp only
    rw [setIntegral_smul_set μ]
    simp_rw [hconj]
  have hint : IntegrableOn (fun x => f (x⁻¹ * (γ : G) * x)) (⋃ i, E i) μ := by
    refine integrableOn_iUnion_of_summable_integral_norm
      (fun i => integrableOn_conj μ f _ (hEμ i)) ?_
    simp_rw [hnorm]
    exact (summable_integral_norm_conj Γ μ f).comp_injective Subtype.val_injective
  have h1 := hasSum_integral_iUnion hEm hdisj hint
  simp_rw [hterm] at h1
  have hq : ∫ x, conjOrbitFun (centralizerIn Γ γ) (centralizerIn_le_centralizer Γ γ) f x
        ∂quotientMeasure (centralizerIn Γ γ) μ = ∫ x in ⋃ i, E i, f (x⁻¹ * (γ : G) * x) ∂μ := by
    rw [integral_quotientMeasure, IsFundamentalDomain.setIntegral_eq
      (isFundamentalDomain_fundamentalDomain _ μ) (isFundamentalDomain_iUnion_smul Γ μ γ hδ)]
    · rfl
    · intro g x
      simp only [mk_smul]
  rw [hq]
  exact h1
end GroundTheory.Automorphic.RightCosetSpace
