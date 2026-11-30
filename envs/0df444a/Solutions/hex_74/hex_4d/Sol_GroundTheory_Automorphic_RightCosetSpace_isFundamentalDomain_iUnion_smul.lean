-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.isFundamentalDomain_iUnion_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:44:26.295375+00:00
-- url     : https://prove2.me/submissions/a09ca685-82e8-4aba-85f7-95e0e65bcbb1

import Mathlib
import Definitions.hex_51.hex_c4.Def_GroundTheory_AutomorphicForms_KernelTrace
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Theorems.hex_c9.hex_41.Thm_GroundTheory_Automorphic_RightCosetSpace_mem_centralizerIn
import Theorems.hex_a6.hex_e8.Thm_GroundTheory_Automorphic_RightCosetSpace_conjOrbitFun_mk
import Theorems.hex_5d.hex_cf.Thm_P2M_GroundTheory_Automorphic_RightCosetSpace_mem_smul_set_iff__83e27deb45aa
import Theorems.hex_60.hex_59.Thm_GroundTheory_Automorphic_RightCosetSpace_eq_of_mul_mem_fundamentalDomain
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
omit [LocallyCompactSpace G] [T2Space G] [μ.IsHaarMeasure] [CompactSpace (RightCosetSpace Γ)]
  [μ.IsMulRightInvariant]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (γ : Γ) {δ : {γ' : Γ // IsConj γ γ'} → Γ}
    (hδ : ∀ i, (δ i)⁻¹ * γ * δ i = i.1) :
    IsFundamentalDomain (centralizerIn Γ γ)
      (⋃ i, ((δ i : Γ) : G) • fundamentalDomain Γ) μ := by
  refine IsFundamentalDomain.mk' (MeasurableSet.iUnion fun i =>
    (measurableSet_fundamentalDomain Γ).const_smul _).nullMeasurableSet fun x => ?_
  obtain ⟨η, hη, -⟩ := existsUnique_smul_mem_fundamentalDomain Γ x
  change (η : G) * x ∈ fundamentalDomain Γ at hη
  set i : {γ' : Γ // IsConj γ γ'} := ⟨η * γ * η⁻¹, isConj_iff.2 ⟨η, rfl⟩⟩ with hi_def
  have hi : ((δ i : G))⁻¹ * γ * δ i = η * γ * (η : G)⁻¹ := by
    have := congrArg Subtype.val (hδ i)
    push_cast at this
    rw [this]
    rfl
  have hmem : ((δ i : G) * η) ∈ centralizerIn Γ γ := by
    rw [mem_centralizerIn]
    refine ⟨Γ.mul_mem (δ i).2 η.2, ?_⟩
    calc ((δ i : G) * η)⁻¹ * γ * ((δ i : G) * η) = (η : G)⁻¹ * ((δ i : G)⁻¹ * γ * δ i) * η := by
          group
      _ = γ := by rw [hi]; group
  refine ⟨⟨_, hmem⟩, ?_, ?_⟩
  · refine mem_iUnion.2 ⟨i, ?_⟩
    rw [mem_smul_set_iff']
    change ((δ i : G))⁻¹ * (((δ i : G) * η) * x) ∈ _
    convert hη using 1
    group
  · rintro ⟨ε, hε⟩ hεx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hεx
    rw [mem_smul_set_iff'] at hj
    change ((δ j : G))⁻¹ * (ε * x) ∈ _ at hj
    have hεΓ : ε ∈ Γ := (mem_centralizerIn.1 hε).1
    have hη' : (δ j)⁻¹ * (⟨ε, hεΓ⟩ : Γ) = η :=
      eq_of_mul_mem_fundamentalDomain Γ (by push_cast; rw [mul_assoc]; exact hj) hη
    have hε' : ε = (δ j : G) * η := by
      have := congrArg Subtype.val hη'
      push_cast at this
      rw [← this]
      group
    have hc := (mem_centralizerIn.1 hε).2
    rw [hε'] at hc
    have hj1 : ((j.1 : Γ) : G) = (i.1 : G) := by
      have := congrArg Subtype.val (hδ j)
      push_cast at this
      rw [← this, hi_def]
      push_cast
      calc ((δ j : G))⁻¹ * γ * δ j
          = η * (((δ j : G) * η)⁻¹ * γ * ((δ j : G) * η)) * (η : G)⁻¹ := by group
        _ = η * γ * (η : G)⁻¹ := by rw [hc]
    have hji : j = i := Subtype.ext (Subtype.ext hj1)
    apply Subtype.ext
    change ε = (δ i : G) * η
    rw [hε', hji]
end GroundTheory.Automorphic.RightCosetSpace
