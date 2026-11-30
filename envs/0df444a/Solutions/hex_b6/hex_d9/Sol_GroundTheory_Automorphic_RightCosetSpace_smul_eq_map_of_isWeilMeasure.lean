-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.smul_eq_map_of_isWeilMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:31:49.300688+00:00
-- url     : https://prove2.me/submissions/a826840f-7339-4319-b88b-6235ca3057cc

import Mathlib
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
import Theorems.hex_3b.hex_15.Thm_GroundTheory_Automorphic_RightCosetSpace_measurable_mapOfLe
import Theorems.hex_83.hex_d1.Thm_GroundTheory_Automorphic_RightCosetSpace_isFundamentalDomain_centralizerLattice
import Theorems.hex_a6.hex_e8.Thm_GroundTheory_Automorphic_RightCosetSpace_conjOrbitFun_mk
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_90.hex_4d.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientMeasure_univ
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.conjOrbitFun_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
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
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G)
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution [μ.IsMulLeftInvariant] (γ : G)
    (ν : Measure (Subgroup.centralizer {γ})) [ν.IsMulLeftInvariant]
    {ρ : Measure (RightCosetSpace (Subgroup.centralizer {γ}))}
    (hρ : IsWeilMeasure (Subgroup.centralizer {γ}) μ ν ρ) :
    quotientMeasure (centralizerLattice Γ γ) ν univ • ρ =
      Measure.map (mapOfLe (centralizerIn_le_centralizer Γ γ))
        (quotientMeasure (centralizerIn Γ γ) μ) := by
  set E := fundamentalDomain (centralizerIn Γ γ)
  set vol := quotientMeasure (centralizerLattice Γ γ) ν univ
  ext A hA
  have hmk : Measurable (mk (Subgroup.centralizer {γ})) := measurable_quotient_mk''
  have hEm : MeasurableSet E := measurableSet_fundamentalDomain _
  rw [Measure.smul_apply, Measure.map_apply (measurable_mapOfLe _) hA,
    quotientMeasure_apply μ (isFundamentalDomain_fundamentalDomain _ μ)
      (measurable_mapOfLe _ hA), smul_eq_mul]
  have hS : ∀ x : G, ν {h : Subgroup.centralizer {γ} | (h : G) * x ∈ E} = vol := fun x =>
    (quotientMeasure_univ ν (isFundamentalDomain_centralizerLattice Γ γ ν x)).symm
  have hw := hρ ((mk (Subgroup.centralizer {γ}) ⁻¹' A ∩ E).indicator 1) (A.indicator fun _ => vol)
    (measurable_one.indicator ((hmk hA).inter hEm)) (fun x => ?_)
  · rw [lintegral_indicator_one ((hmk hA).inter hEm), lintegral_indicator_const hA] at hw
    rw [← hw]
    rfl
  · have hind : (fun h : Subgroup.centralizer {γ} =>
        (mk (Subgroup.centralizer {γ}) ⁻¹' A ∩ E).indicator (1 : G → ℝ≥0∞) ((h : G) * x)) =
        fun h => (A.indicator fun _ => (1 : ℝ≥0∞)) (mk _ x) *
          {h : Subgroup.centralizer {γ} | (h : G) * x ∈ E}.indicator
            (1 : Subgroup.centralizer {γ} → ℝ≥0∞) h := by
      funext h
      have hmkh : mk (Subgroup.centralizer {γ}) ((h : G) * x) = mk _ x := mk_smul h x
      by_cases hx : mk (Subgroup.centralizer {γ}) x ∈ A
      · by_cases hE : (h : G) * x ∈ E
        · simp [indicator, hx, hE, hmkh]
        · simp [indicator, hx, hE]
      · simp [indicator, hx, hmkh]
    have hSm : MeasurableSet {h : Subgroup.centralizer {γ} | (h : G) * x ∈ E} :=
      hEm.preimage (continuous_subtype_val.mul continuous_const).measurable
    rw [hind, lintegral_const_mul _ (measurable_one.indicator hSm), lintegral_indicator_one hSm,
      hS x]
    by_cases hx : mk (Subgroup.centralizer {γ}) x ∈ A
    · simp [indicator, hx]
    · simp [indicator, hx]
end GroundTheory.Automorphic.RightCosetSpace
