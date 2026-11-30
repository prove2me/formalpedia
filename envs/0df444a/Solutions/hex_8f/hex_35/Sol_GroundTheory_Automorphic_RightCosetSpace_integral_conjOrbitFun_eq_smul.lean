-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.integral_conjOrbitFun_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:44:57.524172+00:00
-- url     : https://prove2.me/submissions/09d5bf20-94cc-4596-bcf8-54961f8d4851

import Mathlib
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
import Theorems.hex_3b.hex_15.Thm_GroundTheory_Automorphic_RightCosetSpace_measurable_mapOfLe
import Theorems.hex_b6.hex_d9.Thm_GroundTheory_Automorphic_RightCosetSpace_smul_eq_map_of_isWeilMeasure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
    (hρ : IsWeilMeasure (Subgroup.centralizer {γ}) μ ν ρ)
    (f : CompactlySupportedContinuousMap G ℂ) :
    ∫ x, conjOrbitFun (centralizerIn Γ γ) (centralizerIn_le_centralizer Γ γ) f x
        ∂quotientMeasure (centralizerIn Γ γ) μ =
      (quotientMeasure (centralizerLattice Γ γ) ν univ).toReal •
        ∫ y, conjOrbitFun (Subgroup.centralizer {γ}) le_rfl f y ∂ρ := by
  have hmeas : Measurable (conjOrbitFun (Subgroup.centralizer {γ}) le_rfl f) :=
    measurable_from_quotient.2 (f.continuous.comp (by fun_prop)).measurable
  rw [← integral_smul_measure, smul_eq_map_of_isWeilMeasure Γ μ γ ν hρ,
    integral_map (measurable_mapOfLe _).aemeasurable hmeas.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  obtain ⟨x, rfl⟩ := mk_surjective _ y
  rfl
end GroundTheory.Automorphic.RightCosetSpace
