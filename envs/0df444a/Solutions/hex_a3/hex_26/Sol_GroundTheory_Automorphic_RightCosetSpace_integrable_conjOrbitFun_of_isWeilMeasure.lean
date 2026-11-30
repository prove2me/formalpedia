-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.integrable_conjOrbitFun_of_isWeilMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:11:37.529414+00:00
-- url     : https://prove2.me/submissions/f8f7d9a3-60f9-4315-b127-f8abf67f481b

import Mathlib
import Definitions.hex_7e.hex_d8.Def_GroundTheory_AutomorphicForms_DiscreteDecomposition
import Definitions.hex_bd.hex_3f.Def_GroundTheory_AutomorphicForms_TraceFormulaSpectral
import Definitions.hex_2e.hex_c4.Def_GroundTheory_AutomorphicForms_TraceFormulaMultiplicity
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
import Definitions.hex_99.hex_da.Def_GroundTheory_AutomorphicForms_TraceFormulaWeil
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_8b.hex_f7.Def_GroundTheory_AutomorphicForms_TraceFormulaCompact
import Theorems.hex_4a.hex_77.Thm_GroundTheory_Automorphic_RightCosetSpace_integrable_conjOrbitFun_centralizerIn
import Theorems.hex_3b.hex_15.Thm_GroundTheory_Automorphic_RightCosetSpace_measurable_mapOfLe
import Theorems.hex_8a.hex_fa.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientMeasure_centralizerLattice_univ_ne_zero_ne_top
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
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (RightCosetSpace Γ)]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
omit [μ.IsMulRightInvariant]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (f : CompactlySupportedContinuousMap G ℂ)
    (γ : Γ) (ν : Measure (Subgroup.centralizer {(γ : G)})) [ν.IsHaarMeasure]
    {ρ : Measure (RightCosetSpace (Subgroup.centralizer {(γ : G)}))}
    (hρ : IsWeilMeasure (Subgroup.centralizer {(γ : G)}) μ ν ρ) :
    Integrable (conjOrbitFun (Subgroup.centralizer {(γ : G)}) le_rfl f) ρ := by
  obtain ⟨h0, htop⟩ := quotientMeasure_centralizerLattice_univ_ne_zero_ne_top Γ γ ν
  have hmeas : Measurable (conjOrbitFun (Subgroup.centralizer {(γ : G)}) le_rfl f) :=
    measurable_from_quotient.2 (f.continuous.comp (by fun_prop)).measurable
  have hcomp : conjOrbitFun (Subgroup.centralizer {(γ : G)}) le_rfl f ∘
      mapOfLe (centralizerIn_le_centralizer Γ γ) =
        conjOrbitFun (centralizerIn Γ γ) (centralizerIn_le_centralizer Γ γ) f := by
    funext y
    obtain ⟨x, rfl⟩ := mk_surjective _ y
    rfl
  have h1 : Integrable (conjOrbitFun (Subgroup.centralizer {(γ : G)}) le_rfl f)
      (quotientMeasure (centralizerLattice Γ (γ : G)) ν univ • ρ) := by
    rw [smul_eq_map_of_isWeilMeasure Γ μ (γ : G) ν hρ,
      integrable_map_measure hmeas.aestronglyMeasurable (measurable_mapOfLe _).aemeasurable, hcomp]
    exact integrable_conjOrbitFun_centralizerIn Γ μ f γ
  have h2 := h1.smul_measure (ENNReal.inv_ne_top.2 h0)
  rwa [smul_smul, ENNReal.inv_mul_cancel h0 htop, one_smul] at h2
end GroundTheory.Automorphic.RightCosetSpace
