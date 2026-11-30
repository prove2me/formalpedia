-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.quotientMeasure_centralizerLattice_univ_ne_zero_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:55:27.290251+00:00
-- url     : https://prove2.me/submissions/7a8ef3e7-4280-4c0d-8835-43f705ed4eb1

import Mathlib
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
import Definitions.hex_99.hex_da.Def_GroundTheory_AutomorphicForms_TraceFormulaWeil
import Theorems.hex_3a.hex_55.Thm_GroundTheory_Automorphic_RightCosetSpace_compactSpace_centralizerLattice
import Theorems.hex_90.hex_4d.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientMeasure_univ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal NNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (RightCosetSpace Γ)]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (γ : Γ)
    (ν : Measure (Subgroup.centralizer {(γ : G)})) [ν.IsHaarMeasure] :
    quotientMeasure (centralizerLattice Γ (γ : G)) ν univ ≠ 0 ∧
      quotientMeasure (centralizerLattice Γ (γ : G)) ν univ ≠ ∞ := by
  have := compactSpace_centralizerLattice Γ γ
  have hD := isFundamentalDomain_fundamentalDomain (centralizerLattice Γ (γ : G)) ν
  refine ⟨?_, measure_ne_top _ _⟩
  rw [quotientMeasure_univ ν hD]
  exact hD.measure_ne_zero (NeZero.ne ν)
end GroundTheory.Automorphic.RightCosetSpace
