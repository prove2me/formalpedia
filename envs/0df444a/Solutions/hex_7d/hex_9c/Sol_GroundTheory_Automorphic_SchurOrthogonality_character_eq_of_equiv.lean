-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.character_eq_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:12:35.72413+00:00
-- url     : https://prove2.me/submissions/ed282633-b7d0-49ed-9a96-ede2f1892ab5

import Mathlib
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Definitions.hex_2e.hex_9e.Def_GroundTheory_AutomorphicForms_CompactModCentre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate Module
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}
variable [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {Z : Subgroup G} [Z.Normal]
variable [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)] {ν : Measure (G ⧸ Z)}
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution {π : Representation ℂ G V} {σ : Representation ℂ G W}
    (E : π.Equiv σ) (g : G) : character σ g = character π g := by
  rw [character, character, ← Representation.Equiv.conj_apply_self g E]
  exact LinearMap.trace_conj' _ _
end GroundTheory.Automorphic.SchurOrthogonality
