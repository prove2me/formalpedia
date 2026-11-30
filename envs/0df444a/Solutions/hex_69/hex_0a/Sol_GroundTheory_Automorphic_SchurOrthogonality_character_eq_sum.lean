-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.character_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:41:09.215343+00:00
-- url     : https://prove2.me/submissions/d06951dc-56eb-4fa8-8c09-f2cc06b0618b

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
theorem _root_.solution {ι : Type*} [Fintype ι] (π : Representation ℂ G V) (b : Module.Basis ι ℂ V)
    (g : G) : character π g = ∑ i, b.coord i (π g (b i)) := by
  classical
  rw [character, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp [LinearMap.toMatrix_apply, Basis.coord_apply]
end GroundTheory.Automorphic.SchurOrthogonality
