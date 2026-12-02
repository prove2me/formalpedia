-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.exists_nearest_frontier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:20:49.511408+00:00
-- url     : https://prove2.me/submissions/eb826bcc-bca6-49f9-a907-24897f3f897a

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Definitions.hex_d0.hex_9d.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_DomainGeometry

set_option autoImplicit true
open Metric MeasureTheory Set Topology
open scoped InnerProductSpace
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
namespace MathLeanVanishingHorizonBoundaryReg.Internal
theorem _root_.solution {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) {x : Ambient d} (hx : x ∈ problem.domain) :
    ∃ z ∈ frontier problem.domain, dist x z = boundaryDistance problem x := by
  have hne : problem.domain ≠ Set.univ := by
    intro h
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp params.dimension_pos
    apply NormedSpace.unbounded_univ ℝ (Ambient d)
    rw [← h]
    exact problem.isBounded_domain
  obtain ⟨z, hz, hdist⟩ :=
    exists_mem_frontier_infDist_compl_eq_dist hx hne
  exact ⟨z, hz, by simpa [boundaryDistance] using hdist.symm⟩
end MathLeanVanishingHorizonBoundaryReg.Internal
