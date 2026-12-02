-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.nearestPoint_eq_add_smul_normal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:21:15.668872+00:00
-- url     : https://prove2.me/submissions/1c7d0164-2353-4929-8822-00c03087dd25

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Definitions.hex_d0.hex_9d.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_DomainGeometry
import Theorems.hex_11.hex_a2.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_domainBoundaryDistance_spec

set_option autoImplicit true
open Metric MeasureTheory Set Topology
open scoped InnerProductSpace
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
namespace MathLeanVanishingHorizonBoundaryReg.Internal
theorem _root_.solution {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) {x z n : Ambient d}
    (hx : x ∈ problem.domain) (hzdist : dist x z = boundaryDistance problem x)
    (hn : ‖n‖ = 1)
    (hOut : ball (z - problem.ballRadius • n) problem.ballRadius ⊆ problem.domainᶜ) :
    x = z + boundaryDistance problem x • n := by
  obtain ⟨hr, _⟩ := problem.twoSidedBallCondition
  have hd : 0 < boundaryDistance problem x := (domainBoundaryDistance_spec problem).2.1 x hx
  have hxball : ball x (boundaryDistance problem x) ⊆ problem.domain := by
    simpa [boundaryDistance] using
      (Metric.ball_infDist_compl_subset (x := x) (s := problem.domain))
  have hdisj : Disjoint (ball x (boundaryDistance problem x))
      (ball (z - problem.ballRadius • n) problem.ballRadius) := by
    refine Set.disjoint_left.2 ?_
    intro y hyx hyout
    exact (hOut hyout) (hxball hyx)
  have hsep : boundaryDistance problem x + problem.ballRadius ≤
      dist x (z - problem.ballRadius • n) :=
    (disjoint_ball_ball_iff hd hr).mp hdisj
  have hzOutDist : dist z (z - problem.ballRadius • n) = problem.ballRadius := by
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn]
  have htriangle : dist x (z - problem.ballRadius • n) ≤
      boundaryDistance problem x + problem.ballRadius := by
    calc
      dist x (z - problem.ballRadius • n) ≤
          dist x z + dist z (z - problem.ballRadius • n) := dist_triangle _ _ _
      _ = boundaryDistance problem x + problem.ballRadius := by rw [hzdist, hzOutDist]
  have hcentersDist : dist x (z - problem.ballRadius • n) =
      boundaryDistance problem x + problem.ballRadius := le_antisymm htriangle hsep
  have hxNorm : ‖x - z‖ = boundaryDistance problem x := by
    simpa [dist_eq_norm] using hzdist
  have hnormalNorm : ‖z - (z - problem.ballRadius • n)‖ = problem.ballRadius := by
    simpa [dist_eq_norm] using hzOutDist
  have hsumNorm : ‖(x - z) + (z - (z - problem.ballRadius • n))‖ =
      ‖x - z‖ + ‖z - (z - problem.ballRadius • n)‖ := by
    calc
      ‖(x - z) + (z - (z - problem.ballRadius • n))‖ =
          ‖x - (z - problem.ballRadius • n)‖ := by congr 1; module
      _ = dist x (z - problem.ballRadius • n) := (dist_eq_norm _ _).symm
      _ = boundaryDistance problem x + problem.ballRadius := hcentersDist
      _ = ‖x - z‖ + ‖z - (z - problem.ballRadius • n)‖ := by
        rw [hxNorm, hnormalNorm]
  have hsmul := norm_add_eq_iff_real.mp hsumNorm
  rw [hxNorm, hnormalNorm] at hsmul
  have hcancel : problem.ballRadius • (x - z) =
      problem.ballRadius • (boundaryDistance problem x • n) := by
    calc
      problem.ballRadius • (x - z) =
          boundaryDistance problem x • (z - (z - problem.ballRadius • n)) := hsmul
      _ = problem.ballRadius • (boundaryDistance problem x • n) := by module
  have hxz : x - z = boundaryDistance problem x • n :=
    smul_right_injective (Ambient d) hr.ne' hcancel
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp hxz
end MathLeanVanishingHorizonBoundaryReg.Internal
