-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.exists_exterior_subball_near_boundary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:21:53.228269+00:00
-- url     : https://prove2.me/submissions/f8e0278d-b1da-4cfa-be3d-84478c542064

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Definitions.hex_d0.hex_9d.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_DomainGeometry
import Theorems.hex_11.hex_a2.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_domainBoundaryDistance_spec
import Theorems.hex_45.hex_9d.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_exists_nearest_frontier
import Theorems.hex_21.hex_1d.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_exists_tangent_normal
import Theorems.hex_b9.hex_3a.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_nearestPoint_eq_add_smul_normal

set_option autoImplicit true
open Metric MeasureTheory Set Topology
open scoped InnerProductSpace
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
namespace MathLeanVanishingHorizonBoundaryReg.Internal
theorem _root_.solution {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) {x : Ambient d} (hx : x ∈ problem.domain)
    (hsmall : boundaryDistance problem x < problem.ballRadius) :
    ∃ c : Ambient d,
      ball c (boundaryDistance problem x / 4) ⊆ problem.domainᶜ ∧
      ∀ y ∈ ball c (boundaryDistance problem x / 4),
        dist x y < 2 * boundaryDistance problem x := by
  obtain ⟨z, hz, hzx⟩ := exists_nearest_frontier problem hx
  obtain ⟨n, hn, _hIn, hOut⟩ := exists_tangent_normal problem hz
  have hd := (domainBoundaryDistance_spec problem).2.1 x hx
  have hxnormal := nearestPoint_eq_add_smul_normal problem hx hzx hn hOut
  let c : Ambient d := z - (boundaryDistance problem x / 2) • n
  refine ⟨c, ?_, ?_⟩
  · intro y hy
    apply hOut
    rw [mem_ball] at hy ⊢
    have hcenters : dist c (z - problem.ballRadius • n) =
        problem.ballRadius - boundaryDistance problem x / 2 := by
      rw [dist_eq_norm]
      have hvec : c - (z - problem.ballRadius • n) =
          (problem.ballRadius - boundaryDistance problem x / 2) • n := by
        simp only [c]
        module
      rw [hvec, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by nlinarith), hn, mul_one]
    calc
      dist y (z - problem.ballRadius • n) ≤
          dist y c + dist c (z - problem.ballRadius • n) := dist_triangle _ _ _
      _ < boundaryDistance problem x / 4 +
          (problem.ballRadius - boundaryDistance problem x / 2) := by
        rw [hcenters]
        nlinarith
      _ < problem.ballRadius := by linarith
  · intro y hy
    rw [mem_ball] at hy
    have hxc : dist x c = 3 * boundaryDistance problem x / 2 := by
      rw [dist_eq_norm]
      have hvec : x - c =
          (3 * boundaryDistance problem x / 2) • n := by
        calc
          x - c = (z + boundaryDistance problem x • n) - c :=
            congrArg (fun q ↦ q - c) hxnormal
          _ = (3 * boundaryDistance problem x / 2) • n := by
            simp only [c]
            module
      rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hn, mul_one]
    calc
      dist x y ≤ dist x c + dist c y := dist_triangle _ _ _
      _ < 3 * boundaryDistance problem x / 2 + boundaryDistance problem x / 4 := by
        rw [hxc, dist_comm c y]
        gcongr
      _ < 2 * boundaryDistance problem x := by linarith
end MathLeanVanishingHorizonBoundaryReg.Internal
