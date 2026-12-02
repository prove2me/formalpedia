-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.infDist_le_norm_sub_radius_of_closedBall_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:20:50.055439+00:00
-- url     : https://prove2.me/submissions/32dbf370-63ef-439b-bc0b-be7b8c630fd4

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
theorem _root_.solution {d : ℕ}
    {s : Set (Ambient d)} {c y : Ambient d} {r : ℝ} (hr : 0 < r)
    (hy : y ∉ ball c r) (hball : closedBall c r ⊆ s) :
    infDist y s ≤ ‖y - c‖ - r := by
  have hry : r ≤ ‖y - c‖ := by
    simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hy
  have hynorm : 0 < ‖y - c‖ := hr.trans_le hry
  let p : Ambient d := c + (r / ‖y - c‖) • (y - c)
  have hp : p ∈ closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp only [p, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (div_pos hr hynorm)]
    field_simp
    exact le_rfl
  calc
    infDist y s ≤ dist y p := Metric.infDist_le_dist_of_mem (hball hp)
    _ = ‖y - c‖ - r := by
      rw [dist_eq_norm]
      have hvec : y - p = (1 - r / ‖y - c‖) • (y - c) := by
        simp only [p]
        module
      rw [hvec, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ((div_le_one hynorm).2 hry))]
      field_simp
end MathLeanVanishingHorizonBoundaryReg.Internal
