-- Prove2me | solution 1 for Gleason.latitude_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:28:42.547627+00:00
-- url     : https://prove2.me/submissions/ac40544b-58a2-4e2d-a6cd-e897508cbbc2

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
variable {p s : EuclideanSpace ℝ (Fin 3)}
namespace Gleason
theorem _root_.solution (hp : ‖p‖ = 1) (hs : ‖s‖ = 1) : latitude p s ≤ 1 := by
  rw [latitude, ← sq_abs]
  calc |⟪p, s⟫_ℝ| ^ 2 ≤ (‖p‖ * ‖s‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p s) 2
    _ = 1 := by rw [hp, hs]; norm_num
end Gleason
