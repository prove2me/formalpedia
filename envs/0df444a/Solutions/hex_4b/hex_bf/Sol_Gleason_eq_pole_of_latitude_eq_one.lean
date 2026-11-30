-- Prove2me | solution 1 for Gleason.eq_pole_of_latitude_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:28:51.93838+00:00
-- url     : https://prove2.me/submissions/4641a2e2-6178-4135-9d71-34ae4b656d84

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
theorem _root_.solution (hp : ‖p‖ = 1) (hs : s ∈ northern p)
    (hl : latitude p s = 1) : s = p := by
  have h1 : ⟪p, s⟫_ℝ = 1 := by
    have h2 : (⟪p, s⟫_ℝ - 1) * (⟪p, s⟫_ℝ + 1) = 0 := by
      rw [latitude] at hl; linear_combination hl
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · linarith [hs.2]
  have h3 : ‖p - s‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hp, hs.1, h1]; norm_num
  exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3))).symm
end Gleason
