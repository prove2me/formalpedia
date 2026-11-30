-- Prove2me | solution 1 for Gleason.Frame.hpp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:52:55.010927+00:00
-- url     : https://prove2.me/submissions/0761db31-91ae-46ca-97b6-e5fb1bf3ce26

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.Frame
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r)
include F
namespace Gleason.Frame
theorem _root_.solution : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, F.hp]; norm_num
end Gleason.Frame
