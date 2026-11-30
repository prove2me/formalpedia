-- Prove2me | solution 1 for Gleason.Frame.hq1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:05:53.173814+00:00
-- url     : https://prove2.me/submissions/96dea425-ee39-40c4-8bf7-985899ed1dab

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_82.hex_6f.Thm_Gleason_Frame_hrp
public import Theorems.hex_21.hex_31.Thm_Gleason_norm_cross_of_orthonormal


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
theorem _root_.solution : ‖q‖ = 1 := by rw [F.hq]; exact norm_cross_of_orthonormal F.hr F.hp F.hrp
end Gleason.Frame
