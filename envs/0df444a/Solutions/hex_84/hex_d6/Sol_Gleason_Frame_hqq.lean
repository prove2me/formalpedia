-- Prove2me | solution 1 for Gleason.Frame.hqq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:12:21.55345+00:00
-- url     : https://prove2.me/submissions/636f2ed2-d05e-4b50-b20e-48f8a7110b80

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_6a.hex_59.Thm_Gleason_Frame_hq1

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
theorem _root_.solution : ⟪q, q⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, F.hq1]; norm_num
end Gleason.Frame
