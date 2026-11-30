-- Prove2me | solution 1 for Gleason.Frame.cross_p_r
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T18:41:05.264338+00:00
-- url     : https://prove2.me/submissions/42c4f54d-391b-47dd-a939-6755a46a33c2

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_03.hex_7b.Thm_Gleason_cross_eq_neg_cross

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
theorem _root_.solution : cross p r = -q := by rw [cross_eq_neg_cross, ← F.hq]
end Gleason.Frame
