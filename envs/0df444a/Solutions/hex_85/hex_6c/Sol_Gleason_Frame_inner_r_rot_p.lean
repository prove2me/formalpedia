-- Prove2me | solution 1 for Gleason.Frame.inner_r_rot_p
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:59:11.314812+00:00
-- url     : https://prove2.me/submissions/54cd88a7-62dc-4b3a-9788-fc3e922c12a5

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_cc.hex_7c.Thm_Gleason_inner_cross_perm
public import Theorems.hex_82.hex_6f.Thm_Gleason_Frame_hrp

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
theorem _root_.solution (s : EuclideanSpace ℝ (Fin 3)) : ⟪r, rot p s⟫_ℝ = ⟪q, s⟫_ℝ := by
  rw [rot, inner_add_right, real_inner_smul_right, F.hrp, inner_cross_perm, ← F.hq,
    real_inner_comm q s]; ring
end Gleason.Frame
