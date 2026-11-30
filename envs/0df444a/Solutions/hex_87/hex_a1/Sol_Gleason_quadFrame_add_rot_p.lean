-- Prove2me | solution 1 for Gleason.quadFrame_add_rot_p
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:43.102719+00:00
-- url     : https://prove2.me/submissions/96e6a48f-6edd-43ee-9252-ff576b4ac3c7

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_84.hex_f8.Thm_Gleason_Frame_sum_sq
public import Theorems.hex_3c.hex_26.Thm_Gleason_Frame_inner_p_rot_p
public import Theorems.hex_04.hex_85.Thm_Gleason_Frame_inner_q_rot_p
public import Theorems.hex_85.hex_6c.Thm_Gleason_Frame_inner_r_rot_p
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.coe_orthonormalBasisOfTriple
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r) {M α m W : ℝ}
include F
namespace Gleason
theorem _root_.solution (s : EuclideanSpace ℝ (Fin 3)) (hs : ‖s‖ = 1) :
    quadFrame M α m p q r s + quadFrame M α m p q r (rot p s)
      = (α + m) + (2 * M - (α + m)) * latitude p s := by
  have h := F.sum_sq s
  rw [hs, one_pow] at h
  simp only [quadFrame, latitude, F.inner_p_rot_p, F.inner_q_rot_p, F.inner_r_rot_p, neg_sq]
  linear_combination (α + m) * h
end Gleason
