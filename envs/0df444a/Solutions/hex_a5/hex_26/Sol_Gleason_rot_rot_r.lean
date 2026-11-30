-- Prove2me | solution 1 for Gleason.rot_rot_r
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:17:23.989857+00:00
-- url     : https://prove2.me/submissions/6e52b359-832b-4ae4-a8f5-dea64bc84e17

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_0b.hex_6e.Thm_Gleason_Frame_hrr
public import Theorems.hex_d4.hex_4a.Thm_Gleason_Frame_eq_of_inner
public import Theorems.hex_e3.hex_8b.Thm_Gleason_Frame_inner_p_rot_r
public import Theorems.hex_43.hex_fa.Thm_Gleason_Frame_inner_q_rot_r
public import Theorems.hex_2e.hex_3b.Thm_Gleason_Frame_inner_r_rot_r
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
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r) {h : EuclideanSpace ℝ (Fin 3) → ℝ}
  (heven : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (-s) = h s)
  (hrotp : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (rot p s) = -h s)
  (hrotr : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (rot r s) = -h s)
include F heven hrotp hrotr
omit heven hrotp hrotr
namespace Gleason
theorem _root_.solution (s : EuclideanSpace ℝ (Fin 3)) :
    rot r (rot r s) = (2 * ⟪r, s⟫_ℝ) • r - s := by
  refine F.eq_of_inner ?_ ?_ ?_ <;>
    simp only [inner_sub_right, real_inner_smul_right, F.hpr, F.hqr, F.hrr, F.inner_p_rot_r,
      F.inner_q_rot_r, F.inner_r_rot_r] <;> ring
end Gleason
