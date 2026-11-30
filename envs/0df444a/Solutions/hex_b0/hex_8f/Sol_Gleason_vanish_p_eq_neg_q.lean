-- Prove2me | solution 1 for Gleason.vanish_p_eq_neg_q
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T20:51:53.885293+00:00
-- url     : https://prove2.me/submissions/55a1dca9-1ec3-433c-bf4a-7660370389ed

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_ef.hex_bf.Thm_Gleason_Frame_hrq
public import Theorems.hex_84.hex_d6.Thm_Gleason_Frame_hqq
public import Theorems.hex_d4.hex_4a.Thm_Gleason_Frame_eq_of_inner
public import Theorems.hex_e3.hex_8b.Thm_Gleason_Frame_inner_p_rot_r
public import Theorems.hex_43.hex_fa.Thm_Gleason_Frame_inner_q_rot_r
public import Theorems.hex_2e.hex_3b.Thm_Gleason_Frame_inner_r_rot_r
public import Theorems.hex_d7.hex_b4.Thm_Gleason_flip_q
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_8f.hex_bb.Thm_Gleason_norm_rot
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
namespace Gleason
theorem _root_.solution (s : EuclideanSpace ℝ (Fin 3)) (hs : ‖s‖ = 1)
    (hpq : ⟪p, s⟫_ℝ = -⟪q, s⟫_ℝ) : h s = 0 := by
  have h1 : s = reflect q (rot r s) := by
    refine F.eq_of_inner ?_ ?_ ?_ <;>
      simp only [reflect, inner_sub_right, real_inner_smul_right, F.hpq, F.hqq, F.hrq,
        F.inner_p_rot_r, F.inner_q_rot_r, F.inner_r_rot_r] <;> linarith
  have h2 : h s = -h s := by
    conv_lhs => rw [h1]
    rw [flip_q F heven hrotp hrotr _ (norm_rot F.hr hs), hrotr s hs]
  linarith
end Gleason
