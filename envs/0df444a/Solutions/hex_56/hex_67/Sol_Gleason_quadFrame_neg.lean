-- Prove2me | solution 1 for Gleason.quadFrame_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:59:35.911299+00:00
-- url     : https://prove2.me/submissions/da054cf7-c8c7-498d-8aed-1d6a5e157cf8

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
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
omit F
namespace Gleason
theorem _root_.solution (s : EuclideanSpace ℝ (Fin 3)) :
    quadFrame M α m p q r (-s) = quadFrame M α m p q r s := by
  simp only [quadFrame, inner_neg_right, neg_sq]
end Gleason
