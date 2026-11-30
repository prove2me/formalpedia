-- Prove2me | solution 1 for isSelfAdjoint_cayley
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:31.607842+00:00
-- url     : https://prove2.me/submissions/a19f7d11-d170-4906-bdab-22562ae4ef25

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_19.hex_23.Thm_commute_inverse
public import Theorems.hex_fb.hex_1b.Thm_star_inverse

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {W : E →L[ℂ] E}
theorem _root_.solution (hWu : W ∈ unitary (E →L[ℂ] E)) (hW : IsUnit (1 - W)) :
    IsSelfAdjoint (cayley W) := by
  set X := Ring.inverse (1 - W)
  have hc := commute_inverse hW
  have hs := star_inverse hWu hW
  have hWW : W * star W = 1 := Unitary.mul_star_self_of_mem hWu
  unfold cayley
  show star (I • ((1 + W) * X)) = I • ((1 + W) * X)
  rw [star_smul, star_mul, hs, star_add, star_one]
  have : (starRingEnd ℂ) I = -I := Complex.conj_I
  simp only [RCLike.star_def, this]
  have e : -(X * W) * (1 + star W) = -(X * (W + W * star W)) := by noncomm_ring
  rw [e, hWW, neg_smul, smul_neg, neg_neg]
  congr 1
  calc X * (W + 1) = X * W + X := by noncomm_ring
    _ = W * X + X := by rw [hc]
    _ = (1 + W) * X := by noncomm_ring
