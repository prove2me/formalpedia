-- Prove2me | solution 1 for re_inner_arcForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:06.809898+00:00
-- url     : https://prove2.me/submissions/b39f9fce-c053-421b-9055-e989b9564bfc

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_48.hex_cb.Thm_norm_apply_eq_of_mem_unitary

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) (c : ℝ) (y : E) :
    RCLike.re ⟪y, arcForm U c y⟫_ℂ = c * ‖y - U y‖ ^ 2 - 2 * (⟪y, U y⟫_ℂ).im := by
  have hs : ⟪y, star U y⟫_ℂ = conj ⟪y, U y⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_conj_symm]
  have hn : ‖y - U y‖ ^ 2 = 2 * ‖y‖ ^ 2 - 2 * (⟪y, U y⟫_ℂ).re := by
    rw [@norm_sub_sq ℂ, norm_apply_eq_of_mem_unitary hU]
    simp only [RCLike.re_to_complex]; ring
  have hyy : ⟪y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  simp only [arcForm, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_add_right,
    inner_smul_right, inner_sub_right, hs, hyy]
  rw [hn]
  simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  norm_num
  ring
