-- Prove2me | solution 1 for Gleason.orthonormal_equator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:56:03.294732+00:00
-- url     : https://prove2.me/submissions/1f3403c1-c14d-4053-8d48-b8d5e7da1dfd

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Theorems.hex_8e.hex_e2.Thm_Gleason_invSqrtTwo_re
public import Theorems.hex_f7.hex_06.Thm_Gleason_invSqrtTwo_im
public import Theorems.hex_a2.hex_dc.Thm_Gleason_conj_invSqrtTwo
public import Theorems.hex_0c.hex_e3.Thm_Gleason_invSqrtTwo_mul_self
public import Theorems.hex_9c.hex_f1.Thm_Gleason_norm_eq_one_of_inner_self
public import Theorems.hex_a4.hex_22.Thm_Gleason_orthonormal_pair_iff
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply


attribute [local simp] Gleason.invSqrtTwo_re
attribute [local simp] Gleason.invSqrtTwo_im
attribute [local simp] Gleason.conj_invSqrtTwo

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution {x y : EuclideanSpace ℂ (Fin N)} (h : Orthonormal ℂ ![x, y]) :
    Orthonormal ℂ ![invSqrtTwo • (x + y),
      invSqrtTwo • (Complex.I • (x - y))] := by
  rw [orthonormal_pair_iff] at h ⊢
  obtain ⟨hx, hy, hxy⟩ := h
  have hyx : ⟪y, x⟫_ℂ = 0 := by rw [← inner_conj_symm, hxy, map_zero]
  have hs : invSqrtTwo * invSqrtTwo = 1 / 2 := invSqrtTwo_mul_self
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hxx : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; simp
  have hyy : ⟪y, y⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hy]; simp
  refine ⟨norm_eq_one_of_inner_self ?_, norm_eq_one_of_inner_self ?_, ?_⟩
  · simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hxx, hyy, hxy,
      hyx, conj_invSqrtTwo]
    linear_combination (2 : ℂ) * hs
  · simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, hxx, hyy, hxy,
      hyx, conj_invSqrtTwo, Complex.conj_I]
    linear_combination (2 : ℂ) * hs - (2 * invSqrtTwo * invSqrtTwo) * hI
  · simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, hxx, hyy, hxy,
      hyx, conj_invSqrtTwo]
    ring
end Gleason
