-- Prove2me | solution 1 for Gleason.orthonormal_pair_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:46:59.883853+00:00
-- url     : https://prove2.me/submissions/cc07ca0d-2be3-4fee-a411-f8c2822a7a75

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Theorems.hex_8e.hex_e2.Thm_Gleason_invSqrtTwo_re
public import Theorems.hex_f7.hex_06.Thm_Gleason_invSqrtTwo_im
public import Theorems.hex_a2.hex_dc.Thm_Gleason_conj_invSqrtTwo
public import Theorems.hex_9c.hex_f1.Thm_Gleason_norm_eq_one_of_inner_self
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
theorem _root_.solution {x y : EuclideanSpace ℂ (Fin N)} :
    Orthonormal ℂ ![x, y] ↔ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 := by
  rw [orthonormal_iff_ite]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have := h 0 0
      simp only [Matrix.cons_val_zero, ite_true] at this
      exact norm_eq_one_of_inner_self this
    · have := h 1 1
      simp only [Matrix.cons_val_one, ite_true] at this
      exact norm_eq_one_of_inner_self this
    · have := h 0 1
      simpa using this
  · rintro ⟨hx, hy, hxy⟩ i j
    fin_cases i <;> fin_cases j
    · simp [inner_self_eq_norm_sq_to_K, hx]
    · simpa using hxy
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Fin.zero_eta,
        Matrix.cons_val_zero, one_ne_zero, ite_false]
      rw [← inner_conj_symm, hxy, map_zero]
    · simp [inner_self_eq_norm_sq_to_K, hy]
end Gleason
