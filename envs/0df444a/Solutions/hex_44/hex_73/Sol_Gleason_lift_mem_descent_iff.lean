-- Prove2me | solution 1 for Gleason.lift_mem_descent_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:38:43.390881+00:00
-- url     : https://prove2.me/submissions/09a692bc-b4f4-4994-a580-13d009e1025e

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Theorems.hex_92.hex_da.Thm_Gleason_norm_sq_add_of_inner_zero
public import Theorems.hex_67.hex_36.Thm_Gleason_norm_add_pos
public import Theorems.hex_1f.hex_ce.Thm_Gleason_inner_lift
public import Theorems.hex_25.hex_dd.Thm_Gleason_lift_mem_northern
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.coe_orthonormalBasisOfTriple
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
variable {p v w : EuclideanSpace ℝ (Fin 3)}
namespace Gleason
theorem _root_.solution (hp : ‖p‖ = 1) (hv : ⟪p, v⟫_ℝ = 0) (hw : ⟪p, w⟫_ℝ = 0)
    (hv0 : v ≠ 0) : lift p w ∈ descent p (lift p v) ↔ ⟪w, v⟫_ℝ = ‖v‖ ^ 2 := by
  have hc := inner_lift hp hv
  set c : ℝ := ‖p + v‖⁻¹ with hcdef
  have hcpos : 0 < c := inv_pos.mpr (norm_add_pos hp hv)
  have hc2 : c ^ 2 * (1 + ‖v‖ ^ 2) = 1 := by
    rw [hcdef, inv_pow, ← norm_sq_add_of_inner_zero hp hv, inv_mul_cancel₀]
    exact (pow_pos (norm_add_pos hp hv) 2).ne'
  -- the unnormalised coldest vector
  have hx : p - ⟪p, lift p v⟫_ℝ • lift p v = (1 - c ^ 2) • p - c ^ 2 • v := by
    rw [hc, lift, ← hcdef, smul_smul, ← sq, smul_add, sub_smul, one_smul]
    abel
  have hxne : (1 - c ^ 2) • p - c ^ 2 • v ≠ 0 := by
    intro h
    have h1 : ⟪v, (1 - c ^ 2) • p - c ^ 2 • v⟫_ℝ = -(c ^ 2 * ‖v‖ ^ 2) := by
      rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_comm p v, hv,
        real_inner_self_eq_norm_sq]
      ring
    rw [h, inner_zero_right] at h1
    have h2 : c ^ 2 * ‖v‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact (pow_pos hcpos 2).ne' h3
    · exact hv0 (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3))
  have hin : ⟪lift p w, coldest p (lift p v)⟫_ℝ
      = ‖p + w‖⁻¹ * ‖(1 - c ^ 2) • p - c ^ 2 • v‖⁻¹ * ((1 - c ^ 2) - c ^ 2 * ⟪w, v⟫_ℝ) := by
    rw [coldest, hx, lift, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
      inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hp, hv, real_inner_comm p w, hw]
    simp only [RCLike.conj_to_real]
    ring
  constructor
  · rintro ⟨-, h⟩
    rw [hin] at h
    have hne : ‖p + w‖⁻¹ * ‖(1 - c ^ 2) • p - c ^ 2 • v‖⁻¹ ≠ 0 :=
      mul_ne_zero (inv_ne_zero (norm_add_pos hp hw).ne') (inv_ne_zero (norm_ne_zero_iff.mpr hxne))
    have h' : (1 - c ^ 2) - c ^ 2 * ⟪w, v⟫_ℝ = 0 := (mul_eq_zero.mp h).resolve_left hne
    have hc0 : c ^ 2 ≠ 0 := (pow_pos hcpos 2).ne'
    field_simp
    nlinarith [hc2, h']
  · intro h
    refine ⟨lift_mem_northern hp hw, ?_⟩
    rw [hin, h]
    have : (1 - c ^ 2) - c ^ 2 * ‖v‖ ^ 2 = 0 := by linarith
    rw [this, mul_zero]
end Gleason
