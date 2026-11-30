-- Prove2me | solution 1 for Gleason.ProjectionPackage.ext_plane
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:40:51.055788+00:00
-- url     : https://prove2.me/submissions/74cb1ce0-5a2a-4dd1-b8d4-754a3ce6c778

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Theorems.hex_8e.hex_e2.Thm_Gleason_invSqrtTwo_re
public import Theorems.hex_f7.hex_06.Thm_Gleason_invSqrtTwo_im
public import Theorems.hex_a2.hex_dc.Thm_Gleason_conj_invSqrtTwo
public import Theorems.hex_d1.hex_1e.Thm_Gleason_ProjectionPackage_frame_plane_unit
public import Theorems.hex_68.hex_bc.Thm_Gleason_ProjectionPackage_ext_zero
public import Theorems.hex_2b.hex_50.Thm_Gleason_ProjectionPackage_norm_sq_smul_add_smul
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply


attribute [local simp] Gleason.invSqrtTwo_re
attribute [local simp] Gleason.invSqrtTwo_im
attribute [local simp] Gleason.conj_invSqrtTwo
attribute [local simp] Gleason.ProjectionPackage.ext_zero

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)
namespace Gleason.ProjectionPackage
theorem _root_.solution (hreg : IsRealPlaneRegular OP.frame) {x y : EuclideanSpace ℂ (Fin N)}
    (hxy : Orthonormal ℂ ![x, y]) (a b : ℂ) :
    OP.ext (a • x + b • y)
      = OP.frame x * ‖a‖ ^ 2 + OP.frame y * ‖b‖ ^ 2 + 2 * (conj a * b * OP.planeCoeff x y).re := by
  by_cases h0 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h0
    simp
  have hr2 : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rcases not_and_or.mp h0 with ha | hb
    · have := norm_pos_iff.mpr ha; positivity
    · have := norm_pos_iff.mpr hb; positivity
  set r : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) with hr
  have hrpos : 0 < r := Real.sqrt_pos.mpr hr2
  have hrsq : r ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := Real.sq_sqrt hr2.le
  have hnorm : ‖a • x + b • y‖ = r := by
    rw [hr, ← norm_sq_smul_add_smul hxy a b, Real.sqrt_sq (norm_nonneg _)]
  have hunit : ‖a / (r : ℂ)‖ ^ 2 + ‖b / (r : ℂ)‖ ^ 2 = 1 := by
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos, div_pow,
      div_pow, ← add_div, ← hrsq, div_self (pow_pos hrpos 2).ne']
  have hvec : ((‖a • x + b • y‖⁻¹ : ℝ) : ℂ) • (a • x + b • y)
      = (a / (r : ℂ)) • x + (b / (r : ℂ)) • y := by
    rw [hnorm, smul_add, smul_smul, smul_smul]
    push_cast
    congr 1 <;> congr 1 <;> ring
  have hpl := OP.frame_plane_unit hreg hxy hunit
  rw [ext, hvec, hpl, hnorm]
  have hra : ‖a / (r : ℂ)‖ ^ 2 = ‖a‖ ^ 2 / r ^ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos, div_pow]
  have hrb : ‖b / (r : ℂ)‖ ^ 2 = ‖b‖ ^ 2 / r ^ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos, div_pow]
  have hq : (conj (a / (r : ℂ)) * (b / (r : ℂ)) * OP.planeCoeff x y).re
      = (conj a * b * OP.planeCoeff x y).re / r ^ 2 := by
    rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, div_mul_eq_mul_div, ← sq,
      ← Complex.ofReal_pow, Complex.div_ofReal_re]
  rw [hra, hrb, hq]
  field_simp
end Gleason.ProjectionPackage
