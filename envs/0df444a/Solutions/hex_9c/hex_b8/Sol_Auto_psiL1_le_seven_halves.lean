-- Prove2me | solution 1 for Auto.psiL1_le_seven_halves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:22:25.353897+00:00
-- url     : https://prove2.me/submissions/b402e50c-54f1-414e-8551-2dfacd0ead06

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
public import Theorems.hex_8c.hex_2e.Thm_Auto_integral_sq_deriv_psi_le
public import Theorems.hex_f1.hex_60.Thm_Auto_integral_sq_psi_le
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_1a.hex_2d.Thm_Auto_sq_integral_mul_le
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.psiScaled_apply
attribute [local simp] Auto.symForm_self


section
set_option autoImplicit true
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Auto
open MeasureTheory
open scoped ContDiff
variable {α : Type*} [MeasurableSpace α]
open FourierTransform SchwartzMap LineDeriv
private lemma integral_norm_sq_fourierInv (g : 𝓢(ℝ, ℂ)) :
    (∫ x, ‖𝓕⁻ g x‖ ^ 2) = ∫ x, ‖g x‖ ^ 2 := by
  simpa using (SchwartzMap.integral_norm_sq_fourier (𝓕⁻ g)).symm
private lemma cutoff_fourier_energy :
    (∫ x : ℝ, ‖psiPer 0 x‖ ^ 2) ≤ 3 / 2 ∧
    (∫ x : ℝ, (2 * Real.pi * x) ^ 2 * ‖psiPer 0 x‖ ^ 2) ≤ 96 := by
  have hd (x : ℝ) : (∂_{(1 : ℝ)} (psiScaled 0)) x = ((deriv psi x : ℝ) : ℂ) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
    have he : (⇑(psiScaled 0) : ℝ → ℂ) = fun y ↦ (psi y : ℂ) := by
      ext y
      simp [psiScaled_apply, psiScaledFun]
    rw [he]
    exact ((contDiff_psi (n := 1)).differentiable (by norm_num) x).hasDerivAt.ofReal_comp.deriv
  have hw (x : ℝ) : ‖𝓕⁻ (∂_{(1 : ℝ)} (psiScaled 0)) x‖ ^ 2 =
      (2 * Real.pi * x) ^ 2 * ‖psiPer 0 x‖ ^ 2 := by
    rw [SchwartzMap.fourierInv_lineDerivOp_eq]
    simp [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop :
      (fun y : ℝ ↦ y).HasTemperateGrowth),
      mul_pow, Real.norm_eq_abs, sq_abs, psiPer,
      Real.norm_of_nonneg Real.pi_pos.le]
    ring
  constructor
  · simpa [psiPer, integral_norm_sq_fourierInv, psiScaled_apply, psiScaledFun,
      Complex.norm_real, Real.norm_eq_abs, sq_abs] using integral_sq_psi_le
  · rw [← integral_congr_ae (Filter.Eventually.of_forall hw), integral_norm_sq_fourierInv]
    simpa [hd, Complex.norm_real, Real.norm_eq_abs, sq_abs] using integral_sq_deriv_psi_le
private lemma cutoff_weight_integrable :
    Integrable (fun x : ℝ ↦ (2 * Real.pi * x) ^ 2 * ‖psiPer 0 x‖ ^ 2) := by
  let g : 𝓢(ℝ, ℂ) := 𝓕⁻ (∂_{(1 : ℝ)} (psiScaled 0))
  have h := (g.memLp 2).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  convert h using 1 <;> try rfl
  ext x
  try dsimp [g]
  rw [SchwartzMap.fourierInv_lineDerivOp_eq]
  simp [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop :
    (fun y : ℝ ↦ y).HasTemperateGrowth),
    mul_pow, Real.norm_eq_abs, sq_abs, psiPer,
    Real.norm_of_nonneg Real.pi_pos.le]
  ring
end Auto
end
end

set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Auto
open MeasureTheory
open scoped ContDiff
variable {α : Type*} [MeasurableSpace α]
open FourierTransform SchwartzMap LineDeriv
namespace Auto
theorem _root_.solution : psiL1 ≤ 7 / 2 := by
  let w : ℝ → ℝ := fun x ↦ 64 + (2 * Real.pi * x) ^ 2
  have hw (x : ℝ) : 0 < w x := by dsimp [w]; positivity
  have hw_inv (x : ℝ) : (w x)⁻¹ =
      (1 / 64 : ℝ) * (1 + ((Real.pi / 4) * x) ^ 2)⁻¹ := by
    dsimp [w]
    field_simp
    ring
  have hwi : Integrable (fun x ↦ (w x)⁻¹) := by
    simp_rw [hw_inv]
    exact (integrable_inv_one_add_sq.comp_mul_left' (by positivity : Real.pi / 4 ≠ 0)).const_mul _
  have hwi_val : (∫ x : ℝ, (w x)⁻¹) = 1 / 16 := by
    simp_rw [hw_inv]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun y : ℝ ↦ (1 + y ^ 2)⁻¹),
      integral_univ_inv_one_add_sq]
    simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < Real.pi / 4))]
    field_simp
    ring
  have hn := ((psiPer 0).memLp 2).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hweighted : Integrable (fun x ↦ w x * ‖psiPer 0 x‖ ^ 2) := by
    convert (hn.const_mul 64).add cutoff_weight_integrable using 1 <;>
      first | rfl | (ext x; dsimp [w]; ring)
  have hF : (fun x ↦ (Real.sqrt (w x) * ‖psiPer 0 x‖) ^ 2) =
      (fun x ↦ w x * ‖psiPer 0 x‖ ^ 2) := by
    ext x
    rw [mul_pow, Real.sq_sqrt (hw x).le]
  have hG : (fun x ↦ (Real.sqrt (w x))⁻¹ ^ 2) = (fun x ↦ (w x)⁻¹) := by
    ext x
    rw [inv_pow, Real.sq_sqrt (hw x).le]
  have hFG : (fun x ↦ (Real.sqrt (w x) * ‖psiPer 0 x‖) * (Real.sqrt (w x))⁻¹) =
      (fun x ↦ ‖psiPer 0 x‖) := by
    ext x
    field_simp [(Real.sqrt_pos.mpr (hw x)).ne']
  have hcs := sq_integral_mul_le (hF ▸ hweighted) (hG ▸ hwi)
    (hFG ▸ (psiPer 0).integrable.norm)
  rw [hF, hG, hFG, hwi_val] at hcs
  have hval : (∫ x : ℝ, w x * ‖psiPer 0 x‖ ^ 2) ≤ 192 := by
    simp only [w, add_mul]
    rw [integral_add (hn.const_mul 64) cutoff_weight_integrable, integral_const_mul]
    rcases cutoff_fourier_energy with ⟨h1, h2⟩
    linarith
  have hnorm : psiL1 = ∫ x : ℝ, ‖psiPer 0 x‖ :=
    (integral_norm_eq_lintegral_enorm (psiPer 0).continuous.aestronglyMeasurable).symm
  rw [hnorm]
  nlinarith
end Auto
