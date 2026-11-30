-- Prove2me | solution 1 for Auto.aux_diagonalScaleGeometry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:56:32.271128+00:00
-- url     : https://prove2.me/submissions/38c599c8-663b-4fba-8ce4-3cb269391cc1

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {t₀ t₁ : ℝ}
    (ht : 0 < 2 * t₀) (hscale : 2 * t₀ ≤ t₁) :
    let σ := t₀ * (Real.sqrt 2)⁻¹
    let r := Real.sqrt (t₁ ^ 2 - t₀ ^ 2)
    0 < σ ∧ σ ≤ r ∧ r ≤ t₁ ∧
      t₀ ≤ Real.sqrt 2 * σ ∧ t₁ ≤ Real.sqrt 2 * r := by
  dsimp
  have ht₀ : 0 < t₀ := by linarith
  have ht₁ : 0 < t₁ := by linarith
  have hroot₂ : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hroot₂_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hscaleSq : (2 * t₀) ^ 2 ≤ t₁ ^ 2 :=
    (sq_le_sq₀ (by positivity) ht₁.le).2 hscale
  have hrad : 0 < t₁ ^ 2 - t₀ ^ 2 := by
    calc
      t₁ ^ 2 - t₀ ^ 2 = (t₁ - t₀) * (t₁ + t₀) := by ring
      _ > 0 := mul_pos (by linarith) (by positivity)
  have hr : 0 < Real.sqrt (t₁ ^ 2 - t₀ ^ 2) := Real.sqrt_pos.2 hrad
  have hσ : 0 < t₀ * (Real.sqrt 2)⁻¹ :=
    mul_pos ht₀ (inv_pos.mpr hroot₂)
  have hσsq : (t₀ * (Real.sqrt 2)⁻¹) ^ 2 = t₀ ^ 2 / 2 := by
    field_simp [hroot₂.ne']
    nlinarith [hroot₂_sq]
  have hrsq : (Real.sqrt (t₁ ^ 2 - t₀ ^ 2)) ^ 2 = t₁ ^ 2 - t₀ ^ 2 :=
    Real.sq_sqrt hrad.le
  refine ⟨hσ, ?_, ?_, ?_, ?_⟩
  · apply (sq_le_sq₀ hσ.le hr.le).mp
    rw [hσsq, hrsq]
    nlinarith [hscaleSq]
  · apply (sq_le_sq₀ hr.le ht₁.le).mp
    rw [hrsq]
    nlinarith [sq_nonneg t₀]
  · have hid : Real.sqrt 2 * (t₀ * (Real.sqrt 2)⁻¹) = t₀ := by
      calc
        Real.sqrt 2 * (t₀ * (Real.sqrt 2)⁻¹) =
            t₀ * (Real.sqrt 2 * (Real.sqrt 2)⁻¹) := by ring
        _ = t₀ := by rw [mul_inv_cancel₀ hroot₂.ne', mul_one]
    exact hid.symm.le
  · apply (sq_le_sq₀ ht₁.le (mul_nonneg hroot₂.le hr.le)).mp
    rw [mul_pow, hroot₂_sq, hrsq]
    nlinarith [hscaleSq]
end Auto
