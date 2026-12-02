-- Prove2me | solution 1 for Arxivphysics_0610143.tm_transmission_reciprocity
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T21:42:41.464174+00:00
-- url     : https://prove2.me/submissions/2f7338f8-764f-4d9f-b5d4-db2686f8f06f

import Mathlib
import Definitions.hex_fb.hex_e9.Def_Arxivphysics_0610143_Basic
import Theorems.hex_23.hex_bb.Thm_Arxivphysics_0610143_tm_zeroth_order_amplitudes_equal

open MeasureTheory Matrix Arxivphysics_0610143

private lemma xzBlock_one : xzBlock (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xzBlock]

private lemma isPeriodicSlabTensor_vacuum (d h : ℝ) :
    IsPeriodicSlabTensor d h vacuumTensor := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [vacuumTensor]
    exact measurable_const
  · intro i j
    simp only [vacuumTensor]
    exact measurable_const
  · refine ⟨1, fun _ => ⟨?_, ?_⟩⟩
    · intro i j
      by_cases hij : i = j
      · subst hij; simp [vacuumTensor]
      · simp [vacuumTensor, Matrix.one_apply_ne hij]
    · intro i j
      rw [vacuumTensor, xzBlock_one, inv_one]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij]
  · intro _
    rw [vacuumTensor, xzBlock_one, Matrix.det_one]
    exact isUnit_one
  · intro _
    simp [vacuumTensor]
  · intro _
    simp [vacuumTensor]
  · intro _ _
    rfl
  · intro _ _ _
    rfl

private lemma isReciprocalGratingMedium_vacuum (d h : ℝ) :
    IsReciprocalGratingMedium d h vacuumTensor vacuumTensor :=
  ⟨isPeriodicSlabTensor_vacuum d h, isPeriodicSlabTensor_vacuum d h⟩

theorem solution (d k h α : ℝ) (hd : 0 < d) (hk : 0 < k) (hα : |α| < k)
    (ε μ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℂ) (hm : IsReciprocalGratingMedium d h ε μ)
    (u₁ u₂ v₁ v₂ : ℝ × ℝ → ℂ) (r₁ t₁ r₂ t₂ ρ₁ τ₁ ρ₂ τ₂ : ℤ → ℂ)
    (h₁ : IsDownScattering d k h α (tmCoeff ε) (tmPot μ) u₁ r₁ t₁)
    (h₂ : IsUpScattering d k h (-α) (tmCoeff ε) (tmPot μ) u₂ r₂ t₂)
    (hv₁ : IsDownScattering d k h α (tmCoeff vacuumTensor) (tmPot vacuumTensor) v₁ ρ₁ τ₁)
    (hv₂ : IsUpScattering d k h (-α) (tmCoeff vacuumTensor) (tmPot vacuumTensor) v₂ ρ₂ τ₂) :
    τ₁ 0 = τ₂ 0 ∧ ampRatioSq (t₁ 0) (τ₁ 0) = ampRatioSq (t₂ 0) (τ₂ 0) := by
  have ht : t₁ 0 = t₂ 0 :=
    tm_zeroth_order_amplitudes_equal d k h α hd hk hα ε μ hm u₁ u₂ r₁ t₁ r₂ t₂ h₁ h₂
  have hτ : τ₁ 0 = τ₂ 0 :=
    tm_zeroth_order_amplitudes_equal d k h α hd hk hα vacuumTensor vacuumTensor
      (isReciprocalGratingMedium_vacuum d h) v₁ v₂ ρ₁ τ₁ ρ₂ τ₂ hv₁ hv₂
  exact ⟨hτ, by rw [ht, hτ]⟩
