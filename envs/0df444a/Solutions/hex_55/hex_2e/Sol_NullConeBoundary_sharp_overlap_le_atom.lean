-- Prove2me | solution 1 for NullConeBoundary.sharp_overlap_le_atom
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:18:53.922065+00:00
-- url     : https://prove2.me/submissions/b6df107e-953f-4774-8293-4b10d5bddc9b

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory Filter Set
open scoped Topology

namespace NullConeBoundary
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Y : Type*} [MeasurableSpace Y]

def normalized (q : H) : H := (‖q‖⁻¹ : ℂ) • q
def score (e q : H) : ℝ := ‖inner ℂ e q‖^2
/-- An approximate area eigenvector centered at s can overlap an exact
area t only in proportion to its residual or to inverse area separation. -/
theorem residual_bounds_overlap (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric)
    {ψ : H} (unit : ‖ψ‖ = 1) {t : ℝ} (eigen : S ψ = (t : ℂ) • ψ)
    (s : ℝ) (v : H) :
    |t-s| * ‖inner ℂ ψ v‖ ≤ ‖S v - (s : ℂ) • v‖ := by
  have identity : inner ℂ ψ (S v - (s : ℂ) • v) =
      ((t-s : ℝ) : ℂ) * inner ℂ ψ v := by
    rw [inner_sub_right, ← symm ψ v, eigen, inner_smul_left, inner_smul_right]
    simp only [Complex.conj_ofReal, Complex.ofReal_sub]
    ring
  have bound := norm_inner_le_norm (𝕜 := ℂ) ψ (S v - (s : ℂ) • v)
  rw [identity, norm_mul, Complex.norm_real, Real.norm_eq_abs, unit, one_mul] at bound
  exact bound

theorem sharp_orthogonal (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric)
    {ψ : H} (unit : ‖ψ‖ = 1) {t : ℝ} (eigen : S ψ = (t : ℂ) • ψ)
    {s : ℝ} (apart : s ≠ t) {v : H} (sharp : S v = (s : ℂ) • v) :
    score ψ v = 0 := by
  have h := residual_bounds_overlap S symm unit eigen s v
  rw [sharp, sub_self, norm_zero] at h
  have pos := abs_pos.mpr (sub_ne_zero.mpr apart.symm)
  have hz := nonpos_of_mul_nonpos_right h pos
  simp [score, le_antisymm hz (norm_nonneg _)]
theorem checked_sharp_overlap_le_atom {π : Measure Y} [IsFiniteMeasure π] {area : Y → ℝ}
    (meas : Measurable area) (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric)
    {ψ : H} (unit : ‖ψ‖ = 1) {t : ℝ} (eigen : S ψ = (t : ℂ) • ψ)
    (v : Y → H) (normBound : ∀ᵐ y ∂π, ‖v y‖ ≤ 1)
    (sharp : ∀ᵐ y ∂π, S (v y) = (area y : ℂ) • v y)
    (intQ : Integrable (fun y => score ψ (v y)) π) :
    (∫ y, score ψ (v y) ∂π) ≤ π.real (area ⁻¹' {t}) := by
  have hm := meas (measurableSet_singleton t)
  rw [← integral_indicator_one hm]
  apply integral_mono_ae intQ ((integrable_const (1 : ℝ)).indicator hm)
  filter_upwards [normBound, sharp] with y hy hs
  by_cases heq : area y = t
  · have hh := norm_inner_le_norm (𝕜 := ℂ) ψ (v y)
    rw [unit, one_mul] at hh
    have bound := pow_le_pow_left₀ (norm_nonneg _) (hh.trans hy) 2
    simpa [score, heq] using bound
  · simp [heq, sharp_orthogonal S symm unit eigen heq hs]
end
end NullConeBoundary

theorem solution {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {π : Measure Y} [IsFiniteMeasure π] {area : Y → ℝ}
    (meas : Measurable area) (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric)
    {ψ : H} (unit : ‖ψ‖ = 1) {t : ℝ} (eigen : S ψ = (t : ℂ) • ψ)
    (v : Y → H) (normBound : ∀ᵐ y ∂π, ‖v y‖ ≤ 1)
    (sharp : ∀ᵐ y ∂π, S (v y) = (area y : ℂ) • v y)
    (intQ : Integrable (fun y => ‖inner ℂ ψ (v y)‖^2) π) :
    (∫ y, ‖inner ℂ ψ (v y)‖^2 ∂π) ≤ π.real (area ⁻¹' {t}) := by
  exact NullConeBoundary.checked_sharp_overlap_le_atom meas S symm unit eigen v normBound sharp intQ
