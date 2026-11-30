-- Prove2me | solution 1 for NullConeBoundary.packet_overlap_bound
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T08:08:12.585644+00:00
-- url     : https://prove2.me/submissions/1d1033df-7ff8-45fd-b255-5937e635acbb

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace NullConeBoundary
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def normalized (q : H) : H := (‖q‖⁻¹ : ℂ) • q
def score (e q : H) : ℝ := ‖inner ℂ e q‖^2

theorem unit_of_nonzero {q : H} (hq : q ≠ 0) : ‖normalized q‖ = 1 :=
  norm_smul_inv_norm hq

theorem normalized_score (e q : H) : score e (normalized q) = score e q / ‖q‖^2 := by
  simp [score, normalized, inner_smul_right, div_eq_mul_inv]
  ring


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

end
end NullConeBoundary

namespace NullConeBoundary
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
variable {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def band (area : Y → ℝ) (t r : ℝ) : Set Y := {y | |t-area y| ≤ r}

theorem band_measurable {area : Y → ℝ} (harea : Measurable area) (t r : ℝ) :
    MeasurableSet (band area t r) :=
  measurableSet_le (continuous_abs.measurable.comp (measurable_const.sub harea)) measurable_const

/-- Quantitative test for packets having small mean square area residual.
The proof separates a small area band from its complement. -/
theorem checked_packet_overlap_bound {π : Measure Y} [IsFiniteMeasure π] {area : Y → ℝ}
    (meas : Measurable area) (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric) {ψ : H}
    (unit : ‖ψ‖ = 1) {t : ℝ} (eigen : S ψ = (t : ℂ) • ψ)
    (v : Y → H) (normBound : ∀ᵐ y ∂π, ‖v y‖ ≤ 1)
    (intQ : Integrable (fun y => score ψ (v y)) π)
    (intE : Integrable (fun y => ‖S (v y) - (area y : ℂ) • v y‖^2) π)
    {r : ℝ} (hr : 0 < r) :
    (∫ y, score ψ (v y) ∂π) ≤ π.real (band area t r) +
      (∫ y, ‖S (v y) - (area y : ℂ) • v y‖^2 ∂π) / r^2 := by
  let f := (band area t r).indicator (fun _ => (1 : ℝ))
  let err (y : Y) := ‖S (v y) - (area y : ℂ) • v y‖^2
  have intF : Integrable f π := (integrable_const _).indicator (band_measurable meas t r)
  have intG : Integrable (fun y => err y / r^2) π := intE.div_const _
  have h : ∀ᵐ y ∂π, score ψ (v y) ≤ f y + err y / r^2 := by
    filter_upwards [normBound] with y normY
    by_cases hy : y ∈ band area t r
    · have h1 := norm_inner_le_norm (𝕜 := ℂ) ψ (v y)
      rw [unit, one_mul] at h1
      have below := h1.trans normY
      have err0 : 0 ≤ err y / r^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
      simp [f, hy, score]
      nlinarith only [err0, mul_nonneg (sub_nonneg.mpr below) (by positivity : 0 ≤ 1 + ‖inner ℂ ψ (v y)‖)]
    · have away : r < |t - area y| := lt_of_not_ge hy
      have h1 := (mul_le_mul_of_nonneg_right away.le (norm_nonneg _)).trans
        (residual_bounds_overlap S symm unit eigen (area y) (v y))
      have square := pow_le_pow_left₀ (mul_nonneg hr.le (norm_nonneg _)) h1 2
      simp only [f, indicator_of_notMem hy, zero_add]
      apply (le_div_iff₀ (sq_pos_of_pos hr)).2
      simpa [score, err, mul_pow, mul_comm] using square
  calc (∫ y, score ψ (v y) ∂π) ≤ ∫ y, f y + err y / r^2 ∂π :=
         integral_mono_ae intQ (intF.add intG) h
       _ = _ := by
         rw [integral_add intF intG, integral_div, integral_indicator_const 1 (band_measurable meas t r)]
         simp [err]


end
end NullConeBoundary

open MeasureTheory Filter Set
open scoped Topology

theorem solution {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : Measure Y} [IsFiniteMeasure π] {area : Y → ℝ}
    (meas : Measurable area) (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric) {ψ : H}
    (unit : ‖ψ‖ = 1) {t : ℝ} (eigen : S ψ = (t : ℂ) • ψ)
    (v : Y → H) (normBound : ∀ᵐ y ∂π, ‖v y‖ ≤ 1)
    (intQ : Integrable (fun y => ‖inner ℂ ψ (v y)‖^2) π)
    (intE : Integrable (fun y => ‖S (v y) - (area y : ℂ) • v y‖^2) π)
    {r : ℝ} (hr : 0 < r) :
    (∫ y, ‖inner ℂ ψ (v y)‖^2 ∂π) ≤ π.real { y | |t - area y| ≤ r } +
      (∫ y, ‖S (v y) - (area y : ℂ) • v y‖^2 ∂π) / r^2 := by
  exact NullConeBoundary.checked_packet_overlap_bound meas S symm unit eigen v normBound intQ intE hr
