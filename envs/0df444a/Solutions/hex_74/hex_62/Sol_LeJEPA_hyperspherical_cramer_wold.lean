-- Prove2me | solution 1 for LeJEPA.hyperspherical_cramer_wold
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-03T22:22:58.02662+00:00
-- url     : https://prove2.me/submissions/7494069d-3be5-46c8-8205-a279afe26972

import Mathlib
import Definitions.hex_48.hex_7c.Def_LeJEPA_Basic

open MeasureTheory Matrix Filter Topology
open scoped ENNReal InnerProductSpace

open LeJEPA

namespace LeJEPAAux

/-- The characteristic function of the projection `⟪u, ·⟫_# m` at `r` is that of `m` at `r • u`. -/
theorem charFun_map_inner {d : ℕ} (m : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    charFun (m.map (fun x => ⟪u, x⟫_ℝ)) r = charFun m (r • u) := by
  rw [charFun_apply_real, charFun_apply,
    integral_map (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin d) => ⟪u, x⟫_ℝ).aemeasurable
      (by fun_prop : Continuous fun y : ℝ => Complex.exp (r * y * Complex.I)).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [real_inner_smul_right, real_inner_comm u x]
  push_cast
  rfl

theorem decomp {d : ℕ} (t : EuclideanSpace ℝ (Fin d)) (ht : t ≠ 0) :
    ‖(‖t‖⁻¹ • t)‖ = 1 ∧ t = ‖t‖ • (‖t‖⁻¹ • t) := by
  have h : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
  refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h], ?_⟩
  rw [smul_smul, mul_inv_cancel₀ h, one_smul]

end LeJEPAAux

theorem solution {d : ℕ} :
    (∀ μ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      ((∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
          (μ : Measure _).map (fun x => ⟪u, x⟫_ℝ) = (ν : Measure _).map (fun x => ⟪u, x⟫_ℝ)) ↔ μ = ν)) ∧
    (∀ (μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))),
      Tendsto μs atTop (𝓝 μ) ↔
      ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
        Tendsto (fun n => (μs n).map (f := fun x => ⟪u, x⟫_ℝ) (by fun_prop)) atTop
          (𝓝 (μ.map (f := fun x => ⟪u, x⟫_ℝ) (by fun_prop)))) := by
  refine ⟨fun μ ν => ⟨fun h => ?_, fun h u _ => by rw [h]⟩, fun μs μ => ⟨fun h u _ => ?_, fun h => ?_⟩⟩
  · have hc : charFun (μ : Measure (EuclideanSpace ℝ (Fin d))) =
        charFun (ν : Measure (EuclideanSpace ℝ (Fin d))) := by
      funext t
      by_cases ht : t = 0
      · simp [ht, charFun_zero]
      · obtain ⟨hu, hdec⟩ := LeJEPAAux.decomp t ht
        rw [hdec, ← LeJEPAAux.charFun_map_inner, ← LeJEPAAux.charFun_map_inner, h _ hu]
    have hm : (μ : Measure (EuclideanSpace ℝ (Fin d))) = ν := Measure.ext_of_charFun hc
    exact ProbabilityMeasure.toMeasure_injective hm
  · exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ h (by fun_prop)
  · rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    intro t
    by_cases ht : t = 0
    · simp [ht, charFun_zero]
    · obtain ⟨hu, hdec⟩ := LeJEPAAux.decomp t ht
      have h1 := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp (h _ hu)) ‖t‖
      simp only [ProbabilityMeasure.toMeasure_map, LeJEPAAux.charFun_map_inner] at h1
      rw [hdec]
      exact h1
