-- Prove2me | solution 1 for BroughanRH.hilbertPolya
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-11-23T18:38:24.874554+00:00
-- url     : https://prove2.me/submissions/24d059ff-e8b3-48b6-9457-cf399f89a268

import Mathlib
import Theorems.hex_d3.hex_18.Thm_riemann_hypothesis

theorem solution :
    ∀ ρ η : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ = 1/2 + Complex.I*η →
      ∃ T : ℂ →L[ℂ] ℂ, IsSelfAdjoint T ∧ ∃ v : ℂ, v ≠ 0 ∧ T v = η*v := by
  intro ρ η hz h0 h1 hρ
  have hre : ρ.re = 1/2 := by
    apply riemann_hypothesis ρ hz
    · rintro ⟨n, rfl⟩
      simp at h0
      have : (0:ℝ) ≤ n := n.cast_nonneg
      linarith
    · rintro rfl
      simp at h1
  have him : η.im = 0 := by
    have := congrArg Complex.re hρ
    simp at this
    linarith
  have hη : η = ((η.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  refine ⟨η • (1 : ℂ →L[ℂ] ℂ), ?_, 1, one_ne_zero, ?_⟩
  · refine IsSelfAdjoint.smul ?_ (IsSelfAdjoint.one _)
    rw [hη]; exact Complex.conj_ofReal _
  · simp
