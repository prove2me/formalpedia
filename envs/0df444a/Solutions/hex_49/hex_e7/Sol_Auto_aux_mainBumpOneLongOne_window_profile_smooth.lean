-- Prove2me | solution 1 for Auto.aux_mainBumpOneLongOne_window_profile_smooth
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:02:33.367952+00:00
-- url     : https://prove2.me/submissions/dc0c4e5a-a09d-454b-a0eb-16bad17f307f

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(phi : SchwartzMap ℝ ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (FourierTransform.fourier (fun x : ℝ => (phi x : ℂ))) := by
  set ψ : SchwartzMap ℝ ℂ := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM phi with hψd
  have hψ : (fun x : ℝ => (phi x : ℂ)) = (ψ : ℝ → ℂ) := by
    funext x; simp [hψd, SchwartzMap.postcompCLM_apply]
  rw [hψ, ← SchwartzMap.fourier_coe]
  exact (FourierTransform.fourier ψ).smooth ⊤
