-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_tendsto_top_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:00:54.115553+00:00
-- url     : https://prove2.me/submissions/b34e0f4a-688d-45db-8a14-3224e74f4f78

import Theorems.hex_80.hex_12.Thm_BOLDSelect_Balance_gammaRate_tendsto_top
import Theorems.hex_ff.hex_91.Thm_BOLDSelect_Balance_assumptions_gaussian

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hne : μx ≠ μy)
    (hNx : Tendsto (fun n => N n x) atTop atTop) (hNy : Tendsto (fun n => N n y) atTop atTop)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx)) (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    Tendsto (fun n => gammaRate Fam (N n) (θ n) x y) atTop (𝓝 ⊤) := by
  by_cases hxy : x = y
  · subst hxy
    exact absurd (tendsto_nhds_unique hθx hθy) hne
  classical
  set μ : Fin M → ℝ := fun z => if z = x then μx else μy with hμ
  have hA := (assumptions_gaussian Fam s hs hFam μ).2.1
  have ex : μ x = μx := by simp [hμ]
  have ey : μ y = μy := by simp [hμ, Ne.symm hxy]
  exact gammaRate_tendsto_top Fam (fun z => μ z - 1) (fun z => μ z + 1) hA N θ x y μx μy hne
    ⟨by rw [ex]; linarith, by rw [ex]; linarith⟩ ⟨by rw [ey]; linarith, by rw [ey]; linarith⟩
    hNx hNy hθx hθy


