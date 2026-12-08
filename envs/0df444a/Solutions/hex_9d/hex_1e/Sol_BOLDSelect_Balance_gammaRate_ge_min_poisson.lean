-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_ge_min_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:17:36.183479+00:00
-- url     : https://prove2.me/submissions/49868481-360d-484f-bc0d-bf5980f44ed8

import Theorems.hex_28.hex_33.Thm_BOLDSelect_Balance_gammaRate_ge_min
import Theorems.hex_d5.hex_fd.Thm_BOLDSelect_Balance_assumptions_poisson

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hμx : 0 < μx)
    (hμy : 0 < μy) (hne : μx ≠ μy)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ENNReal.ofReal c * (min (N n x) (N n y) : ℕ) ≤ gammaRate Fam (N n) (θ n) x y := by
  by_cases hxy : x = y
  · subst hxy
    exact absurd (tendsto_nhds_unique hθx hθy) hne
  classical
  set μ : Fin M → ℝ := fun z => if z = x then μx else μy with hμ
  have ex : μ x = μx := by simp [hμ]
  have ey : μ y = μy := by simp [hμ, Ne.symm hxy]
  set c := min μx μy / 2 with hc
  set d := max μx μy + 1 with hd
  have hc0 : 0 < c := by rw [hc]; exact half_pos (lt_min hμx hμy)
  have hcd : c ≤ d := by
    have := min_le_max (a := μx) (b := μy)
    have : min μx μy / 2 ≤ min μx μy := half_le_self (le_min hμx.le hμy.le)
    rw [hc, hd]; linarith
  have hA1 := (assumptions_poisson Fam hFam (fun _ => c) (fun _ => d) (fun _ => hc0)
    (fun _ => hcd)).2.1
  have hmem : ∀ m, 0 < m → m ≤ max μx μy → min μx μy ≤ m → m ∈ Ioo c d := by
    intro m hm h1 h2
    constructor
    · rw [hc]; linarith [half_lt_self (lt_min hμx hμy)]
    · rw [hd]; linarith
  have h1 : μ x ∈ Ioo ((fun _ => c) x) ((fun _ => d) x) := by
    rw [ex]; exact hmem μx hμx (le_max_left _ _) (min_le_left _ _)
  have h2 : μ y ∈ Ioo ((fun _ => c) y) ((fun _ => d) y) := by
    rw [ey]; exact hmem μy hμy (le_max_right _ _) (min_le_right _ _)
  exact gammaRate_ge_min Fam μ (fun _ => c) (fun _ => d) hA1 N θ x y (by rw [ex, ey]; exact hne)
    h1 h2 (by rw [ex]; exact hθx) (by rw [ey]; exact hθy)


