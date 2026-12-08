-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_tendsto_top_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:00:53.202587+00:00
-- url     : https://prove2.me/submissions/0d12c540-df50-47a7-9c5f-0f13226e8620

import Theorems.hex_80.hex_12.Thm_BOLDSelect_Balance_gammaRate_tendsto_top
import Theorems.hex_ad.hex_d0.Thm_BOLDSelect_Balance_assumptions_gamma

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ)
    (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hne : μx ≠ μy)
    (hμx : 0 < μx) (hμy : 0 < μy)
    (hNx : Tendsto (fun n => N n x) atTop atTop) (hNy : Tendsto (fun n => N n y) atTop atTop)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx)) (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    Tendsto (fun n => gammaRate Fam (N n) (θ n) x y) atTop (𝓝 ⊤) := by
  set lo : ℝ := min μx μy / 2 with hlo
  set hi : ℝ := max μx μy + 1 with hhi
  have hm : 0 < min μx μy := lt_min hμx hμy
  have h1 : lo < min μx μy := by rw [hlo]; linarith
  have h2 : max μx μy < hi := by rw [hhi]; linarith
  have hA := (assumptions_gamma Fam k hk hFam (fun _ => μx) (fun _ => lo) (fun _ => hi)
    (fun _ => by rw [hlo]; linarith) (fun _ => ⟨by linarith [min_le_max (a := μx) (b := μy)],
      lt_of_lt_of_le h1 (min_le_left _ _), lt_of_le_of_lt (le_max_left _ _) h2⟩)).2.2.1
  exact gammaRate_tendsto_top Fam (fun _ => lo) (fun _ => hi) hA N θ x y μx μy hne
    ⟨lt_of_lt_of_le h1 (min_le_left _ _), lt_of_le_of_lt (le_max_left _ _) h2⟩
    ⟨lt_of_lt_of_le h1 (min_le_right _ _), lt_of_le_of_lt (le_max_right _ _) h2⟩
    hNx hNy hθx hθy


