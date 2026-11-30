-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.theorem_1_1_success_general
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:49:07.909387+00:00
-- url     : https://prove2.me/submissions/939af7a2-3a5d-4435-ad7c-00ab9181e44b

import Mathlib
import Theorems.hex_7a.hex_dd.Thm_DirectedGlobalMincut_Sampling_weighted_sampling_one_respect_bound

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (L : ℝ) (hL : 0 < L) (hcut : ∀ S, IsRootedCut r S → L ≤ ∑ e ∈ G.enteringArcs S, w e)
    (β : ℝ) (t : ℕ) (ht : ((n : ℝ) - 1) < (1 / 2 - β) * 2 ^ t) :
    ∃ μ : PMF (Finset (Fin m)), (∀ T ∈ μ.support, IsTree G r T) ∧
      ∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, w e ≤ (1 + β) * L →
        1 / 2 < ∑ T, (μ T).toReal * (if OneRespects G T S then 1 else 0) := by
  obtain ⟨μ, hμ, hb⟩ := weighted_sampling_one_respect_bound G r w hw L hL hcut t
  refine ⟨μ, hμ, fun S hS hSw => ?_⟩
  have h := hb S hS
  have h1 : (∑ e ∈ G.enteringArcs S, w e) / L ≤ 1 + β := by
    rw [div_le_iff₀ hL]; exact hSw
  have h2pos : (0 : ℝ) < 2 ^ t := by positivity
  have h2 : (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) < 1 / 2 - β := by
    rw [inv_pow, inv_mul_lt_iff₀ h2pos]; linarith
  linarith
