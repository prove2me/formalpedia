-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.weighted_sampling_one_respect_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:15:11.231428+00:00
-- url     : https://prove2.me/submissions/611e11a4-1f22-439d-bf7c-8e24e74ba0f7

import Mathlib
import Theorems.hex_21.hex_e0.Thm_DirectedGlobalMincut_Sampling_dominates_iff_cuts
import Theorems.hex_af.hex_c0.Thm_DirectedGlobalMincut_Sampling_dominated_sampling_one_respect

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (L : ℝ) (hL : 0 < L) (hcut : ∀ S, IsRootedCut r S → L ≤ ∑ e ∈ G.enteringArcs S, w e)
    (t : ℕ) :
    ∃ μ : PMF (Finset (Fin m)), (∀ T ∈ μ.support, IsTree G r T) ∧
      ∀ S, IsRootedCut r S →
        2 - (∑ e ∈ G.enteringArcs S, w e) / L - (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) ≤
          ∑ T, (μ T).toReal * (if OneRespects G T S then 1 else 0) := by
  have hsum : ∀ S : Finset (Fin n), ∑ e ∈ G.enteringArcs S, w e / L =
      (∑ e ∈ G.enteringArcs S, w e) / L := fun S => by rw [Finset.sum_div]
  have hdom : Dominates G r (fun e => w e / L) := by
    rw [dominates_iff_cuts]
    refine ⟨fun e => div_nonneg (hw e) hL.le, fun S hS => ?_⟩
    rw [hsum S, le_div_iff₀ hL, one_mul]
    exact hcut S hS
  obtain ⟨μ, hμ, -, hμ2⟩ := dominated_sampling_one_respect G r _ hdom t
  refine ⟨μ, hμ, fun S hS => ?_⟩
  have := hμ2 S hS
  rw [hsum S] at this
  exact this
