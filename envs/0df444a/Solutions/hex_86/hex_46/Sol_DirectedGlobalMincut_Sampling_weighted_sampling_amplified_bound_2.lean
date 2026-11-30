-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.weighted_sampling_amplified_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:23:00.282047+00:00
-- url     : https://prove2.me/submissions/dc3b2d13-765c-4b74-8b84-77a13c2cc8a9

import Mathlib
import Theorems.hex_7a.hex_dd.Thm_DirectedGlobalMincut_Sampling_weighted_sampling_one_respect_bound
import Theorems.hex_d6.hex_74.Thm_DirectedGlobalMincut_Sampling_repetition_exact

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (L : ℝ) (hL : 0 < L) (hcut : ∀ S, IsRootedCut r S → L ≤ ∑ e ∈ G.enteringArcs S, w e)
    (t R : ℕ) :
    ∃ μ : PMF (Finset (Fin m)), (∀ T ∈ μ.support, IsTree G r T) ∧
      ∀ S, IsRootedCut r S →
        ∑ x : Fin R → Finset (Fin m), (∏ i, (μ (x i)).toReal) *
            (if ∀ i, ¬ OneRespects G (x i) S then 1 else 0) ≤
          ((∑ e ∈ G.enteringArcs S, w e) / L + (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) - 1) ^ R := by
  obtain ⟨μ, hμ, hb⟩ := weighted_sampling_one_respect_bound G r w hw L hL hcut t
  refine ⟨μ, hμ, fun S hS => ?_⟩
  have h := (repetition_exact μ (fun T => OneRespects G T S) R).2 _ (hb S hS)
  have e : 1 - (2 - (∑ e ∈ G.enteringArcs S, w e) / L - (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1)) =
      (∑ e ∈ G.enteringArcs S, w e) / L + (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) - 1 := by ring
  rw [e] at h
  convert h using 1
