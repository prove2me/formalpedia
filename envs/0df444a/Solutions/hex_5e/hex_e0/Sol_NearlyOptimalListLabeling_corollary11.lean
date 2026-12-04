-- Prove2me | solution 1 for NearlyOptimalListLabeling.corollary11
-- status  : ACCEPTED   (prove)
-- author  : @rainrat
-- created : 2026-12-04T21:48:02.993249+00:00
-- url     : https://prove2.me/submissions/c3195e4c-fed9-4dfb-8a28-d285df34fd8a

import Theorems.hex_d0.hex_d0.Thm_NearlyOptimalListLabeling_lemma10

open NearlyOptimalListLabeling
open NearlyOptimalListLabeling.WindowExperiment

theorem solution (E : WindowExperiment) (hfit : E.Fits)
    (hne : 0 < E.directions.length) (hbeta : 1000 * E.maxScale ≤ E.beta)
    (halpha : 100 * E.beta ≤ E.effectiveAlpha) :
    E.moment (fun k v => E.stoppedDrift k v ^ 2) ≤
      (100 * E.maxScale / E.beta) * E.moment (fun k v => E.stoppedDrift k v) +
        (1 / 2 : ℝ) ^ E.maxScale := by
  classical
  by_cases hdense : E.initialFree ≤ 1 / 2
  · have hd : E.initialFree ≤ (2 : ℝ)⁻¹ := by simpa using hdense
    simpa [WindowExperiment.stoppedDrift, hd] using
      (NearlyOptimalListLabeling.lemma10 E hfit hne hbeta halpha hdense)
  · have hd : ¬ E.initialFree ≤ (2 : ℝ)⁻¹ := by simpa using hdense
    simp [WindowExperiment.stoppedDrift, WindowExperiment.moment, hd]
