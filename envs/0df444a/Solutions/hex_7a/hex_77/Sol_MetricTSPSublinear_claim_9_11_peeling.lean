-- Prove2me | solution 1 for MetricTSPSublinear.claim_9_11_peeling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:57:13.847125+00:00
-- url     : https://prove2.me/submissions/a01ff5b6-7595-4d3b-9fec-150b75e0dca9

import Mathlib
import Definitions.hex_99.hex_35.Def_MTSPR_MATH3

theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph (Bool × V)) [DecidableRel H.Adj] (hH : ∀ a u b v, H.Adj (a, u) (b, v) → a ≠ b) (T : ℕ) :
    Fintype.card (Bool × V) ^ T * GraphMatching.matchingNumber H ≤
        ∑ f : Fin T → Bool × V, ((MTSPPEEL.run H T f).NI.card +
          GraphMatching.matchingNumber (MTSPPL.delVerts H (MTSPPEEL.run H T f).X)) ∧
      ∑ f : Fin T → Bool × V, ((MTSPPEEL.run H T f).NI.card +
          2 * GraphMatching.matchingNumber (MTSPPL.delVerts H (MTSPPEEL.run H T f).X)) ≤
        Fintype.card (Bool × V) ^ T * (2 * GraphMatching.matchingNumber H) :=
  ⟨MTSPPEEL.part4_lower' H T, MTSPPEEL.part4_upper_bipartite H hH T⟩
