-- Prove2me | solution 1 for RTP.erdos_probabilistic_lower_fixed
-- status  : ACCEPTED   (disprove)
-- author  : @mambocab
-- created : 2026-12-13T14:21:20.92276+00:00
-- url     : https://prove2.me/submissions/ea54191e-ae04-47e4-b5f8-54c1f808f41a

import Definitions.hex_31.hex_83.Def_RTP_Ramsey_fixed

open RTP

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

-- At k = 2 there are 2 ^ 1 = 2 vertices, and the pair is either an edge or a non-edge.
theorem solution : ¬ (∀ k : ℕ, 2 ≤ k →
    ∃ G : SimpleGraph (Fin (2 ^ (k / 2))), IsRamseyGraph k G) := by
  intro h
  obtain ⟨G, hc, hi⟩ := h 2 le_rfl
  have hu : (Finset.univ : Finset (Fin (2 ^ (2 / 2)))).card = 2 := by simp
  by_cases hA : G.Adj 0 1
  · refine hc ⟨Finset.univ, hu, fun a b _ _ hab => ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all [G.adj_comm]
  · refine hi ⟨Finset.univ, hu, fun a b _ _ hab => ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all [G.adj_comm]

