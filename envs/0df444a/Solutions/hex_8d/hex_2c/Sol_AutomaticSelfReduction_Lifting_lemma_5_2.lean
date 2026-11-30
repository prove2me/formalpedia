-- Prove2me | solution 1 for AutomaticSelfReduction.Lifting.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:22:20.085603+00:00
-- url     : https://prove2.me/submissions/a7fb2b47-40e4-43b7-adf9-c2f44ba7efaa

import Theorems.hex_34.hex_03.Thm_AutomaticSelfReduction_Lifting_lemma_5_2_swap
import Theorems.hex_a3.hex_82.Thm_AutomaticSelfReduction_Lifting_observation_4_1
import Theorems.hex_5d.hex_99.Thm_AutomaticSelfReduction_Lifting_equiv_transport
open MeasureTheory
open AutomaticSelfReduction.Lifting in
theorem solution {L : Type} [Fintype L] [DecidableEq L] {Δ δ : ℕ} (P : Problem L Δ δ)
    (hN : P.IsNormalized) (h2 : P.TwoSeparated) (b : ℕ) (hb : P.Dominant b)
    {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (n T : ℕ) (hT : 1 ≤ T) (𝒢 : Set (Instance n Δ δ))
    (hgirth : ∀ G ∈ 𝒢, G.GirthAtLeast (2 * T + 3))
    (ε : ℝ) (A : Algorithm S L Δ δ T)
    (hA : ∀ G ∈ 𝒢, expWhiteError P μ A G = 0 ∧ expError P μ A G ≤ ENNReal.ofReal ε) :
    ∃ A' : Algorithm S (RLabel P) δ Δ (T - 1),
      A'.WhiteValid (R P) ∧
        ∀ G ∈ 𝒢, expError (R P) μ A' G.swap ≤ ENNReal.ofReal (16 * (1 + b) * ε) := by
  obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  have hg' : ∀ G ∈ 𝒢, G.GirthAtLeast (2 * t + 5) := by
    intro G hG
    have := hgirth G hG
    convert this using 1
    push_cast; ring
  obtain ⟨A'', hv, hbd⟩ := lemma_5_2_swap P hN h2 b hb μ n t 𝒢 hg' A (fun G hG => (hA G hG).1)
  obtain ⟨e⟩ := observation_4_1 P hN h2
  obtain ⟨A', hv', heq⟩ := equiv_transport μ e A''
  refine ⟨A', hv' hv, fun G hG => ?_⟩
  refine (heq G.swap).le.trans ?_
  have hc : ENNReal.ofReal (16 * (1 + (b : ℝ))) = 16 * (1 + (b : ENNReal)) := by
    rw [show (16 * (1 + (b : ℝ))) = ((16 * (1 + b) : ℕ) : ℝ) by push_cast; ring,
      ENNReal.ofReal_natCast]
    push_cast; ring
  rw [ENNReal.ofReal_mul (by positivity), hc]
  exact (hbd G hG).trans (by gcongr; exact (hA G hG).2)
