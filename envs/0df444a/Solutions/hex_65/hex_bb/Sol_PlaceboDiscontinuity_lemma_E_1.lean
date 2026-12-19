-- Prove2me | solution 1 for PlaceboDiscontinuity.lemma_E_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:08:37.205144+00:00
-- url     : https://prove2.me/submissions/3ab3f409-e5b3-4c2d-b9a5-c530e1366260
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_66.hex_38.Thm_PlaceboDiscontinuity_lemma_E_1_nondegenerate
import Theorems.hex_a9.hex_ff.Thm_PlaceboDiscontinuity_lemma_E_1_degenerate

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix PlaceboDiscontinuity

theorem solution {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} (O : Design q) (P : Measure Ω)
    (X : ℕ → Ω → Obs q) (hX : IsIIDSample P X O) (ε : ℝ) (hε : 0 < ε) (g : Side → ℝ → ℝ)
    (γ : Side → Vec q) (h7a : O.Assumption7a ε g) (h7b : O.Assumption7b ε g γ)
    (h7c : O.Assumption7c ε) (K : ℝ → ℝ) (h8 : Assumption8 K) (hn : ℕ → ℝ)
    (hpos : ∀ n, 0 < hn n) (hh0 : Tendsto hn atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * hn n) atTop atTop) (hmi : O.MeansIntegrable ε) (hui : O.DesignUI ε)
    (hlim : HasSideLim Side.minus (fun t => O.fD (O.dstar + t)) ∧
      (∀ j, HasSideLim Side.minus (O.muW j)) ∧ (∀ j, HasSideLim Side.minus (O.muZ j)) ∧
      ∀ j k, HasSideLim Side.minus (O.muZW j k)) :
    ConvInProbMat P (fun n ω => (⟨K, O.dstar, hn n, hn n⟩ : Tuning).QminusAvg (path X ω) n)
      ((O.fSide Side.minus * ∫ u in Ioi (0 : ℝ), K u) • O.covZW Side.minus) := by
  by_cases hκ : O.fSide Side.minus * ∫ u in Ioi (0 : ℝ), K u = 0
  · exact PlaceboDiscontinuity.lemma_E_1_degenerate O P X hX ε hε g γ h7a h7b h7c K h8 hn hpos hh0
      hnh hmi hui hlim hκ
  · exact PlaceboDiscontinuity.lemma_E_1_nondegenerate O P X hX ε hε g γ h7a h7b h7c K h8 hn hpos hh0
      hnh hmi hui hlim hκ
