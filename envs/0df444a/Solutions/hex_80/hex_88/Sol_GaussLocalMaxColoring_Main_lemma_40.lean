-- Prove2me | solution 1 for GaussLocalMaxColoring.Main.lemma_40
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-04T15:15:06.430788+00:00
-- url     : https://prove2.me/submissions/868d98d9-9fbf-465e-b0bb-dea0edaa16a3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e7.hex_a3.Def_GaussLocalMaxColoring_Main_Section5
import Theorems.hex_5d.hex_95.Thm_GaussLocalMaxColoring_Main_lemma_40_case1
import Theorems.hex_68.hex_73.Thm_GaussLocalMaxColoring_Main_lemma_40_case2_upper
import Theorems.hex_d6.hex_54.Thm_GaussLocalMaxColoring_Main_lemma_40_case2_lower

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open RecGaussColoring.Main
open Classical
open GaussLocalMaxColoring.Main

/-- Lemma 40 from its three registered parts: Case 1, Case 2 for `2.15 ≤ A ≤ A₀`, and Case 2 for
`1.968 ≤ A ≤ 2.15`. -/
theorem solution (A ρ : ℝ) (hA1 : 1968 / 1000 ≤ A) (hA2 : A ≤ A0) (hρ1 : -(1 / 2) ≤ ρ)
    (hρ2 : ρ < 1) :
    (qA A ρ < qc ρ →
      (∃ a b μ c κ θ : ℝ, L40Case1 A ρ a b μ c κ θ) ∧ 0 < qA A ρ / Real.sqrt (1 - ρ ^ 2)) ∧
    (ρ = -(1 / 2) → (∃ a b μ c κ θ : ℝ, L40Case2 A a b μ c κ θ) ∧ 0 < A) := by
  refine ⟨fun hq => lemma_40_case1 A ρ hA1 hA2 hρ1 hρ2 hq, fun _ => ⟨?_, by linarith⟩⟩
  rcases le_total A (215 / 100) with h | h
  · exact lemma_40_case2_lower A hA1 h
  · exact lemma_40_case2_upper A h hA2
