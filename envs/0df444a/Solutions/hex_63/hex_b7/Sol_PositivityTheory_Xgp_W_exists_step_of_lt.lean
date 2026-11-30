-- Prove2me | solution 1 for PositivityTheory.Xgp.W.exists_step_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:41:14.928566+00:00
-- url     : https://prove2.me/submissions/3b53af98-fe4c-4805-82cf-3d8c033e4de9

import Mathlib
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {N j : ℕ}
namespace PositivityTheory.Xgp.W
theorem _root_.solution (hj : j ≤ N) {r c : Fin N} (h : c < r) (hs : ((r : ℕ) < N - j ↔ (c : ℕ) < N - j)) :
    ∃ i, IsProperStep N j i ∧ c ∈ stepCols N j i ∧ ∀ a ∈ stepCols N j i, a ≤ c := by
  have h' : (c : ℕ) < r := h
  have hr := r.2
  by_cases e : (c : ℕ) < N - j
  · have := hs.2 e
    refine ⟨⟨c + j, by omega⟩, ⟨by simp only; omega, by simp only; omega⟩, ?_, fun a ha => ?_⟩
    · simp only [stepCols, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [if_neg (by omega)]; omega
    · simp only [stepCols, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [if_neg (by omega)] at ha
      show (a : ℕ) ≤ c
      omega
  · refine ⟨⟨c - (N - j), by omega⟩, ⟨by simp only; omega, by simp only; omega⟩, ?_, fun a ha => ?_⟩
    · simp only [stepCols, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [if_pos (by omega)]; omega
    · simp only [stepCols, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [if_pos (by omega)] at ha
      show (a : ℕ) ≤ c
      omega
end PositivityTheory.Xgp.W
