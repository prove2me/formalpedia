-- Prove2me | solution 1 for Mata2024.Bridges.canonicalLegCashPrefix
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:40:54.686978+00:00
-- url     : https://prove2.me/submissions/fe3b8667-f415-44c6-b653-f659a13b60f3

import Theorems.hex_78.hex_19.Thm_Noba2021_Bridges_reflectionPrefix
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Y Z : ℝ≥0 → ℝ) (x b : ℝ) (t : ℝ≥0) (h : ∀ s ≤ t, Y s = Z s) :
    let y (s : ℝ) := if s < 0 then 0 else x+Y s.toNNReal
    let z (s : ℝ) := if s < 0 then 0 else x+Z s.toNNReal
    (if 0 < b then Lst y b (t : ℝ) else (variationOnFromTo Y univ 0 t+Y t)/2+max x 0) =
      (if 0 < b then Lst z b (t : ℝ) else (variationOnFromTo Z univ 0 t+Z t)/2+max x 0) ∧
    (if 0 < b then Rst y b (t : ℝ) else (variationOnFromTo Y univ 0 t-Y t)/2+max (-x) 0) =
      (if 0 < b then Rst z b (t : ℝ) else (variationOnFromTo Z univ 0 t-Z t)/2+max (-x) 0) := by
  dsimp only
  by_cases hb : 0 < b
  · simp only [if_pos hb]
    apply Noba2021.Bridges.reflectionPrefix
    intro s hs
    by_cases hlt : s < 0
    · simp [hlt]
    · have hle : s.toNNReal ≤ t := by simpa using Real.toNNReal_mono hs
      simp only [if_neg hlt,h s.toNNReal hle]
  · simp only [if_neg hb,h t le_rfl]
    have Hv : variationOnFromTo Y univ 0 t = variationOnFromTo Z univ 0 t := by
      rw [variationOnFromTo.eq_of_le _ _ (show (0:ℝ≥0) ≤ t from bot_le),
        variationOnFromTo.eq_of_le _ _ (show (0:ℝ≥0) ≤ t from bot_le),univ_inter]
      exact congrArg ENNReal.toReal (eVariationOn.congr (fun s hs => h s hs.2))
    simp only [Hv,and_self]
