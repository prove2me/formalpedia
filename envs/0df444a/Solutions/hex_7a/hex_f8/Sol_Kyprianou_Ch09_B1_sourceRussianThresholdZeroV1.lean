-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianThresholdZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:33:33.384645+00:00
-- url     : https://prove2.me/submissions/a3fb9e4f-f1f3-46c1-99d7-818cc75c6724

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- The source Russian threshold is zero if the discount is at least
the bounded-variation upward drift and W(0) has its drift value. -/
theorem solution (q d : ℝ) (W : ℝ → ℝ)
    (hd : 0 < d) (hq : d ≤ q) (hW : W 0 = 1 / d) :
    russianThreshold q W = 0 := by
  have hmem : (0 : ℝ) ∈ {u : ℝ | 0 ≤ u ∧ scaleZ q W u ≤ q * W u} := by
    change 0 ≤ (0 : ℝ) ∧ scaleZ q W 0 ≤ q * W 0
    refine ⟨le_rfl, ?_⟩
    rw [hW]
    simp only [scaleZ, max_self, intervalIntegral.integral_same, mul_zero, add_zero]
    calc
      1 ≤ q / d := (le_div_iff₀ hd).2 (by simpa using hq)
      _ = q * (1 / d) := (mul_one_div q d).symm
  have hb : ∀ u ∈ {u : ℝ | 0 ≤ u ∧ scaleZ q W u ≤ q * W u}, (0 : ℝ) ≤ u :=
    fun _ hu => hu.1
  unfold russianThreshold
  exact le_antisymm (csInf_le ⟨0, hb⟩ hmem) (le_csInf ⟨0, hmem⟩ hb)
