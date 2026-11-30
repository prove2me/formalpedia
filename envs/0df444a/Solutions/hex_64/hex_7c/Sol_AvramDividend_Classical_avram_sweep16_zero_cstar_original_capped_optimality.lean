-- Prove2me | solution 1 for AvramDividend.Classical.avram_sweep16_zero_cstar_original_capped_optimality
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-05T12:50:01.266739+00:00
-- url     : https://prove2.me/submissions/e41141f6-1974-46f5-8966-2208180661de

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_2a.hex_17.Thm_AvramDividend_Classical_barrier_cstar_attains_value_all_capital
import Theorems.hex_72.hex_a2.Thm_AvramDividend_Classical_zero_cap_boundary_value_package
import Theorems.hex_a7.hex_7b.Thm_AvramDividend_Classical_zero_cap_value_upper_bound_of_zero_bound

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hzero : cstar W = 0) :
    ∀ x : ℝ, 0 ≤ x →
      valueFunctionLe X q (cstar W) x = ENNReal.ofReal (vcstar W x) := by
  have hc : cstar W < ⊤ := by
    simpa [hzero] using (show (0 : ℝ≥0∞) < ⊤ by simp)
  obtain ⟨hval, hzeroValue⟩ :=
    zero_cap_boundary_value_package X hX q hq W hW
  intro x hx
  have hBound :=
    zero_cap_value_upper_bound_of_zero_bound
      X q W hzeroValue hval x hx
  have hUpper :
      valueFunctionLe X q (cstar W) x ≤ ENNReal.ofReal (vcstar W x) := by
    simpa [vcstar, hzero] using hBound
  obtain ⟨hD, hValue⟩ :=
    barrier_cstar_attains_value_all_capital X hX q hq W hW hc x hx
  have hLower :
      dividendValue X q x (barrierStrategy X x (cstar W).toReal) ≤
        valueFunctionLe X q (cstar W) x := by
    unfold valueFunctionLe
    exact le_iSup_of_le (barrierStrategy X x (cstar W).toReal)
      (le_iSup_of_le hD (le_refl _))
  rw [hValue] at hLower
  exact le_antisymm hUpper hLower
