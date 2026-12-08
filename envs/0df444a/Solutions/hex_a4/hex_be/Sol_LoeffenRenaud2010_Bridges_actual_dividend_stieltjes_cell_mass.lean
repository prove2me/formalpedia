-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_dividend_stieltjes_cell_mass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:22:10.635331+00:00
-- url     : https://prove2.me/submissions/a71f2d23-b889-4046-a0c0-0e5809b2a221

import Theorems.hex_d6.hex_ac.Thm_AvramDividend_Classical_avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit
import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.MeasureTheory.Measure.MeasureSpace

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {𝓕 : Filtration ℝ≥0 mΩ} (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D) (w : Ω) (a b : ℝ≥0) (hab : a ≤ b) :
    (dividendMeasure D w) (Ioc (a:ℝ) (b:ℝ)) =
      ENNReal.ofReal (rightLimit D b w-rightLimit D a w) := by
  let μ := dividendMeasure D w
  have ha0 : 0 ≤ (a:ℝ) := a.coe_nonneg
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hs : Icc (0:ℝ) (a:ℝ) ⊆ Icc (0:ℝ) (b:ℝ) := Icc_subset_Icc le_rfl hab'
  have ha : μ (Icc (0:ℝ) (a:ℝ)) = ENNReal.ofReal (rightLimit D a w) :=
    avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit D hD w a
  have hb : μ (Icc (0:ℝ) (b:ℝ)) = ENNReal.ofReal (rightLimit D b w) :=
    avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit D hD w b
  have H : Icc (0:ℝ) (b:ℝ) \ Icc 0 (a:ℝ) = Ioc (a:ℝ) (b:ℝ) := by
    ext z
    constructor
    · rintro ⟨hz,h'⟩
      exact ⟨lt_of_not_ge (fun h => h' ⟨hz.1,h⟩),hz.2⟩
    · rintro ⟨hz,hb'⟩
      exact ⟨⟨ha0.trans hz.le,hb'⟩,fun h => hz.not_ge h.2⟩
  have haR : 0 ≤ rightLimit D a w := by
    have H' := hD.2.1 w (show (0:ℝ≥0) ≤ a from zero_le)
    change D 0 w ≤ D a w at H'
    rw [hD.1 w] at H'
    exact H'.trans (dividendStrategy_le_rightLimit D hD w a)
  change μ (Ioc (a:ℝ) (b:ℝ)) = _
  rw [← H,measure_sdiff hs measurableSet_Icc.nullMeasurableSet (by rw [ha]; exact ENNReal.ofReal_ne_top),ha,hb,
    ENNReal.ofReal_sub _ haR]
