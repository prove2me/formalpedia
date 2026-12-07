-- Prove2me | solution 1 for StaticProphetSec.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T18:30:50.166784+00:00
-- url     : https://prove2.me/submissions/fc188698-d4df-4248-ba5c-8946be335ecf

import Mathlib
import Definitions.hex_a5.hex_bd.Def_StaticProphetSec_performance
import Definitions.hex_03.hex_69.Def_StaticProphetSec_expUtil
import Definitions.hex_1b.hex_d3.Def_StaticProphetSec_expAR
import Definitions.hex_6c.hex_19.Def_StaticProphetSec_prophet
import Definitions.hex_c5.hex_b7.Def_StaticProphetSec_lpValue
import Theorems.hex_3b.hex_4c.Thm_StaticProphetSec_lemma_10
import Theorems.hex_cf.hex_a9.Thm_StaticProphetSec_lemma_11

open MeasureTheory StaticProphetSec
open scoped ENNReal

theorem solution {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, μ i (Set.Iio 0) = 0)
    (t p : ℝ) (ht : 0 ≤ t) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prophet k μ ≤ lpValue k μ ∧
    min (expUtil k μ t p) (expAR k μ t p) * lpValue k μ ≤ performance k μ t p := by
  obtain ⟨hPHT, hLP⟩ := lemma_10 k hk μ hμ t ht
  have hST := lemma_11 k hk μ hμ t p ht hp0 hp1
  refine ⟨hPHT, ?_⟩
  calc
    min (expUtil k μ t p) (expAR k μ t p) * lpValue k μ
      ≤ min (expUtil k μ t p) (expAR k μ t p) * (ENNReal.ofReal t * (k : ℝ≥0∞) + U t μ) := by
        gcongr
    _ = ENNReal.ofReal t * (k : ℝ≥0∞) * min (expUtil k μ t p) (expAR k μ t p) +
        U t μ * min (expUtil k μ t p) (expAR k μ t p) := by
        rw [mul_add, mul_comm (min _ _), mul_comm (min _ _)]
    _ ≤ ENNReal.ofReal t * (k : ℝ≥0∞) * expUtil k μ t p + U t μ * expAR k μ t p := by
        exact add_le_add (by gcongr; exact min_le_left _ _) (by gcongr; exact min_le_right _ _)
    _ ≤ performance k μ t p := hST
