-- Prove2me | solution 1 for BOLDSelect.Balance.rateE_tendsto_zero_of_sub
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:59:06.279375+00:00
-- url     : https://prove2.me/submissions/a1272d71-aeb4-42e8-b9ae-bf08f4844b09

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (a b : Fin M → ℝ)
    (hA2 : Assumption2 Fam a b) (y : Fin M) (m : ℝ) (hm : m ∈ Ioo (a y) (b y))
    (t u : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 m)) (hu : Tendsto (fun n => u n - t n) atTop (𝓝 0)) :
    Tendsto (fun n => rateE Fam y (u n) (t n)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases htop : ε = ⊤
  · exact Eventually.of_forall fun n => htop ▸ le_top
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  obtain ⟨δ, hδ, h2⟩ := (hA2 y).2 ε.toReal he
  have hH : ∀ᶠ n in atTop, t n ∈ Icc (a y) (b y) :=
    ht (Icc_mem_nhds hm.1 hm.2)
  have hδ' : ∀ᶠ n in atTop, |u n - t n| < δ := by
    have := (Metric.tendsto_nhds.1 hu) δ hδ
    filter_upwards [this] with n hn
    rwa [Real.dist_eq, sub_zero] at hn
  filter_upwards [hH, hδ'] with n hn hd
  have hlt := (h2 (t n) hn (u n) hd).1
  unfold rateE
  calc (rateI Fam y (u n) (t n)).toENNReal ≤ ((ε.toReal : ℝ) : EReal).toENNReal :=
        EReal.toENNReal_le_toENNReal hlt.le
    _ = ε := by
        rw [show ((ε.toReal : ℝ) : EReal) = ((ENNReal.ofReal ε.toReal : ℝ≥0∞) : EReal) by
          rw [EReal.coe_ennreal_ofReal, max_eq_left he.le], EReal.toENNReal_coe,
          ENNReal.ofReal_toReal htop]

