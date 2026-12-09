-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.dividendIcoMassDifference
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:08:06.524647+00:00
-- url     : https://prove2.me/submissions/1e72b289-c780-4a31-8f17-353ebabfabd6

import Theorems.hex_56.hex_47.Thm_AvramDividend_Classical_dividendMeasure_Ico_zero_eq_dividendValue
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {𝓕 : Filtration ℝ≥0 mΩ} (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (s t : ℝ≥0) (hst : s ≤ t) :
    (dividendMeasure D ω).real (Ico (s:ℝ) (t:ℝ)) = D t ω-D s ω := by
  let μ := dividendMeasure D ω
  have H (u : ℝ≥0) : μ (Ico 0 (u:ℝ)) = ENNReal.ofReal (D u ω) :=
    dividendMeasure_Ico_zero_eq_dividendValue D hD ω u
  have hm (u : ℝ≥0) : 0 ≤ D u ω := by
    have H := hD.2.1 ω (show (0:ℝ≥0) ≤ u from bot_le)
    simpa only [hD.1 ω] using H
  have hμ : μ (Ico 0 (t:ℝ)) ≠ ⊤ := by rw [H t]; exact ENNReal.ofReal_ne_top
  have hμ' : μ (Ico (s:ℝ) (t:ℝ)) ≠ ⊤ := ne_of_lt
    ((measure_mono (Ico_subset_Ico_left s.coe_nonneg)).trans_lt (lt_top_iff_ne_top.mpr hμ))
  have hd : Disjoint (Ico (0:ℝ) (s:ℝ)) (Ico (s:ℝ) (t:ℝ)) := by
    refine disjoint_left.2 ?_
    exact fun x hx hy => (not_le_of_gt (show x < (s:ℝ) from hx.2)) hy.1
  have hu : Ico (0:ℝ) (s:ℝ) ∪ Ico (s:ℝ) (t:ℝ) = Ico (0:ℝ) (t:ℝ) := by
    exact Ico_union_Ico_eq_Ico s.coe_nonneg (by exact_mod_cast hst)
  have he := measure_union (μ := μ) hd measurableSet_Ico
  rw [hu,H _,H _] at he
  have H' := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hμ',
    ENNReal.toReal_ofReal (hm s),ENNReal.toReal_ofReal (hm t)] at H'
  change (μ (Ico (s:ℝ) (t:ℝ))).toReal = _
  linarith
