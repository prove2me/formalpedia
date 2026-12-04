-- Prove2me | solution 1 for PiNormality.RestrictedComparison.pi_power_denominator_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T12:03:36.970486+00:00
-- url     : https://prove2.me/submissions/e8cd6595-7a94-47a1-8ba0-5f7eba195356

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_2a.hex_93.Def_PiBaseB_ResearchRestrictedAnalysis
import Definitions.hex_f3.hex_fc.Def_PiBaseB_ResearchRestrictedComparison
import Definitions.hex_88.hex_3f.Def_PiBaseB_ResearchRestrictedParameters
import Theorems.hex_ff.hex_47.Thm_OAI_PiExponent_AdmissibleMatrixInterpolation_General_globalInterpolation
import Theorems.hex_27.hex_a2.Thm_PiNormality_PaperAnalysis_actual_minor_analytic_bound
import Theorems.hex_0e.hex_11.Thm_PiNormality_PaperAnalysis_tendsto_analyticRemainder
import Theorems.hex_4f.hex_6d.Thm_PiNormality_RestrictedComparison_arithmeticAggregate
import Theorems.hex_5b.hex_50.Thm_PiNormality_RestrictedComparison_powerDenominatorLowerBound_of_aggregates
/-! The finite analytic estimate applied to the parameter record used in
the proof of the power-denominator theorem. -/

open scoped BigOperators Topology
open Filter OAI OAI.PiExponent
open PiNormality.RestrictedParameters PiNormality.RestrictedComparison

namespace PiNormality.RestrictedAnalysis

variable {b : ℕ}

theorem actual_minor_analytic_bound {nu : ℝ} (d : FixedData b nu) (hnu : 0 ≤ nu)
    {H : ℝ} (hH : 0 < H) (selection : Row d H → Column d H)
    (hne : (actualMinor d H selection).det ≠ 0) :
    Real.log ‖(actualMinor d H selection).det‖ / ((actualRowCount d H : ℝ) * H) ≤
      d.analyticError + analyticRemainder d H +
        max (-collisionRate d H)
          (-nu * ((d.base.A : ℝ) * (1 - d.base.eta) - actualMean d H)) :=
  PiNormality.PaperAnalysis.actual_minor_analytic_bound (asAnalyticData d) hnu hH selection hne

theorem tendsto_analyticRemainder {nu : ℝ} (d : FixedData b nu) :
    Tendsto (analyticRemainder d) atTop (𝓝 0) :=
  PiNormality.PaperAnalysis.tendsto_analyticRemainder (asAnalyticData d)

theorem analyticAggregate (b : ℕ) : AnalyticAggregateStatement b := by
  intro nu hnu d
  refine ⟨analyticRemainder d, tendsto_analyticRemainder d, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
  intro selection hne
  exact actual_minor_analytic_bound d (by linarith) hH selection hne

end PiNormality.RestrictedAnalysis


open Filter

namespace PiNormality.RestrictedComparison

/-- For a fixed integer base, all approximations to π with exponent above one
fail at sufficiently late powers of that base. -/
theorem _root_.PiBaseBProof.PiNormality_RestrictedComparison_pi_power_denominator_lower_bound (b : ℕ) (hb : 2 ≤ b) :
    PowerDenominatorLowerBound b :=
  powerDenominatorLowerBound_of_aggregates hb
    _root_.OAI.PiExponent.AdmissibleMatrixInterpolation.General.globalInterpolation
    (PiNormality.RestrictedAnalysis.analyticAggregate b) (arithmeticAggregate hb)

end PiNormality.RestrictedComparison

theorem solution : type_of% @PiBaseBProof.PiNormality_RestrictedComparison_pi_power_denominator_lower_bound := @PiBaseBProof.PiNormality_RestrictedComparison_pi_power_denominator_lower_bound
