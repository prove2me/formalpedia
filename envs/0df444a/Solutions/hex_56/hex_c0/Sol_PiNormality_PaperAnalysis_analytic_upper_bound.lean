-- Prove2me | solution 1 for PiNormality.PaperAnalysis.analytic_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:36:14.954854+00:00
-- url     : https://prove2.me/submissions/2011e0a4-b134-40a7-a1a2-99b6550ffa38

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_ba.hex_0c.Def_PiBaseB_ResearchPaperAnalysis
import Theorems.hex_27.hex_a2.Thm_PiNormality_PaperAnalysis_actual_minor_analytic_bound
import Theorems.hex_0e.hex_11.Thm_PiNormality_PaperAnalysis_tendsto_analyticRemainder
/-!
# Interpolation, simplex estimates, analytic estimate and parameters in the paper

The analytic proof adapts `OAI.PiExponent.LiteralAnalytic` from the openai/math
repository at commit 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache 2.0).
It applies to each finite tuple of approximations before any geometric or
arithmetic parameter selection.
-/

open scoped BigOperators Topology
open Filter OAI OAI.PiExponent
open PiNormality.RestrictedComparison (collisionConstant)

namespace PiNormality.PaperAnalysis

namespace AnalyticData

variable {nu : ℝ} (d : AnalyticData nu)

end AnalyticData

/-- Proposition 2.3. The same remainder works for every choice of columns.
All scale and cutoff parameters may be chosen before imposing any
interpolation, collision margin or arithmetic parameter conditions. -/
theorem _root_.PiBaseBProof.PiNormality_PaperAnalysis_analytic_upper_bound {nu : ℝ} (d : AnalyticData nu) (hnu : 0≤nu) :
    ∃ remainder : ℝ → ℝ, Tendsto remainder atTop (𝓝 0) ∧
      ∀ H : ℝ, 0<H → ∀ selection : Row d H → Column d H,
      (actualMinor d H selection).det ≠ 0 →
      Real.log ‖(actualMinor d H selection).det‖ / ((actualRowCount d H:ℝ)*H) ≤
        (nu/d.F0 + 2*Real.log 2/d.v0 + 100*(d.K:ℝ)/d.w0 +
          (Real.log 4 + Real.log (2*(d.K:ℝ)) + nu + Real.log (200*(d.K:ℝ)))/d.wstar) +
        remainder H + max (-(Real.log 2/4*d.eta^2*(actualRowCount d H:ℝ)/
          (H*(lowIndexCount d H:ℝ)))) (-nu*(d.A*(1-d.eta)-actualMean d H)) := by
  refine ⟨analyticRemainder d, tendsto_analyticRemainder d, ?_⟩
  intro H hH sel hdet
  have h := actual_minor_analytic_bound d hnu hH sel hdet
  convert h using 1
  unfold AnalyticData.analyticError AnalyticData.translationError AnalyticData.holomorphicError
    collisionRate collisionConstant
  ring

end PiNormality.PaperAnalysis

theorem solution : type_of% @PiBaseBProof.PiNormality_PaperAnalysis_analytic_upper_bound := @PiBaseBProof.PiNormality_PaperAnalysis_analytic_upper_bound
