-- Prove2me | solution 1 for GlobalTheory.RegToResolution.padZero_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:28:02.775691+00:00
-- url     : https://prove2.me/submissions/476013bc-c4da-45c7-b1fa-8518c0592641

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RegToResolution
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.TruncCoord
open scoped ENNReal
noncomputable section
namespace GlobalTheory.RegToResolution
theorem _root_.solution (n d : ℕ) : ContDiff ℝ ⊤ (padZero n d) := by
  refine contDiff_pi.2 fun k => ?_
  by_cases h : (k : ℕ) < n
  · have : (fun z : Fin n → ℂ => padZero n d z k) = fun z => z ⟨k, h⟩ := by
      funext z; simp [padZero, h]
    rw [this]; exact contDiff_apply ℝ ℂ _
  · have : (fun z : Fin n → ℂ => padZero n d z k) = fun _ => 0 := by
      funext z; simp [padZero, h]
    rw [this]; exact contDiff_const
end GlobalTheory.RegToResolution
