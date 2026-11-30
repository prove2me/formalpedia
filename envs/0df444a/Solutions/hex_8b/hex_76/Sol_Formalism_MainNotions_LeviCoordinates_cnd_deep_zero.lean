-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cnd_deep_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:15:30.435077+00:00
-- url     : https://prove2.me/submissions/7ceaeaa5-ccaf-49ea-b5b1-0339acb3ee6a

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
import Definitions.hex_4f.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndTauSLeHalf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) {A₁ : ℝ} (hA₁ : 0 ≤ A₁) : X.DeepInt A₁ Set.univ := by
  unfold CData.DeepInt
  rw [Set.compl_univ, Measure.restrict_empty, integral_zero_measure, abs_zero]
  have hD : 0 ≤ X.Dc := Nat.cast_nonneg _
  have := Real.exp_pos (-((X.I.n : ℝ) ^ 2 * (X.I.f : ℝ)))
  positivity
end Formalism.MainNotions.LeviCoordinates
