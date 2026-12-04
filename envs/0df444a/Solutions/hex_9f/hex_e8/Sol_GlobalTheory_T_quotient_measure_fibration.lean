-- Prove2me | solution 1 for GlobalTheory.T.quotient_measure_fibration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:22:07.516151+00:00
-- url     : https://prove2.me/submissions/830d4a89-dffb-4e70-b582-5e6c4f97208f

import Mathlib
import Definitions.hex_50.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientMeasureFibration
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Definitions.hex_3c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientMeasureFibrationStatement
import Theorems.hex_84.hex_2d.Thm_GlobalTheory_Orb_FubiniQuot_quotInt_eq_zero_of_fiber


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [SecondCountableTopology A] [LocallyCompactSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A] (B : Type) [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [SecondCountableTopology B] [LocallyCompactSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H] (e : A × B ≃ₜ* H) (TA : Subgroup A) (TB : Subgroup B) (T : Subgroup H), (∀ a b, e (a, b) ∈ T ↔ a ∈ TA ∧ b ∈ TB) → IsClosed (T : Set H) → IsMulCommutative T → ∀ (dh : Measure H) [dh.IsHaarMeasure] (dt : Measure T) [dt.IsHaarMeasure] (da : Measure A) [da.IsHaarMeasure] (ds : Measure TA) [ds.IsHaarMeasure] (φ : H → ℂ), LeftInv T φ → Integrable (descend T φ) (quotMeas T dt dh) → (∀ b, quotInt TA ds da (fun a => φ (e (a, b))) = 0) → quotInt T dt dh φ = 0 := by
  first | exact @GlobalTheory.Orb.FubiniQuot.quotInt_eq_zero_of_fiber | exact GlobalTheory.Orb.FubiniQuot.quotInt_eq_zero_of_fiber | (intros; apply GlobalTheory.Orb.FubiniQuot.quotInt_eq_zero_of_fiber <;> assumption)
end _root_.GlobalTheory.T
