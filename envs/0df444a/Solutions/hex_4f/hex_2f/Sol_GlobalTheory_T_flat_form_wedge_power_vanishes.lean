-- Prove2me | solution 1 for GlobalTheory.T.flat_form_wedge_power_vanishes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:15:13.43942+00:00
-- url     : https://prove2.me/submissions/e689b272-85cd-4586-95cc-ae61fe1516c6

import Mathlib
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormWedgePowerVanishes
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormWedgePowerVanishesStatement
import Theorems.hex_df.hex_63.Thm_GlobalTheory_FlatTopPower_flatForm_wedgePow_succ_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ P ∈ cov B g, ∀ v, wedgePow (om0 τ P) (g + 1) v = 0 := by
  first | exact @GlobalTheory.FlatTopPower.flatForm_wedgePow_succ_eq_zero | exact GlobalTheory.FlatTopPower.flatForm_wedgePow_succ_eq_zero | (intros; apply GlobalTheory.FlatTopPower.flatForm_wedgePow_succ_eq_zero <;> assumption)
end _root_.GlobalTheory.T
