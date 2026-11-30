-- Prove2me | solution 1 for P2M_GlobalTheory_HalfPeriodChar_per_add__eacc500a274a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:14:36.309056+00:00
-- url     : https://prove2.me/submissions/e0b61f21-8e38-4568-a8d5-8ef8b656cf03

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_8e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivePeriodExponentLinear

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
noncomputable section
open GlobalTheory GlobalTheory.HalfPeriodChar
namespace GlobalTheory.HalfPeriodChar
theorem _root_.solution {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (x y : Fl g) :
    per τ (x + y) = per τ x + per τ y := by
  ext i
  simp only [per, Pi.add_apply, vecMul, dotProduct, Complex.ofReal_add, add_mul,
    Finset.sum_add_distrib]
  ring
end GlobalTheory.HalfPeriodChar
