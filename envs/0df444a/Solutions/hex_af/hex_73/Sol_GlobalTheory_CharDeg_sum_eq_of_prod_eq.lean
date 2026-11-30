-- Prove2me | solution 1 for GlobalTheory.CharDeg.sum_eq_of_prod_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:51:31.228197+00:00
-- url     : https://prove2.me/submissions/c6537fcc-b30e-4ff3-a312-e626871f13ea

import Mathlib
import Definitions.hex_da.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardFiberEqOfSumEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CharDeg
namespace GlobalTheory.CharDeg
theorem _root_.solution {n : ℕ} (a b : Fin n → ℂ)
    (h : ∏ j, (X - C (a j)) = ∏ j, (X - C (b j))) : ∑ j, a j = ∑ j, b j := by
  have := congrArg Polynomial.nextCoeff h
  rw [Polynomial.prod_X_sub_C_nextCoeff, Polynomial.prod_X_sub_C_nextCoeff] at this
  exact neg_inj.mp this
end GlobalTheory.CharDeg
