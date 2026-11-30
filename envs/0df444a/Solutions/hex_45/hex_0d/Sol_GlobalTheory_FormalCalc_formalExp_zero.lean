-- Prove2me | solution 1 for GlobalTheory.FormalCalc.formalExp_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T16:47:51.695608+00:00
-- url     : https://prove2.me/submissions/0c0159fb-70ff-4296-b9b2-9a18468951f4

import Mathlib
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Theorems.hex_1f.hex_59.Thm_GlobalTheory_FormalCalc_eq_formalExp_of_pderiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FormalCalc
open MvPowerSeries
variable {σ τ A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
namespace GlobalTheory.FormalCalc
theorem _root_.solution : formalExp (0 : MvPowerSeries σ A) = 1 :=
  (eq_formalExp_of_pderiv (by simp) (by simp) fun i => by simp).symm
end GlobalTheory.FormalCalc
