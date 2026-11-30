-- Prove2me | solution 1 for GlobalTheory.T.eq_zero_of_nilpotent_commute_separable_minpoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:24:45.35547+00:00
-- url     : https://prove2.me/submissions/840638b8-6961-4b6c-9bc6-f42b45dff79a

import Mathlib
import Definitions.hex_ce.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfNilpotentCommuteSeparableMinpoly
import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsConjOfMinpolyEqOfSeparable
import Definitions.hex_d2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfNilpotentCommuteSeparableMinpolyStatement
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_LKCx_ClsReg_eq_zero_of_commute_of_pow_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (y₀ : G.C), (minpoly G.F y₀).Separable →
    (minpoly G.F y₀).natDegree = G.n → ∀ x : G.C, Commute x y₀ → ∀ k : ℕ, x ^ k = 0 → x = 0 := by
  first | (exact @GlobalTheory.LKCx.ClsReg.eq_zero_of_commute_of_pow_eq_zero) | (exact GlobalTheory.LKCx.ClsReg.eq_zero_of_commute_of_pow_eq_zero) | (intros; apply GlobalTheory.LKCx.ClsReg.eq_zero_of_commute_of_pow_eq_zero <;> assumption)
end _root_.GlobalTheory.T
