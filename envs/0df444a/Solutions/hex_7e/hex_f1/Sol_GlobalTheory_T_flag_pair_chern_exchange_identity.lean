-- Prove2me | solution 1 for GlobalTheory.T.flag_pair_chern_exchange_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:49:08.330732+00:00
-- url     : https://prove2.me/submissions/a55810bb-80de-4836-a423-eed3bac50814

import Mathlib
import Definitions.hex_16.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairChernExchangeIdentity
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_68.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BracketIndepOfCofactors
import Definitions.hex_15.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairChernExchangeIdentityStatement
import Theorems.hex_b1.hex_d6.Thm_GlobalTheory_FlagRankTwo_ck_eq_of_rank_two
import Theorems.hex_cb.hex_e4.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_ck


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.BasicNotions.DV
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Z : ITh) (P P' : FPair Z 2) (k : ℕ) (Q : Z.Ch), (∀ (E E' : Z.VDiv) (a : Z.Ch), Z.capDeg E (Z.cD E' * a) = Z.capDeg E' (Z.cD E * a)) → Z.c1 (P.x 0) + Z.c1 (P.x 1) = Z.c1 (P'.x 0) + Z.c1 (P'.x 1) → P.Dv 0 + P.Dv 1 = P'.Dv 0 + P'.Dv 1 → (∀ (D : Z.VDiv) (y : Z.Ch), Z.capDeg D ((Z.c1 (P'.x' 1) - Z.c1 (P.x' 0)) * (Z.c1 (P.x' 0) - Z.c1 (P'.x' 0)) * y) = 0) → (∀ y : Z.Ch, Z.capDeg (P.Dv 1 - P'.Dv 0) ((Z.c1 (P.x 0) - Z.c1 (P'.x 0)) * y) + Z.capDeg (P.Dv 0 - P'.Dv 0) ((Z.c1 (P'.x' 1) - Z.c1 (P.x' 0)) * y) = 0) → ck P k Q = ck P' k Q := by
  first | exact @GlobalTheory.FlagRankTwo.ck_eq_of_rank_two | exact GlobalTheory.FlagRankTwo.ck_eq_of_rank_two | (intros; apply GlobalTheory.FlagRankTwo.ck_eq_of_rank_two <;> assumption)
end _root_.GlobalTheory.T
