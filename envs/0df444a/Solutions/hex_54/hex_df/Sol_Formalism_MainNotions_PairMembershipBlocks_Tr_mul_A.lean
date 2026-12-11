-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.mul_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T20:59:32.185559+00:00
-- url     : https://prove2.me/submissions/d4103cfc-c493-4952-8107-7631bde81655

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
import Theorems.hex_39.hex_46.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_X_mul_mon
import Theorems.hex_82.hex_71.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_lev_A
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.Tr
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) {O : Type} [CommRing O] [IsDomain O]
  (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ)
  {x0 : TL J nL r} (hx0 : ∀ x', posOf n' (posTL Fr x') = posOf n' (posTL Fr x0) → x' = x0)
include hx0
namespace Formalism.MainNotions.PairMembershipBlocks.Tr
theorem _root_.solution (c0 : Fin (r + K)) (rho : TL J nL r × Fin (r + K) → ℕ) (dPl dNo : TL J nL r → ℕ)
    (h : rho (x0, c0) + 1 < lowP Fr p x0) (F : MvPolynomial (TV n' (m + 1)) (KK O)) :
    levImg Fr p hk nL (Function.update rho (x0, c0) (rho (x0, c0) + 1)) dPl dNo (X (aVar Fr hk nL x0 c0) * F) =
      levImg Fr p hk nL rho dPl dNo F := by
  induction F using MvPolynomial.induction_on' with
  | monomial mo c => rw [X_mul_mon, lev_A Fr p hk nL hx0 c0 rho dPl dNo h]
  | add F G hF hG => rw [mul_add, levImg_add, levImg_add, hF, hG]
end Formalism.MainNotions.PairMembershipBlocks.Tr
