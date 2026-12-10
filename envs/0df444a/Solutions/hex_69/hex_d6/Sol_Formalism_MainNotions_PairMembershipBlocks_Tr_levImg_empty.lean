-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.levImg_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:12:52.541101+00:00
-- url     : https://prove2.me/submissions/1a68fdcc-c3df-4b02-a9ea-f6365a40b0fe

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
import Theorems.hex_91.hex_7b.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_inLow_iff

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
namespace Formalism.MainNotions.PairMembershipBlocks.Tr
theorem _root_.solution (hp : 0 < p) (rho : TL J nL r × Fin (r + K) → ℕ) (dPl dNo : TL J nL r → ℕ) (x0 : TL J nL r)
    (c0 : Fin (r + K)) (h : lowP Fr p x0 ≤ rho (x0, c0)) (F : MvPolynomial (TV n' (m + 1)) (KK O)) :
    levImg Fr p hk nL rho dPl dNo F = 0 := by
  unfold levImg
  apply Finset.sum_eq_zero
  intro mo hmo
  exfalso
  have h1 := (inLow_iff Fr p hk nL rho mo).1 (Finset.mem_filter.1 hmo).2.1 x0 c0
  have h2 := Nat.mod_lt (mo (aVar Fr hk nL x0 c0)) (pow_pos hp (Fr.dist (segZ x0.1) (posTL Fr x0)))
  unfold lowP at h h1
  omega
end Formalism.MainNotions.PairMembershipBlocks.Tr
