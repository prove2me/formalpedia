-- Prove2me | solution 1 for Formalism.MainNotions.NormalSetCounting.ll_between
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T05:04:01.827686+00:00
-- url     : https://prove2.me/submissions/2ae8fff6-9053-46cb-981f-3e512435b078

import Definitions.hex_ac.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_RestSpec
import Definitions.hex_55.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_LowestWeightNonposOffSet
import Definitions.hex_47.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_FrRevInj
import Theorems.hex_b3.hex_7e.Thm_Formalism_MainNotions_Proposition5Numerics_dg_llPos_mem
import Theorems.hex_f9.hex_81.Thm_Formalism_MainNotions_Proposition5Numerics_dg_mem_LL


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
open Formalism Formalism.MainNotions Formalism.MainNotions.NormalSetCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.TraceSpectra
variable {n' r : ℕ} [NeZero n'] [NeZero r] {Fr : Frames n' r} {L₁ N₁ : ℕ} {J : ℕ} [NeZero J] {nL : ZMod J → ℕ}
namespace Formalism.MainNotions.NormalSetCounting
theorem _root_.solution (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card) (j : ZMod J) (l : Fin (nL j)) :
    Fr.fr (segZ j - 1) (r - 1) < llPos Fr (segZ j) l.val ∧ llPos Fr (segZ j) l.val < Fr.fr (segZ j) 0 :=
  (dg_mem_LL.1 (dg_llPos_mem (Fr := Fr) (segZ j) l.val (by rw [← hnL j]; exact l.isLt))).1
end Formalism.MainNotions.NormalSetCounting
