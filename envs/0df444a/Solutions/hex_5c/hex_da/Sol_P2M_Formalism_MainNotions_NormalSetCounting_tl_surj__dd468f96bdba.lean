-- Prove2me | solution 1 for P2M_Formalism_MainNotions_NormalSetCounting_tl_surj__dd468f96bdba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:57:55.774312+00:00
-- url     : https://prove2.me/submissions/fc7179a8-80eb-4136-9761-8c52cc97620c

import Definitions.hex_6b.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_TlNonempty
import Definitions.hex_35.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PreChainLe
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Definitions.hex_55.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_LowestWeightNonposOffSet
import Theorems.hex_5c.hex_3d.Thm_Formalism_MainNotions_NormalSetCounting_tl_surj
import Theorems.hex_d7.hex_cc.Thm_Formalism_MainNotions_NormalSetCounting_segZ_natCast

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
variable {n' r : ℕ} [NeZero n'] [NeZero r] {Fr : Frames n' r} {L₁ N₁ : ℕ} {J : ℕ} [NeZero J] {nL : ZMod J → ℕ}
namespace Formalism.MainNotions.NormalSetCounting
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (hJ : J = Fr.J) (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card) (i : ℕ)
    (hi : i < Fr.J) (x : ℤ) (hx : x ∈ Fr.letters i) (hW : ¬ Fr.IsW i x) :
    ∃ t : TL J nL r, segZ t.1 = (i : ℤ) ∧ posTL Fr t = x := by
  have hiJ : i < J := by rw [hJ]; exact hi
  have hs := segZ_natCast (J := J) i hiJ
  have hx' : x ∈ Fr.letters (segZ ((i : ℕ) : ZMod J)) := by rw [hs]; exact hx
  have hW' : ¬ Fr.IsW (segZ ((i : ℕ) : ZMod J)) x := by rw [hs]; exact hW
  obtain ⟨s, hs2⟩ := tl_surj hV hnL ((i : ℕ) : ZMod J) x hx' hW'
  exact ⟨⟨(i : ZMod J), s⟩, hs, hs2⟩
end Formalism.MainNotions.NormalSetCounting
