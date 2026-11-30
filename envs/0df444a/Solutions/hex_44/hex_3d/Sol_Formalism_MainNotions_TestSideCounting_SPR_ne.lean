-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.SPR_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:09:54.074733+00:00
-- url     : https://prove2.me/submissions/f4dca1df-9c84-4913-a830-d25b2a54bc85

import Definitions.hex_0e.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstDtop
import Definitions.hex_0f.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstSPtrue
import Theorems.hex_95.hex_9f.Thm_Formalism_MainNotions_TestSideCounting_fr_pos_inj
import Theorems.hex_5e.hex_22.Thm_Formalism_MainNotions_TestSideCounting_arow_pos_inj
import Theorems.hex_5d.hex_c5.Thm_Formalism_MainNotions_TestSideCounting_pmat_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders MvPolynomial
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R] (p : ℕ) (hp : p ≠ 0) {n' r k : ℕ} [NeZero n']
    {TT : Finset (Fin n')} {L₁ L₂ N₁ G' : ℕ} {F : Frames n' r} (hF : FramesOK TT L₁ L₂ N₁ G' F)
    (hn : Even n') (hG : G' ≤ n') (hrk : r ≤ k) (c' Q : ℕ) : SPR R p F hrk c' Q ≠ 0 := by
  unfold SPR
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) ?_) ?_
  · exact Finset.prod_ne_zero_iff.2 fun j _ =>
      pow_ne_zero _ (pmat_ne R hrk _ _ (fr_pos_inj hF hG _) fun l => pow_ne_zero _ hp)
  · exact Finset.prod_ne_zero_iff.2 fun j _ =>
      pow_ne_zero _ (pmat_ne R hrk _ _ (fr_pos_inj hF hG _) fun l => pow_ne_zero _ hp)
  · exact Finset.prod_ne_zero_iff.2 fun s _ =>
      pow_ne_zero _ (pmat_ne R hrk _ _ (arow_pos_inj hF hn hG _) fun l => pow_ne_zero _ hp)
end Formalism.MainNotions.TestSideCounting
