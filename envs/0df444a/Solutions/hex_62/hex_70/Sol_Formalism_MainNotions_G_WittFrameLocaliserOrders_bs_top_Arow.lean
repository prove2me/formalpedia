-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bs_top_Arow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:51:39.241416+00:00
-- url     : https://prove2.me/submissions/d0c5e709-8a4e-4760-89f1-909e93981ace

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_26.hex_5d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bs_posOf_self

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O] {k : ℕ}
variable {r : ℕ} (Fr : Frames n' r)
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (s : Fin n') (hs : s ∈ Fr.TT) (l : ℕ) : posOf n' (Arow Fr (s.val : ℤ) l) ∈ Fr.TT := by
  unfold Arow
  by_cases h : l < (evensBefore Fr (s.val : ℤ)).length
  · rw [List.getD_eq_getElem _ _ h]
    have hm := List.getElem_mem h
    unfold evensBefore at hm
    rw [List.mem_reverse, Finset.mem_sort, Finset.mem_filter] at hm
    exact hm.2.1
  · rw [List.getD_eq_default _ _ (not_lt.1 h), bs_posOf_self]
    exact hs
end Formalism.MainNotions.G.WittFrameLocaliserOrders
