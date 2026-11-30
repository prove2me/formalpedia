-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bk_Arow_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:59:22.087172+00:00
-- url     : https://prove2.me/submissions/a0c7d63b-5b5a-460f-9cde-dbbb852b7293

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders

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
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF p n') O] {k r : ℕ}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (Fr : Frames n' r) (s : ℤ) (l : ℕ) : s - (r : ℤ) * n' ≤ Arow Fr s l := by
  have hn : (0 : ℤ) ≤ (r : ℤ) * n' := by positivity
  unfold Arow
  by_cases h : l < (evensBefore Fr s).length
  · rw [List.getD_eq_getElem _ _ h]
    have hm := List.getElem_mem h
    unfold evensBefore at hm
    rw [List.mem_reverse, Finset.mem_sort, Finset.mem_filter, Finset.mem_Ico] at hm
    exact hm.1.1
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]
    omega
end Formalism.MainNotions.G.WittFrameLocaliserOrders
