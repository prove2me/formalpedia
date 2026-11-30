-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.good_orbits_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:07:17.507473+00:00
-- url     : https://prove2.me/submissions/d9a7e7f8-872c-4bfd-9827-c53df2f63547

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_54.hex_6e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_goodU_pos
import Theorems.hex_3f.hex_6f.Thm_P2M_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_U_le_G__14b52c4fbb57
import Theorems.hex_c3.hex_00.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_orbit_interval
import Theorems.hex_91.hex_3b.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_orbit_next
import Theorems.hex_ad.hex_69.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_Ce_pos
import Theorems.hex_35.hex_61.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_orbit_count
import Theorems.hex_3e.hex_e8.Thm_Formalism_G0_Top_markedRun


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
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hR : bd_RestOrbit D) : GoodOrbitPositions D := by
  intro r h hr hh
  refine ⟨bd_Ce r h, bd_Ce_pos r h hh, ?_⟩
  intro n' _ TT L₁ L₂ de x hn hL1 hL12 hde hde1 hx hLu h3 hg
  have hL2n : L₂ ≤ n' := by have := bd_U_le_G' r de h x; omega
  have hcnt := bd_orbit_count TT L₂ (r - 1) r de h x hr hh hde hde1 hx h3 hg
  intro u G' N₁ T ell
  exact ⟨fun s _ hm => Formalism.G0.Top.markedRun _ r _ s (bd_goodU_pos hde) hm,
    hR r h hr hh n' TT L₁ L₂ de x hn hL1 hL12 hde hde1 hx hLu h3 hg,
    fun y z hyz a b c d e => bd_orbit_next TT L₂ (r - 1) r de h x hn (by omega) hde h3 hg y z hyz a b c d e,
    hcnt.1, hcnt.2, fun y => bd_orbit_interval TT L₂ (r - 1) r de h x hL2n hg y⟩
end Formalism.MainNotions.G.WittFrameLocaliserOrders
