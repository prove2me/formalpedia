-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_restOrbit_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:18:16.650164+00:00
-- url     : https://prove2.me/submissions/dc3d2d98-600a-4124-ac0f-503337a625c8

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_3f.hex_6f.Thm_P2M_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_U_le_G__14b52c4fbb57
import Theorems.hex_c3.hex_00.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_orbit_interval
import Theorems.hex_f6.hex_d9.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_letters_card
import Theorems.hex_f2.hex_b1.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_oldest_far
import Theorems.hex_ec.hex_4b.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_vectors_before
import Theorems.hex_1b.hex_54.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_gap_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_fe.hex_c7.Thm_Formalism_TwoAdicCyclotomicDecomposition_v4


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hR : bd_RestFrames D) : bd_RestOrbit D := by
  intro r h hr hh n' _ TT L₁ L₂ de x hn hL1 hL12 hde hde1 hx hLu h3 hg u G' N₁ T ell
  obtain ⟨F, hTT, v1, v2, v3, v4, v5, v6, v7, c1, c2, c3, c4, c5⟩ :=
    hR r h hr hh n' TT L₁ L₂ de x hn hL1 hL12 hde hde1 hx hLu h3 hg
  subst hTT
  have hL2n : L₂ ≤ n' := by have := bd_U_le_G' r de h x; omega
  have hI := fun y => bd_orbit_interval F.TT L₂ (r - 1) r de h x hL2n hg y
  have hcardL := fun j => bd_letters_card F L₂ (r - 1) r de h x (by omega) hg j (c3 j)
  have hLL : L₁ ≤ L₂ := by omega
  exact ⟨F, rfl, ⟨v1, v2, v3, v4, v5, v6,
      fun j => ⟨(v7 j).1, fun x hx hc => ⟨(v7 j).2 x hx hc, bd_gap_mono F hLL (c4 j x hx hc)⟩,
        bd_gap_mono F hLL (c5 j)⟩,
      hcardL,
      fun j x _ hw => bd_oldest_far F L₁ L₂ (by omega) (by omega) hI j x
        (bd_vectors_before F (by omega) v3 v4 v5 j x hw)⟩,
    c1, c2, fun j => ⟨(c3 j).le, hcardL j⟩, c4, c5⟩
end Formalism.MainNotions.G.WittFrameLocaliserOrders
