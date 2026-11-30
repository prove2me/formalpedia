-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.restRankL_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:51:12.491156+00:00
-- url     : https://prove2.me/submissions/018fe2af-ce56-4df1-9cc7-de9c102ea363

import Definitions.hex_f2.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestPlusOf
import Definitions.hex_a1.hex_79.Def_Formalism_PolynomialDimension_MultinomialDepth_PartnerM
import Definitions.hex_80.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestRankLProved
import Theorems.hex_37.hex_8a.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_finrank_Ljj_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst) : RestRankL C0 CE1 CE2 X := by
  intro dl _ aTop _ x _
  exact finrank_Ljj_le X.p (gB C0 CE1 CE2 X aTop 0 x.1) x.2.1 x.2.2
end Formalism.MainNotions.G.SymmetricFormBlocks
