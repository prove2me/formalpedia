-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.kept_chain_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:54:37.069136+00:00
-- url     : https://prove2.me/submissions/6db9b6e8-70d1-435b-b96f-18b7985f2101

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
import Theorems.hex_4c.hex_3c.Thm_Formalism_MainNotions_ColumnSystems_Pf_kept_chain_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution : KeptChainsBeyond := fun Cc _ => ⟨1, one_pos, fun C0 _ => ⟨1, one_pos, fun CE1 CE2 _ _ _ _ =>
  ⟨1, one_pos, fun CYb Cde Ck CD Cb _ _ _ _ _ => kept_chain_at C0 CYb Cde Ck CD Cb CE1 CE2 Cc⟩⟩⟩
end Formalism.MainNotions.ColumnSystems.Pf
