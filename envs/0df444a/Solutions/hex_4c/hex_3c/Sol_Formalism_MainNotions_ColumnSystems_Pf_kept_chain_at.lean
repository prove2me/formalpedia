-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.kept_chain_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:42:31.425049+00:00
-- url     : https://prove2.me/submissions/8488715d-ea98-4039-a3a1-4116600a0569

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
import Theorems.hex_52.hex_d9.Thm_Formalism_MainNotions_ColumnSystems_Pf_pair_chain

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
theorem _root_.solution (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) : KeptChainAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by
  intro X _ _ _ _ j m _ _ rz ry _ t ht
  exact pair_chain X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) m rz ry _ t.1 t.2.1 t.2.2 ht.1.1
end Formalism.MainNotions.ColumnSystems.Pf
