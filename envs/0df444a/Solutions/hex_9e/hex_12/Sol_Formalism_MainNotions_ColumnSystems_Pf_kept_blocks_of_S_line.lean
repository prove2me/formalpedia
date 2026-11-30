-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.kept_blocks_of_S_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:27:20.636128+00:00
-- url     : https://prove2.me/submissions/55ae0eff-09c4-4802-90a2-4f2830e40f46

import Definitions.hex_c6.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptBlocksOfUSLines
import Definitions.hex_f1.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptBlocksOfSLine
import Theorems.hex_67.hex_ed.Thm_Formalism_MainNotions_ColumnSystems_Pf_restPairU
import Theorems.hex_19.hex_d1.Thm_Formalism_MainNotions_ColumnSystems_Pf_kept_blocks_of_three_lines
import Theorems.hex_28.hex_3e.Thm_Formalism_MainNotions_ColumnSystems_Pf_restPairX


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
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hS : RestPairS) : KeptBlocksBeyondThreshold := kept_blocks_of_three_lines restPairU hS restPairX
end Formalism.MainNotions.ColumnSystems.Pf
