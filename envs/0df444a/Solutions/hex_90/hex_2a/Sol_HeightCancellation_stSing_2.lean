-- Prove2me | solution 2 for HeightCancellation.stSing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:42:10.858301+00:00
-- url     : https://prove2.me/submissions/e53e2c45-7f8b-47e0-87ab-ebbd548d0d0d

import Definitions.hex_15.hex_38.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_DetInvNe
import Definitions.hex_fb.hex_9c.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_JacobiBlocks
import Definitions.hex_df.hex_1f.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_ValDetFac
import Definitions.hex_37.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_IsValueAtValAtOfRegAt
import Definitions.hex_a0.hex_64.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_BlockDiagMinorNeZero
import Definitions.hex_53.hex_8c.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SameOrbitTrans
import Definitions.hex_a7.hex_9e.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_StSing
import Theorems.hex_fc.hex_97.Thm_HeightCancellation_G_c1
import Theorems.hex_c0.hex_53.Thm_HeightCancellation_G_c3o
import Theorems.hex_38.hex_7f.Thm_HeightCancellation_G_c3w
import Theorems.hex_43.hex_1c.Thm_HeightCancellation_c2
import Theorems.hex_ab.hex_80.Thm_HeightCancellation_c4
import Theorems.hex_b8.hex_8a.Thm_SquareStatements_Sing_c0
import Theorems.hex_ed.hex_8d.Thm_SquareStatements_Sing_c5
import Theorems.hex_b5.hex_b7.Thm_SquareStatements_Sing_stSing_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace HeightCancellation
theorem _root_.solution : SquareStatements.StSing :=
  SquareStatements.Sing.stSing_of SquareStatements.Sing.c0 HeightCancellation.G.c1 HeightCancellation.c2 SquareStatements.Sing.c5 HeightCancellation.G.c3w HeightCancellation.G.c3o HeightCancellation.c4
end HeightCancellation
