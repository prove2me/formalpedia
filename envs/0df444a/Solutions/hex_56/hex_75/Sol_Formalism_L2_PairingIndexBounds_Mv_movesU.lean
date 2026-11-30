-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Mv.movesU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:23:05.615771+00:00
-- url     : https://prove2.me/submissions/bb0bc613-2570-4611-8e7f-f30036b7f007

import Definitions.hex_6a.hex_f6.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_FourierTransformIdentityHolds
import Definitions.hex_6e.hex_5d.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_GenModelXiOf
import Definitions.hex_6b.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_LinearExtensionHolds
import Definitions.hex_e1.hex_8c.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_RelIndexLeOfPairing
import Definitions.hex_8e.hex_9a.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_MovesComposeU
import Theorems.hex_87.hex_cd.Thm_Formalism_L2_PairingIndexBounds_Mv_moves
import Theorems.hex_b4.hex_b1.Thm_Formalism_L2_PairingIndexBounds_Mv_indexDual
import Theorems.hex_83.hex_0f.Thm_Formalism_L2_PairingIndexBounds_Mv_MovesU_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Mv
namespace Formalism.L2.PairingIndexBounds.Mv
theorem _root_.solution : MovesU := MovesU_of moves indexDual
end Formalism.L2.PairingIndexBounds.Mv
