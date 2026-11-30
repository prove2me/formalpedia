-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.Final.S4.moveInvol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T16:56:21.07407+00:00
-- url     : https://prove2.me/submissions/6e1a2e31-5d09-4b9b-b2d6-cb12750eefa2

import Definitions.hex_7d.hex_29.Def_Formalism_FlagUnipotentLattices_PairingOrthogonalComplement
import Definitions.hex_5b.hex_95.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_SuperdiagonalAdditionInvariance
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Theorems.hex_83.hex_6a.Thm_Formalism_HermitianLatticeCounting_P_S4aux_move_involutive
import Theorems.hex_5f.hex_c3.Thm_Formalism_HermitianLatticeCounting_P_move_involutive


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.Final Formalism.HermitianLatticeCounting.Final.S4
namespace Formalism.HermitianLatticeCounting.Final.S4
theorem _root_.solution : Formalism.HermitianLatticeCounting.S4.MoveInvol := Formalism.HermitianLatticeCounting.P.move_involutive
end Formalism.HermitianLatticeCounting.Final.S4
