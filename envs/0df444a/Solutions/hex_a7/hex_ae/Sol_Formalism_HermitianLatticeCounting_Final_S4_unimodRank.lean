-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.Final.S4.unimodRank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T17:09:22.107632+00:00
-- url     : https://prove2.me/submissions/73585756-4ec3-4431-b8c9-266375fecdcd

import Definitions.hex_7d.hex_29.Def_Formalism_FlagUnipotentLattices_PairingOrthogonalComplement
import Definitions.hex_5b.hex_95.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_SuperdiagonalAdditionInvariance
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Theorems.hex_77.hex_2c.Thm_Formalism_HermitianLatticeCounting_P_S4aux_unimodular_rank
import Theorems.hex_85.hex_89.Thm_Formalism_HermitianLatticeCounting_P_unimodular_rank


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
theorem _root_.solution : Formalism.HermitianLatticeCounting.S4.UnimodRank := Formalism.HermitianLatticeCounting.P.unimodular_rank
end Formalism.HermitianLatticeCounting.Final.S4
