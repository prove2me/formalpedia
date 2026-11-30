-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.Final.S4.isoComplement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T17:04:18.222316+00:00
-- url     : https://prove2.me/submissions/9ad56743-0024-4c7a-b9c3-09c3809854cb

import Definitions.hex_7d.hex_29.Def_Formalism_FlagUnipotentLattices_PairingOrthogonalComplement
import Definitions.hex_5b.hex_95.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_SuperdiagonalAdditionInvariance
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Theorems.hex_bc.hex_2d.Thm_Formalism_HermitianLatticeCounting_P_S4aux_isotropic_complement
import Theorems.hex_ab.hex_97.Thm_Formalism_HermitianLatticeCounting_P_isotropic_complement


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
theorem _root_.solution : Formalism.HermitianLatticeCounting.S4.IsoComplement := Formalism.HermitianLatticeCounting.P.isotropic_complement
end Formalism.HermitianLatticeCounting.Final.S4
