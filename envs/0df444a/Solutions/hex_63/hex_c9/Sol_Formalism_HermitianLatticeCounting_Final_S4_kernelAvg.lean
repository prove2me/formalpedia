-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.Final.S4.kernelAvg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T17:04:23.440253+00:00
-- url     : https://prove2.me/submissions/b4267c40-f884-453f-82ff-d81ba10d6724

import Definitions.hex_7d.hex_29.Def_Formalism_FlagUnipotentLattices_PairingOrthogonalComplement
import Definitions.hex_5b.hex_95.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_SuperdiagonalAdditionInvariance
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Theorems.hex_fd.hex_9a.Thm_Formalism_HermitianLatticeCounting_P_S4aux_kernel_average
import Theorems.hex_d5.hex_60.Thm_Formalism_HermitianLatticeCounting_P_kernel_average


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
theorem _root_.solution : Formalism.HermitianLatticeCounting.S4.KernelAvg := Formalism.HermitianLatticeCounting.P.kernel_average
end Formalism.HermitianLatticeCounting.Final.S4
