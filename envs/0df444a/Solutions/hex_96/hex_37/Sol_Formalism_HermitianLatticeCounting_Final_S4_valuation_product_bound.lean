-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.Final.S4.valuation_product_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T17:10:29.458006+00:00
-- url     : https://prove2.me/submissions/a3fa8e5c-846d-49c4-9193-b016a8f6920a

import Definitions.hex_7d.hex_29.Def_Formalism_FlagUnipotentLattices_PairingOrthogonalComplement
import Definitions.hex_5b.hex_95.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_SuperdiagonalAdditionInvariance
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Theorems.hex_3d.hex_c4.Thm_Formalism_HermitianLatticeCounting_P_S4aux_local_density_product
import Theorems.hex_68.hex_bb.Thm_Formalism_HermitianLatticeCounting_P_local_density_product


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
theorem _root_.solution : Formalism.HermitianLatticeCounting.S4.ValuationProductBound := Formalism.HermitianLatticeCounting.P.local_density_product
end Formalism.HermitianLatticeCounting.Final.S4
