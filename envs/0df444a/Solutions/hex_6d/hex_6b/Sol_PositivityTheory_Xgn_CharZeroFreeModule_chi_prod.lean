-- Prove2me | solution 1 for PositivityTheory.Xgn.CharZeroFreeModule.chi_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:25:00.332037+00:00
-- url     : https://prove2.me/submissions/5381ac53-1242-4d94-99df-44d23ecc648a

import Mathlib
import Definitions.hex_30.hex_34.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharZeroFreeModule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.CharZeroFreeModule
open Polynomial
variable (k : Type) [Field k]
variable {k}
variable {M N : Type} [AddCommGroup M] [Module k M] [Module k[X] M]
    [IsScalarTower k k[X] M] [FiniteDimensional k M]
    [AddCommGroup N] [Module k N] [Module k[X] N]
    [IsScalarTower k k[X] N] [FiniteDimensional k N]
namespace PositivityTheory.Xgn.CharZeroFreeModule
theorem _root_.solution : chi k (M × N) = chi k M * chi k N := by
  unfold chi
  rw [← LinearMap.charpoly_prodMap]
  congr 1
end PositivityTheory.Xgn.CharZeroFreeModule
