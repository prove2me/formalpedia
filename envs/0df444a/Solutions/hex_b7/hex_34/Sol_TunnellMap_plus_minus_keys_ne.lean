-- Prove2me | solution 1 for TunnellMap.plus_minus_keys_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:31:28.38664+00:00
-- url     : https://prove2.me/submissions/9598e9af-1556-4058-a2e2-8200373c1c01

import Definitions.hex_a4.hex_0b.Def_TunnellMap_PrimitiveDirection
import Definitions.hex_42.hex_33.Def_TunnellMap_GloballyRankedExistence
import Definitions.hex_4a.hex_05.Def_TunnellMap_ProjectiveKey
import Theorems.hex_87.hex_32.Thm_TunnellMap_directionKey_eq_iff
import Theorems.hex_25.hex_f8.Thm_TunnellMap_plus_minus_directions_ne

set_option autoImplicit true
open TunnellMap
namespace TunnellMap
theorem _root_.solution {n : ℤ} (s : BResidual n) (t : AResidual n) :
    directionKey (plusVector s t) ≠ directionKey (minusVector s t) := by
  intro h
  exact plus_minus_directions_ne s t (directionKey_eq_iff.mp h)
end TunnellMap
