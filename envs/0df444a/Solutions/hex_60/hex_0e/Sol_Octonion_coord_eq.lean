-- Prove2me | solution 1 for Octonion.coord_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:26:13.510849+00:00
-- url     : https://prove2.me/submissions/63f41e1b-75ff-46a2-b0c6-b145d243450b

import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Definitions.hex_dc.hex_6a.Def_CompositionAlgebras_OctonionNucleus

set_option autoImplicit true
set_option maxHeartbeats 4000000
open Octonion
namespace Octonion
theorem _root_.solution {a b : Octonion} (hab : a = b) (k : Fin 8) : a.coords k = b.coords k := by
  rw [hab]
end Octonion
