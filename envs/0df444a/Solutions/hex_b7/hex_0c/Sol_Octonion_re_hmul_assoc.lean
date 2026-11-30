-- Prove2me | solution 1 for Octonion.re_hmul_assoc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:46:00.848577+00:00
-- url     : https://prove2.me/submissions/337b25c5-506e-40fd-98c9-9cdaf6e3371a

import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Theorems.hex_ac.hex_cd.Thm_Octonion_re_mul_assoc

set_option autoImplicit true
open Octonion
namespace Octonion
theorem _root_.solution (x y z : Octonion) : re ((x * y) * z) = re (x * (y * z)) :=
  re_mul_assoc x y z
end Octonion
