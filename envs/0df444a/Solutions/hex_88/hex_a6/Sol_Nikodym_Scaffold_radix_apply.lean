-- Prove2me | solution 1 for Nikodym.Scaffold.radix_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:58:19.100065+00:00
-- url     : https://prove2.me/submissions/88f55db3-af7e-4900-9508-0f16ba9585f3

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {n q k : ℕ}
namespace Nikodym.Scaffold
theorem _root_.solution (i : Fin k) : radix n q k i = Params.Q n q (i.val + 1) := rfl
end Nikodym.Scaffold
