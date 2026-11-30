-- Prove2me | solution 1 for Nikodym.Scaffold.D_eq_prod_filter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:06:34.174812+00:00
-- url     : https://prove2.me/submissions/bc4a6b4b-0d87-41c9-b28e-ede842f2d66f

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {k : ℕ}
namespace Nikodym.Scaffold
theorem _root_.solution (Q : Fin k → ℕ) (i : Fin k) :
    D Q i = ∏ j ∈ Finset.univ.filter (· < i), Q j := rfl
end Nikodym.Scaffold
