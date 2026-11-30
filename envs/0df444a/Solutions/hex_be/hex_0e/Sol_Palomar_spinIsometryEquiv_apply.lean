-- Prove2me | solution 1 for Palomar.spinIsometryEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T09:37:04.075406+00:00
-- url     : https://prove2.me/submissions/ed0d7311-6bb5-440b-9919-5ad0fc66299d

import Definitions.hex_de.hex_1f.Def_Spinor
import Definitions.hex_79.hex_a6.Def_Spinor_Solution

set_option autoImplicit false
open Palomar
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)]
namespace Palomar
theorem _root_.solution (x : spinGroup Q) (m : V) :
    spinIsometryEquiv Q x m = spinLinearEquiv Q x m := rfl
end Palomar
