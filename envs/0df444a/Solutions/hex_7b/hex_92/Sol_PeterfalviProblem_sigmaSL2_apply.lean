-- Prove2me | solution 1 for PeterfalviProblem.sigmaSL2_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:51:44.270717+00:00
-- url     : https://prove2.me/submissions/fe2edcee-8c33-404a-939a-95698accf638

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example

set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
variable (q : ℕ)
namespace PeterfalviProblem
theorem _root_.solution (hq : q ≠ 0) (g : normOneFrobeniusGroup 2 q) :
    sigmaSL2 q hq g =
      SL2.upper g.left.toAdd * SL2.torus (sqrtHom q (g.right : (GaloisField 2 q)ˣ)) := rfl
end PeterfalviProblem
