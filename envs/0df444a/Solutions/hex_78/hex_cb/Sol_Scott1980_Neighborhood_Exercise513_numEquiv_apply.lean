-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise513.numEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:16:00.681554+00:00
-- url     : https://prove2.me/submissions/95fcfb26-2154-4861-afce-03a3eac8d127

import Mathlib.Logic.Equiv.Nat
import Mathlib.Order.Hom.Set
import Mathlib.Data.Set.Image
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_e8.Def_Scott1980_Neighborhood_Exercise513

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise513
namespace Scott1980.Neighborhood.Exercise513
theorem _root_.solution (p : ℕ × ℕ) : numEquiv p = num p.1 p.2 := rfl
end Scott1980.Neighborhood.Exercise513
