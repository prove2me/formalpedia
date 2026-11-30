-- Prove2me | solution 1 for HsVirial.hardSphereEdgeDistance_mk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:23:38.830231+00:00
-- url     : https://prove2.me/submissions/9f30e204-888a-4263-b24e-022ce78d6723

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC

set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {V : Type*} {d : Nat}
    (position : V → HSPosition d) (i j : V) :
    hardSphereEdgeDistance position s(i, j) = ‖position i - position j‖ := by
  rfl
end HsVirial
