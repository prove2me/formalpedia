-- Prove2me | solution 1 for SumsDifferences.CoupledForms.negMap_apply_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:57.119534+00:00
-- url     : https://prove2.me/submissions/610eecda-ae56-461c-a225-ae77784dabf0

module
public import Mathlib
public import Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution (f : AddMonoidAlgebra ℝ G) (y : G) : (negMap f).coeff (-y) = f.coeff y := by
  show Finsupp.mapDomain (fun x : G => -x) f.coeff (-y) = f.coeff y
  exact Finsupp.mapDomain_apply neg_injective f.coeff y
end SumsDifferences.CoupledForms
