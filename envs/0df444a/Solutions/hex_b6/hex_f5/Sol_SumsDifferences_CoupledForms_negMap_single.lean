-- Prove2me | solution 1 for SumsDifferences.CoupledForms.negMap_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:21.386824+00:00
-- url     : https://prove2.me/submissions/9793d248-7690-4584-bd31-04b47ad31a41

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
theorem _root_.solution (a : G) (r : ℝ) :
    negMap (AddMonoidAlgebra.single a r) = AddMonoidAlgebra.single (-a) r := by
  show AddMonoidAlgebra.mapDomain (fun x : G => -x) (AddMonoidAlgebra.single a r) = AddMonoidAlgebra.single (-a) r
  exact AddMonoidAlgebra.mapDomain_single
end SumsDifferences.CoupledForms
