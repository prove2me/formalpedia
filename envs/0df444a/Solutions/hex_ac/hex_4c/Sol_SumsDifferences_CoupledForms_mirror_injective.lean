-- Prove2me | solution 1 for SumsDifferences.CoupledForms.mirror_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:09:18.15097+00:00
-- url     : https://prove2.me/submissions/f34026b0-00fd-42db-8070-eb302706e517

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
theorem _root_.solution : Function.Injective (fun q : G × G => (-q.2, -q.1)) := by
  intro a b h
  simp only [Prod.mk.injEq, neg_inj] at h
  exact Prod.ext h.2 h.1
end SumsDifferences.CoupledForms
