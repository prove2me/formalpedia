-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.entropy_eq_ent_of_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:38:46.836276+00:00
-- url     : https://prove2.me/submissions/2724a2eb-b443-4ee0-8e1c-bf86dece3c62

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution {f : AddMonoidAlgebra ℝ G} {S : Finset G}
    (h : f.coeff.support ⊆ S) : entropy S (⇑f.coeff) = ent f := by
  simp only [ent, entropy]
  refine (Finset.sum_subset h fun x _ hx => ?_).symm
  rw [Finsupp.notMem_support_iff.mp hx, Real.negMulLog_zero]
end SumsDifferences.CoupledEntropy
