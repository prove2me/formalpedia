-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.pushWeight_snd_eq_margSnd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:04:11.049019+00:00
-- url     : https://prove2.me/submissions/6331ba71-eb9e-4009-97b4-73f3d757760a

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
omit [AddCommGroup G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution (Γ : Finset (G × G)) (z : G) :
    pushWeight Γ (fun _ => (#Γ : ℝ)⁻¹) Prod.snd z = (margSnd Γ).coeff z := by
  simp only [pushWeight, margSnd, Finset.sum_filter]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
end SumsDifferences.CoupledEntropy
