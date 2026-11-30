-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.uniform_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:03:41.616972+00:00
-- url     : https://prove2.me/submissions/5bc79afa-e225-46d4-b4c8-4f1a8f2303b1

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
theorem _root_.solution {ι : Type*} {Γ : Finset ι} (hΓ : Γ.Nonempty) :
    ∑ _q ∈ Γ, (#Γ : ℝ)⁻¹ = 1 := by
  have : (0 : ℝ) < #Γ := by exact_mod_cast hΓ.card_pos
  rw [Finset.sum_const, nsmul_eq_mul]
  field_simp
end SumsDifferences.CoupledEntropy
