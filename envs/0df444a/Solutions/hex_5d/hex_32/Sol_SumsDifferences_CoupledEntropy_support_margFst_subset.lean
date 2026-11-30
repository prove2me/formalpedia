-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.support_margFst_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:02.178005+00:00
-- url     : https://prove2.me/submissions/29a38287-978b-4771-a46b-6e5512b4f0d0

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Theorems.hex_c3.hex_a9.Thm_SumsDifferences_CoupledEntropy_support_subset_image_of_pushWeight
public import Theorems.hex_09.hex_54.Thm_SumsDifferences_CoupledEntropy_pushWeight_fst_eq_margFst

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [AddCommGroup G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution {Γ : Finset (G × G)} {X Y : Finset G} (h : Γ ⊆ X ×ˢ Y) :
    (margFst Γ).coeff.support ⊆ X := by
  intro z hz
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp
    (support_subset_image_of_pushWeight (pushWeight_fst_eq_margFst Γ) hz)
  exact (Finset.mem_product.mp (h hq)).1
end SumsDifferences.CoupledEntropy
