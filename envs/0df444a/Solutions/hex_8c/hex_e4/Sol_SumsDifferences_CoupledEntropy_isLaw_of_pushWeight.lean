-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.isLaw_of_pushWeight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:59:27.728948+00:00
-- url     : https://prove2.me/submissions/61ba1736-17e0-4e69-bc66-a3427cb91ab7

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Theorems.hex_c3.hex_a9.Thm_SumsDifferences_CoupledEntropy_support_subset_image_of_pushWeight
public import Theorems.hex_61.hex_0b.Thm_SumsDifferences_pushWeight_nonneg
public import Theorems.hex_ae.hex_49.Thm_SumsDifferences_sum_pushWeight


set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [AddCommGroup G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution {ι : Type*} {Ω : Finset ι} {p : ι → ℝ} {F : ι → G}
    {h : AddMonoidAlgebra ℝ G} (hp : ∀ i ∈ Ω, 0 ≤ p i) (hsum : ∑ i ∈ Ω, p i = 1)
    (hw : ∀ z, pushWeight Ω p F z = h.coeff z) : IsLaw h := by
  refine ⟨fun x => hw x ▸ pushWeight_nonneg hp x, ?_⟩
  rw [Finset.sum_subset (support_subset_image_of_pushWeight hw)
    (fun x _ hx => Finsupp.notMem_support_iff.mp hx), ← hsum, ← sum_pushWeight Ω p F]
  exact Finset.sum_congr rfl fun x _ => (hw x).symm
end SumsDifferences.CoupledEntropy
