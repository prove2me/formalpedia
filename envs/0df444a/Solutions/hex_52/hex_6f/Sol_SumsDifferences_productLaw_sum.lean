-- Prove2me | solution 1 for SumsDifferences.productLaw_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:01:46.196919+00:00
-- url     : https://prove2.me/submissions/399488d6-f862-4a0a-9c76-3ea88bb4dc95

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι ν α β γ : Type*}
namespace SumsDifferences
theorem _root_.solution {p : ι → ℝ} {r : ν → ℝ} {Ω : Finset ι} {Λ : Finset ν}
    (hp : ∑ i ∈ Ω, p i = 1) (hr : ∑ j ∈ Λ, r j = 1) :
    ∑ z ∈ Ω ×ˢ Λ, productLaw p r z = 1 := by
  rw [Finset.sum_product]
  simp only [productLaw]
  rw [Finset.sum_congr rfl (fun i _ => by rw [← Finset.mul_sum, hr, mul_one])]
  exact hp
end SumsDifferences
