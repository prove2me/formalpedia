-- Prove2me | solution 1 for SumsDifferences.CoupledForms.pw_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:06:27.032596+00:00
-- url     : https://prove2.me/submissions/a62dfab1-1f82-4644-8b61-d14c3d3bc2a2

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Theorems.hex_60.hex_5d.Thm_SumsDifferences_CoupledEntropy_uniform_sum
public import Theorems.hex_52.hex_6f.Thm_SumsDifferences_productLaw_sum


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution {Γ : Finset (G × G)} (hΓ : Γ.Nonempty) : ∑ q ∈ Γ ×ˢ Γ, pw Γ q = 1 :=
  productLaw_sum (uniform_sum hΓ) (uniform_sum hΓ)
end SumsDifferences.CoupledForms
