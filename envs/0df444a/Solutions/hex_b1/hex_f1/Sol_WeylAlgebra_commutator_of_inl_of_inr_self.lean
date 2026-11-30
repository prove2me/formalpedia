-- Prove2me | solution 1 for WeylAlgebra.commutator_of_inl_of_inr_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:40:35.340679+00:00
-- url     : https://prove2.me/submissions/b6e21ce9-280b-48cd-a3e1-324d97a9a49c

module
public import Mathlib
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Theorems.hex_3c.hex_1e.Thm_WeylAlgebra_of_inl_mul_of_inr_self

set_option autoImplicit false
@[expose] public section
public section
open WeylAlgebra
variable (R : Type*) [CommRing R] (σ : Type*)
variable {σ}
namespace WeylAlgebra
theorem _root_.solution (i : σ) :
    of R (Sum.inl i) * of R (Sum.inr i) - of R (Sum.inr i) * of R (Sum.inl i) = 1 := by
  rw [of_inl_mul_of_inr_self, add_sub_cancel_left]
end WeylAlgebra
