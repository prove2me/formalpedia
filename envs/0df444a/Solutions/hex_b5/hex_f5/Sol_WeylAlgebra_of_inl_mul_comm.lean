-- Prove2me | solution 1 for WeylAlgebra.of_inl_mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:27:01.519679+00:00
-- url     : https://prove2.me/submissions/12f1083d-6689-4258-9156-650e48d7acaa

module
public import Mathlib
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Theorems.hex_30.hex_38.Thm_WeylAlgebra_mkAlgHom_rel

set_option autoImplicit false
@[expose] public section
public section
open WeylAlgebra
variable (R : Type*) [CommRing R] (σ : Type*)
variable {σ}
namespace WeylAlgebra
theorem _root_.solution (i j : σ) :
    of R (Sum.inl i) * of R (Sum.inl j) = of R (Sum.inl j) * of R (Sum.inl i) := by
  simpa only [of, map_mul] using mkAlgHom_rel (Rel.inl_mul_comm (R := R) (σ := σ) i j)
end WeylAlgebra
