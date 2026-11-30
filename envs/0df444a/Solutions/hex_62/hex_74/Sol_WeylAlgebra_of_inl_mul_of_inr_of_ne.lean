-- Prove2me | solution 1 for WeylAlgebra.of_inl_mul_of_inr_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:27:10.460873+00:00
-- url     : https://prove2.me/submissions/02890ad4-2eb2-4180-9ef2-df1cf4abd8d4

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
theorem _root_.solution {i j : σ} (h : i ≠ j) :
    of R (Sum.inl i) * of R (Sum.inr j) = of R (Sum.inr j) * of R (Sum.inl i) := by
  simpa only [of, map_mul] using mkAlgHom_rel (Rel.inl_mul_inr_of_ne (R := R) (σ := σ) h)
end WeylAlgebra
