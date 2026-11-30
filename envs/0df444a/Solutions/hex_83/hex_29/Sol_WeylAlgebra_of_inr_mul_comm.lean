-- Prove2me | solution 1 for WeylAlgebra.of_inr_mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:27:06.184113+00:00
-- url     : https://prove2.me/submissions/dd883774-8749-4bb0-b080-7d9fb23cd7d9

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
    of R (Sum.inr i) * of R (Sum.inr j) = of R (Sum.inr j) * of R (Sum.inr i) := by
  simpa only [of, map_mul] using mkAlgHom_rel (Rel.inr_mul_comm (R := R) (σ := σ) i j)
end WeylAlgebra
