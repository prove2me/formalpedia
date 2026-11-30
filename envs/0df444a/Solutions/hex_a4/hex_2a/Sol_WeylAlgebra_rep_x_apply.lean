-- Prove2me | solution 1 for WeylAlgebra.rep_x_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:04:51.361676+00:00
-- url     : https://prove2.me/submissions/cfcec2d3-8a94-47df-9e9c-a92f219546ae

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Theorems.hex_8b.hex_be.Thm_WeylAlgebra_rep_of
attribute [local simp] WeylAlgebra.rep_of

set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable (R : Type*) [CommRing R] {σ : Type*}
variable {R}
variable (R σ)
variable {R σ}
variable (R σ)
variable {R σ}
namespace WeylAlgebra
theorem _root_.solution (i : σ) (p : MvPolynomial σ R) : rep R σ (x R i) p = X i * p := by
  simp [repGen]
end WeylAlgebra
