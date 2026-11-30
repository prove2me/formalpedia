-- Prove2me | solution 1 for DixJac.RegularFunction.comp_aeval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:04:44.206259+00:00
-- url     : https://prove2.me/submissions/43db5633-aa36-4872-8b99-479b8281a954

module
public import Mathlib
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs

set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
variable {k : Type*} [CommRing k]
variable {σ τ ι : Type*}
open MvPolynomial.RegularFunction
namespace MvPolynomial.RegularFunction
theorem _root_.solution
    {σ τ ι : Type*}
    (F : RegularFunction k σ τ) (G : RegularFunction k τ ι)
    (a : σ → k) : (F.comp G).aeval a = G.aeval (F.aeval a) := by
  ext i
  rw [aeval, comp, MvPolynomial.aeval_bind₁, ←aeval]
  rfl
end MvPolynomial.RegularFunction
