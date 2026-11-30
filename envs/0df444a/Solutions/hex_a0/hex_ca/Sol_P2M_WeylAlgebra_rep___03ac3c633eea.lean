-- Prove2me | solution 1 for P2M_WeylAlgebra_rep___03ac3c633eea
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:23:27.639051+00:00
-- url     : https://prove2.me/submissions/e1d3f9b2-f4f4-4f94-bb71-0b28bd897b0a

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Theorems.hex_8b.hex_be.Thm_WeylAlgebra_rep_of
public import Theorems.hex_a4.hex_2a.Thm_WeylAlgebra_rep_x_apply
public import Theorems.hex_02.hex_69.Thm_WeylAlgebra_rep_y_apply
attribute [local simp] WeylAlgebra.rep_of
attribute [local simp] WeylAlgebra.rep_x_apply
attribute [local simp] WeylAlgebra.rep_y_apply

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
theorem _root_.solution (p : MvPolynomial σ R) : rep R σ (ι R σ p) = LinearMap.mulLeft R p := by
  have : (rep R σ).comp (ι R σ) = Algebra.lmul R (MvPolynomial σ R) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine LinearMap.ext fun q => ?_
    simp [repGen]
  exact congrArg (fun f => f p) this
end WeylAlgebra
