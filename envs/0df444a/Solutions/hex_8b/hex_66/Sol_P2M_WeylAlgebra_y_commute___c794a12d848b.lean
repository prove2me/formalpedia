-- Prove2me | solution 1 for P2M_WeylAlgebra_y_commute___c794a12d848b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:39:39.4579+00:00
-- url     : https://prove2.me/submissions/b9287d3d-a587-40d1-a725-74558c63b9fe

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Theorems.hex_1d.hex_01.Thm_P2M_WeylAlgebra___commute_e8aba4235ddf

set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable (R : Type*) [CommRing R] {σ : Type*}
variable {R}
variable (R σ)
variable {R σ}
namespace WeylAlgebra
theorem _root_.solution (i : σ) (p : MvPolynomial σ R) : Commute (y R i) (η R σ p) := by
  simpa using η_commute (X i) p
end WeylAlgebra
