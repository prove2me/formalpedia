-- Prove2me | solution 1 for P2M_WeylAlgebra_x_commute___c3dacaa68655
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:39:16.150028+00:00
-- url     : https://prove2.me/submissions/bbf54450-d710-4078-a7f7-ccc96c21efe9

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Theorems.hex_af.hex_25.Thm_P2M_WeylAlgebra___commute_17828e83c9ac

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
theorem _root_.solution (i : σ) (p : MvPolynomial σ R) : Commute (x R i) (ι R σ p) := by
  simpa using ι_commute (X i) p
end WeylAlgebra
