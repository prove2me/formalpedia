-- Prove2me | solution 1 for DixJac.padG_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:30:51.229907+00:00
-- url     : https://prove2.me/submissions/8432ac6b-8f9e-4e23-9e1a-a056de9e878d

module
public import Definitions.hex_b1.hex_9a.Def_DixJac_Main
public import Definitions.hex_9a.hex_88.Def_DixJac_Pad
public import Theorems.hex_cb.hex_f7.Thm_WeylAlgebra_nf_monomial
public import Theorems.hex_8b.hex_be.Thm_WeylAlgebra_rep_of
public import Theorems.hex_a4.hex_2a.Thm_WeylAlgebra_rep_x_apply
public import Theorems.hex_02.hex_69.Thm_WeylAlgebra_rep_y_apply
attribute [local simp] WeylAlgebra.nf_monomial
attribute [local simp] WeylAlgebra.rep_of
attribute [local simp] WeylAlgebra.rep_x_apply
attribute [local simp] WeylAlgebra.rep_y_apply



set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial JacobianConjecture
open DixJac
variable {K : Type*} [Field K] {n : ℕ}
namespace DixJac
theorem _root_.solution (hn : 3 ≤ n) (u : Fin 3 ⊕ Fin (n - 3)) :
    padG (K := K) hn (padEquiv hn u) = padCoord hn u := by
  simp [padG]
end DixJac
