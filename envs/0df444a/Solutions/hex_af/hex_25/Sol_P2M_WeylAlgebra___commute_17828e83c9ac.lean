-- Prove2me | solution 1 for P2M_WeylAlgebra___commute_17828e83c9ac
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:30:21.435537+00:00
-- url     : https://prove2.me/submissions/622f43a7-8392-4225-84c0-67ac9f25b968

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Theorems.hex_ca.hex_2d.Thm_commute_aevalComm_aevalComm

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
theorem _root_.solution (p q : MvPolynomial σ R) : Commute (ι R σ p) (ι R σ q) :=
  commute_aevalComm_aevalComm _ _ p q
end WeylAlgebra
