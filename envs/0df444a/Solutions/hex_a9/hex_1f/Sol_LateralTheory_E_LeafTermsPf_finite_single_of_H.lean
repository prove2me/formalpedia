-- Prove2me | solution 1 for LateralTheory.E.LeafTermsPf.finite_single_of_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:04:20.768399+00:00
-- url     : https://prove2.me/submissions/cc1ab32d-21e5-445a-a633-6ded55f736b6

import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
import Definitions.hex_29.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_LeafTermsPf
import Theorems.hex_19.hex_5b.Thm_LateralTheory_E_LeafTermsPf_finite_of_retract
import Theorems.hex_4f.hex_18.Thm_LateralTheory_E_LeafTermsPf_finite_of_iso
import Theorems.hex_ac.hex_0f.Thm_LateralTheory_E_LeafTermsPf_etale_chain_complex_degree_zero_incl_proj_eq_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafTermsPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.LeafTermsPf
theorem _root_.solution (Z : Scheme.{0}) (F : Shv R) (m : ℤ) (h : Finite (H R (sch.obj Z) F m)) :
    Finite (HK R ((HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) 0).obj ((free R).obj (yoneda.obj Z))) F m) :=
  finite_of_iso (chainsXIso R (disc.obj (yoneda.obj Z)) 0).symm F m
    (finite_of_retract _ _ (etale_chain_complex_degree_zero_incl_proj_eq_id (R := R) (yoneda.obj Z)) F m h)
end LateralTheory.E.LeafTermsPf
