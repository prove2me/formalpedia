-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval2_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:03:22.074108+00:00
-- url     : https://prove2.me/submissions/637494fc-5750-433a-ac08-c08a4f9302f3

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Theorems.hex_23.hex_db.Thm_FD1D_BellmanCertificate_DPoly_eval_neg
import Theorems.hex_bc.hex_fa.Thm_FD1D_BellmanCertificate_eval1_neg
attribute [local simp] FD1D.BellmanCertificate.eval1_neg

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution (p : DPoly (DPoly ℤ)) (v z : ℝ) :
    eval2 (-p) v z = -eval2 p v z := by
  apply DPoly.eval_neg
  intro a
  exact eval1_neg a z
end FD1D.BellmanCertificate
