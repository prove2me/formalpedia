-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval2_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:04:51.421888+00:00
-- url     : https://prove2.me/submissions/e96a6bea-b2b6-4e43-97ec-ad52f26f2d81

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Theorems.hex_86.hex_e2.Thm_FD1D_BellmanCertificate_DPoly_eval_pow
import Theorems.hex_3c.hex_1d.Thm_FD1D_BellmanCertificate_eval1_zero
import Theorems.hex_ae.hex_e1.Thm_FD1D_BellmanCertificate_eval1_one
import Theorems.hex_d3.hex_df.Thm_FD1D_BellmanCertificate_eval1_add
import Theorems.hex_ab.hex_43.Thm_FD1D_BellmanCertificate_eval1_mul
attribute [local simp] FD1D.BellmanCertificate.eval1_zero
attribute [local simp] FD1D.BellmanCertificate.eval1_one
attribute [local simp] FD1D.BellmanCertificate.eval1_add
attribute [local simp] FD1D.BellmanCertificate.eval1_mul

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution (p : DPoly (DPoly ℤ)) (v z : ℝ) (n : ℕ) :
    eval2 (p ^ n) v z = eval2 p v z ^ n := by
  apply DPoly.eval_pow
  · exact eval1_zero z
  · exact eval1_one z
  · intro a b
    exact eval1_add a b z
  · intro a b
    exact eval1_mul a b z
end FD1D.BellmanCertificate
