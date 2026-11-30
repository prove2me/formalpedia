-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval2_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:04:47.371897+00:00
-- url     : https://prove2.me/submissions/a391eec4-7813-42d6-82e0-21022bf2e2f5

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Theorems.hex_80.hex_61.Thm_FD1D_BellmanCertificate_DPoly_eval_mul
import Theorems.hex_3c.hex_1d.Thm_FD1D_BellmanCertificate_eval1_zero
import Theorems.hex_d3.hex_df.Thm_FD1D_BellmanCertificate_eval1_add
import Theorems.hex_ab.hex_43.Thm_FD1D_BellmanCertificate_eval1_mul
attribute [local simp] FD1D.BellmanCertificate.eval1_zero
attribute [local simp] FD1D.BellmanCertificate.eval1_add
attribute [local simp] FD1D.BellmanCertificate.eval1_mul

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution (p q : DPoly (DPoly ℤ)) (v z : ℝ) :
    eval2 (p * q) v z = eval2 p v z * eval2 q v z := by
  apply DPoly.eval_mul
  · exact eval1_zero z
  · intro a b
    exact eval1_add a b z
  · intro a b
    exact eval1_mul a b z
end FD1D.BellmanCertificate
