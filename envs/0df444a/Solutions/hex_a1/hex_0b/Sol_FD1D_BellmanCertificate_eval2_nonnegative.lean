-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval2_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:00:49.989698+00:00
-- url     : https://prove2.me/submissions/943c8a2c-408e-40e4-b8ee-28a6baa7d70b

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Theorems.hex_16.hex_ab.Thm_FD1D_BellmanCertificate_DPoly_eval_nonnegative_of_all
import Theorems.hex_78.hex_b3.Thm_FD1D_BellmanCertificate_eval1_nonnegative

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution
    {p : DPoly (DPoly ℤ)} (hp : allNonnegative2 p = true)
    {v z : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z) :
    0 ≤ eval2 p v z := by
  apply DPoly.eval_nonnegative_of_all
    allNonnegative1 (fun q => eval1 q z) ?_ hv p hp
  intro q hq
  exact eval1_nonnegative hq hz
end FD1D.BellmanCertificate
