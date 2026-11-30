-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval1_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:44:44.081197+00:00
-- url     : https://prove2.me/submissions/8ea24324-e216-406a-a41a-dc585168724a

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Theorems.hex_16.hex_ab.Thm_FD1D_BellmanCertificate_DPoly_eval_nonnegative_of_all

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution
    {p : DPoly ℤ} (hp : allNonnegative1 p = true)
    {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ eval1 p z := by
  apply DPoly.eval_nonnegative_of_all
    (fun c : ℤ => decide (0 ≤ c)) (fun c : ℤ => (c : ℝ)) ?_ hz p hp
  intro c hc
  exact_mod_cast of_decide_eq_true hc
end FD1D.BellmanCertificate
