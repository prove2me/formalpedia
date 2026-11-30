-- Prove2me | solution 1 for FD1D.BellmanCertificate.DPoly.eval_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:03:42.505877+00:00
-- url     : https://prove2.me/submissions/69d5b510-8ff9-4f5e-b7e3-8fd232296934

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Theorems.hex_72.hex_38.Thm_FD1D_BellmanCertificate_DPoly_eval_const
import Theorems.hex_80.hex_61.Thm_FD1D_BellmanCertificate_DPoly_eval_mul
attribute [local simp] FD1D.BellmanCertificate.DPoly.eval_const

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly
namespace FD1D.BellmanCertificate.DPoly
theorem _root_.solution [Zero R] [One R] [Add R] [Mul R] [CommRing S]
    (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hfadd : ∀ a b, f (a + b) = f a + f b)
    (hfmul : ∀ a b, f (a * b) = f a * f b)
    (x : S) (p : DPoly R) (n : ℕ) :
    eval f x (pow p n) = eval f x p ^ n := by
  induction n with
  | zero =>
      rw [DPoly.pow, eval_const, hf1, pow_zero]
  | succ n ih =>
      rw [pow, eval_mul f hf0 hfadd hfmul, ih, pow_succ]
end FD1D.BellmanCertificate.DPoly
