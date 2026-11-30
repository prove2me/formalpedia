-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval3_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:13:18.175034+00:00
-- url     : https://prove2.me/submissions/fb30e189-bf09-41d1-b14d-93b5d78170d6

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution (u v z : ℝ) :
    eval3 (2 : Poly3) u v z = 2 := by
  change
    eval3 (DPoly.const (DPoly.const (DPoly.const (2 : ℤ)))) u v z = 2
  norm_num [eval3, eval2, eval1, DPoly.eval, DPoly.const,
    DPoly.evalCoeffs]
end FD1D.BellmanCertificate
