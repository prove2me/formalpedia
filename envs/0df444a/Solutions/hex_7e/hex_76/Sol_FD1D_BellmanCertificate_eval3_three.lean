-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval3_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:13:28.050664+00:00
-- url     : https://prove2.me/submissions/5891e4cf-6c56-41ad-aa94-16b33228a590

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution (u v z : ℝ) :
    eval3 (3 : Poly3) u v z = 3 := by
  change
    eval3 (DPoly.const (DPoly.const (DPoly.const (3 : ℤ)))) u v z = 3
  norm_num [eval3, eval2, eval1, DPoly.eval, DPoly.const,
    DPoly.evalCoeffs]
end FD1D.BellmanCertificate
