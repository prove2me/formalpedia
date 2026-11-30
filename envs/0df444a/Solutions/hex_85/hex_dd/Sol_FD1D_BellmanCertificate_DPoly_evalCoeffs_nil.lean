-- Prove2me | solution 1 for FD1D.BellmanCertificate.DPoly.evalCoeffs_nil
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:45:08.266997+00:00
-- url     : https://prove2.me/submissions/fe78692a-edae-4009-8e04-b662afa2cd53

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly
namespace FD1D.BellmanCertificate.DPoly
theorem _root_.solution [Zero S] [Add S] [Mul S]
    (f : R → S) (x : S) :
    evalCoeffs f x [] = 0 := rfl
end FD1D.BellmanCertificate.DPoly
