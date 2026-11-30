-- Prove2me | solution 1 for FD1D.BellmanCertificate.DPoly.coeffs_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:44:58.437135+00:00
-- url     : https://prove2.me/submissions/eef83969-c78a-4a3e-bf6a-beaf1bfd63d5

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly
namespace FD1D.BellmanCertificate.DPoly
theorem _root_.solution [One R] :
    (1 : DPoly R).coeffs = [1] := rfl
end FD1D.BellmanCertificate.DPoly
