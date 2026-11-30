-- Prove2me | solution 1 for FD1D.BellmanCertificate.DPoly.coeffs_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:44:27.734593+00:00
-- url     : https://prove2.me/submissions/1f02fcb0-d189-4773-86ac-e2f1343d1e2a

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly
namespace FD1D.BellmanCertificate.DPoly
theorem _root_.solution [Zero R] :
    (0 : DPoly R).coeffs = [] := rfl
end FD1D.BellmanCertificate.DPoly
