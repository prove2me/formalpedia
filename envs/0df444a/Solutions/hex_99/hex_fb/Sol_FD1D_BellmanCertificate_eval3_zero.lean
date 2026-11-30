-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval3_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:02:57.940288+00:00
-- url     : https://prove2.me/submissions/182f2ba7-4c6b-4bd4-9db6-17faa40f612f

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution (u v z : ℝ) : eval3 0 u v z = 0 := rfl
end FD1D.BellmanCertificate
