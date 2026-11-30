-- Prove2me | solution 1 for FD1D.root_bellman_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:02:03.921996+00:00
-- url     : https://prove2.me/submissions/186710eb-3e8c-4c19-96c8-4a5c9961ffb7

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman

set_option autoImplicit true
open FD1D
noncomputable section
namespace FD1D
theorem _root_.solution (h y : ℝ) :
    h ^ 2 / 3 + B h 0 y =
      h ^ 2 * (1 - y) *
        (5 + (1 - y) * (3 + 7 * y + 14 * y ^ 2 + 21 * y ^ 3)) / 24 := by
  unfold B d
  ring
end FD1D
