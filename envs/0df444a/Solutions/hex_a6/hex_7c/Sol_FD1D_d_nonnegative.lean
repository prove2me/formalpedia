-- Prove2me | solution 1 for FD1D.d_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:49.839799+00:00
-- url     : https://prove2.me/submissions/16db4afe-4a89-4310-926c-05c5618765ad

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman

set_option autoImplicit true
open FD1D
noncomputable section
namespace FD1D
theorem _root_.solution {y : ℝ} (hy : 0 ≤ y) : 0 ≤ d y := by
  unfold d
  positivity
end FD1D
