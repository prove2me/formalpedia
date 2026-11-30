-- Prove2me | solution 2 for Nikodym.LowerBound.finrank_degreeLT
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:23:06.018164+00:00
-- url     : https://prove2.me/submissions/28579922-1d02-4345-b51f-145a95767c01

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem solution (n : ℕ) : Module.finrank K (Polynomial.degreeLT K n) = n := by
  rw [(Polynomial.degreeLTEquiv K n).finrank_eq, Module.finrank_fin_fun]

