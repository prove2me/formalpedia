-- Prove2me | solution 1 for Nikodym.LowerBound.hilbert_lineIdeal_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:25:25.753277+00:00
-- url     : https://prove2.me/submissions/2fa5f1bd-c505-44e7-a38c-660d17ad37de

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_97.hex_10.Thm_Nikodym_LowerBound_hilbert_lineIdeal

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution {v : Fin d → K} (hv : v ≠ 0) (t : ℕ) :
    hilbert (lineIdeal b v) t ≤ t + 1 :=
  (hilbert_lineIdeal b hv t).le
end Nikodym.LowerBound
