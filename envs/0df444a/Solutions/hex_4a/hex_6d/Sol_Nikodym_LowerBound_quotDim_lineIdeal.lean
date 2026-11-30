-- Prove2me | solution 1 for Nikodym.LowerBound.quotDim_lineIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:42:26.599536+00:00
-- url     : https://prove2.me/submissions/b496601a-51d0-4fab-bfa6-6fd1c6160614

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Theorems.hex_5a.hex_fc.Thm_Nikodym_LowerBound_quotDim_of_ringKrullDim_eq

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (b : Fin d → K) {v : Fin d → K} (hv : v ≠ 0) :
    quotDim (lineIdeal b v) = 1 :=
  quotDim_of_ringKrullDim_eq <| by
    rw [ringKrullDim_eq_of_ringEquiv (lineQuotEquiv b hv).toRingEquiv,
      Polynomial.ringKrullDim_of_isNoetherianRing (R := K), ringKrullDim_eq_zero_of_field K,
      zero_add,
      Nat.cast_one]
end Nikodym.LowerBound
