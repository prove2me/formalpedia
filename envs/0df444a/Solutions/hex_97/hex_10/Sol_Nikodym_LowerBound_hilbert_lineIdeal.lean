-- Prove2me | solution 1 for Nikodym.LowerBound.hilbert_lineIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:45:57.571128+00:00
-- url     : https://prove2.me/submissions/331d9f65-815d-4a78-8ad5-6fe83a095895

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_a8.hex_42.Thm_Nikodym_LowerBound_map_restrictionSpace_lineQuotEquiv
import Theorems.hex_b1.hex_0b.Thm_Nikodym_LowerBound_finrank_degreeLT

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution {v : Fin d → K} (hv : v ≠ 0) (t : ℕ) :
    hilbert (lineIdeal b v) t = t + 1 := by
  rw [hilbert, ← LinearEquiv.finrank_map_eq (lineQuotEquiv b hv).toLinearEquiv,
    map_restrictionSpace_lineQuotEquiv b hv t, finrank_degreeLT]
end Nikodym.LowerBound
