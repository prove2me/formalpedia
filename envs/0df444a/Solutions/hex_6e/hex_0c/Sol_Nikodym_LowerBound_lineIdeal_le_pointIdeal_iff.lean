-- Prove2me | solution 1 for Nikodym.LowerBound.lineIdeal_le_pointIdeal_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:26:50.355136+00:00
-- url     : https://prove2.me/submissions/e0a6a567-2633-47f5-8d4b-dcd90a7b3af5

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_87.hex_dc.Thm_Nikodym_LowerBound_lineIdeal_le_pointIdeal
import Theorems.hex_36.hex_fa.Thm_Nikodym_LowerBound_exists_eq_add_smul_of_lineIdeal_le_pointIdeal

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution {v : Fin d → K} (hv : v ≠ 0) {x : Fin d → K} :
    lineIdeal b v ≤ pointIdeal x ↔ ∃ a : K, x = b + a • v := by
  refine ⟨exists_eq_add_smul_of_lineIdeal_le_pointIdeal b hv, ?_⟩
  rintro ⟨a, rfl⟩
  exact lineIdeal_le_pointIdeal b v a
end Nikodym.LowerBound
