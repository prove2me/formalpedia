-- Prove2me | solution 1 for Nikodym.LowerBound.lineIn_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:03:08.035493+00:00
-- url     : https://prove2.me/submissions/bd99edab-7695-4fcd-8fae-62bc5c44b965

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_fb.hex_eb.Thm_Nikodym_LowerBound_mem_lineIdeal
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {b v : Fin d → K}
namespace Nikodym.LowerBound
theorem _root_.solution : LineIn I b v ↔ ∀ f ∈ I, lineRes b v f = 0 := by
  simp only [LineIn, SetLike.le_def, mem_lineIdeal]
end Nikodym.LowerBound
