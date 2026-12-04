-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ald.blk_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:41:43.659527+00:00
-- url     : https://prove2.me/submissions/5d978872-7f14-4a5a-b24f-aa1091eb0128

import Definitions.hex_73.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_Em0Injective
import Definitions.hex_b6.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_BlockIndexInrLast
import Theorems.hex_b3.hex_77.Thm_PositivityTheory_SiegelWeilFormula_Ald_blk_one
import Theorems.hex_99.hex_2c.Thm_PositivityTheory_SiegelWeilFormula_Ald_blk_inj
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
variable {R : Type*}
namespace PositivityTheory.SiegelWeilFormula.Ald
theorem _root_.solution [Semiring R] {N n : ℕ} (h : n + 1 = N) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    blk h M 1 = 1 ↔ M = 1 := by
  constructor
  · intro e
    exact (PositivityTheory.SiegelWeilFormula.Ald.blk_inj h (e.trans (PositivityTheory.SiegelWeilFormula.Ald.blk_one h).symm)).1
  · rintro rfl
    exact PositivityTheory.SiegelWeilFormula.Ald.blk_one h
end PositivityTheory.SiegelWeilFormula.Ald
