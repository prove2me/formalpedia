-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ald.block_index_inl_embedded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:03:59.467277+00:00
-- url     : https://prove2.me/submissions/dad9d181-7a63-4bec-8397-52547108e349

import Definitions.hex_b6.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_BlockIndexInrLast
import Definitions.hex_71.hex_4b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SiegelA
import Theorems.hex_8b.hex_6d.Thm_PositivityTheory_SiegelWeilFormula_Ald_eB_map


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
namespace PositivityTheory.SiegelWeilFormula.Ald
theorem _root_.solution {N n : ℕ} (h : n + 1 = N) (a : Fin n) : eB h (Sum.inl (em0 h a)) = Sum.inl (Sum.inl a) :=
  PositivityTheory.SiegelWeilFormula.Ald.eB_map h (Sum.inl a)
end PositivityTheory.SiegelWeilFormula.Ald
