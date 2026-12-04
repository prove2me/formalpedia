-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ald.eB_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:45:46.901193+00:00
-- url     : https://prove2.me/submissions/639a1c5b-466a-4f95-9f09-ab0dfee94feb

import Definitions.hex_73.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_Em0Injective
import Definitions.hex_b6.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_BlockIndexInrLast
import Theorems.hex_3d.hex_a0.Thm_PositivityTheory_SiegelWeilFormula_Ald_index_embedded_equiv
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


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
theorem _root_.solution {N n : ℕ} (h : n + 1 = N) (u : Fin n ⊕ Fin n) :
    eB h (Sum.map (em0 h) (em0 h) u) = Sum.inl u := by
  rcases u with a | a
  · show Equiv.sumSumSumComm _ _ _ _ (Sum.inl (PositivityTheory.SiegelWeilFormula.Ald.eI h (PositivityTheory.SiegelWeilFormula.Ald.em0 h a))) = _
    rw [PositivityTheory.SiegelWeilFormula.Ald.index_embedded_equiv]
    rfl
  · show Equiv.sumSumSumComm _ _ _ _ (Sum.inr (PositivityTheory.SiegelWeilFormula.Ald.eI h (PositivityTheory.SiegelWeilFormula.Ald.em0 h a))) = _
    rw [PositivityTheory.SiegelWeilFormula.Ald.index_embedded_equiv]
    rfl
end PositivityTheory.SiegelWeilFormula.Ald
