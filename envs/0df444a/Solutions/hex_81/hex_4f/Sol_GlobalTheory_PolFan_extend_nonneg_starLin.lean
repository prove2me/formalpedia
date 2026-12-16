-- Prove2me | solution 1 for GlobalTheory.PolFan.extend_nonneg_starLin
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T06:25:41.021333+00:00
-- url     : https://prove2.me/submissions/1a5a284b-0741-4785-a21a-1a785ce8c360

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_f5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRStarDepthLeOfCentreBoundStatement
import Definitions.hex_00.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentreDepthLeStarDepthOfCellStatement
import Definitions.hex_cc.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionFunctionLinearOnCells
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_AmpleLocal_Sc_extend
import Theorems.hex_44.hex_4c.Thm_GlobalTheory_SS_StalkDer_extend
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3b.hex_3b.Thm_ReciprocityTheory_L2DbarEstimates_F_extend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
noncomputable section
open GlobalTheory GlobalTheory.PolFan
theorem _root_.solution {m m' : ℕ} (s : Fin m' ↪ Fin m) {d : Fin m' → ℝ} (hd : ∀ j, 0 ≤ d j) (i : Fin m) :
    0 ≤ Function.extend s d 0 i := by
  by_cases h : ∃ j, s j = i
  · obtain ⟨j, rfl⟩ := h
    rw [s.injective.extend_apply]
    exact hd j
  · rw [Function.extend_apply' _ _ _ h]
    simp
