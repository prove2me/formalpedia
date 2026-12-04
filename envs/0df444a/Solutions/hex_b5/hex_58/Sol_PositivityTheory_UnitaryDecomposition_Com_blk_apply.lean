-- Prove2me | solution 1 for PositivityTheory.UnitaryDecomposition.Com.blk_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:48:02.954852+00:00
-- url     : https://prove2.me/submissions/a2297887-2b28-4243-9e43-4b1c0985e700

import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_a3.hex_0c.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_ContDiffEmb
import Theorems.hex_53.hex_1e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_reindex
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk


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
open scoped ContDiff
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.Com
open Formalism.REAL PI.DSInfCharCap CompanionTheory.D.Upq.Sm
variable {n : ℕ} (e : Fin n ⊕ Unit ≃ Fin (n + 1))
namespace PositivityTheory.UnitaryDecomposition.Com
theorem _root_.solution (A : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    blk e (A, c) = Matrix.reindex e e (Matrix.fromBlocks A 0 0 (c • 1)) := rfl
end PositivityTheory.UnitaryDecomposition.Com
