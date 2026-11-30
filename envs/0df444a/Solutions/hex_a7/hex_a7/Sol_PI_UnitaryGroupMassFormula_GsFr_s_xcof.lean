-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.s_xcof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:35:41.495404+00:00
-- url     : https://prove2.me/submissions/2144b973-23fd-452f-b807-1fe419fbd2d0

import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Definitions.hex_9b.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_SMulVec
import Theorems.hex_64.hex_af.Thm_PI_UnitaryGroupMassFormula_GsFr_s_mulVec
import Theorems.hex_d5.hex_91.Thm_PI_UnitaryGroupMassFormula_GsFr_s_smul
import Theorems.hex_ce.hex_85.Thm_PI_UnitaryGroupMassFormula_GsFr_s_adj
import Theorems.hex_13.hex_25.Thm_PI_UnitaryGroupMassFormula_GsFr_s_Zhat
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) {Y : E → B.Mat k r} (hY : Sm Y s) :
    Sm (fun x => xcof k r z z' (Y x)) s := by
  simp only [xcof]
  exact ContDiffOn.sum fun b _ =>
    s_smul (s_adj (fun i j => s_Zhat z z' hY i j) _ _) (s_mulVec hY contDiffOn_const)
end PI.UnitaryGroupMassFormula.GsFr
