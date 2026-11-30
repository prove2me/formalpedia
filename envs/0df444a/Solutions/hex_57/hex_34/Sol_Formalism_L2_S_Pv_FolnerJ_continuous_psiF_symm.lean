-- Prove2me | solution 1 for Formalism.L2.S.Pv.FolnerJ.continuous_psiF_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:37:16.764002+00:00
-- url     : https://prove2.me/submissions/e8691081-4775-449e-8e0e-2195744149be

import Mathlib
import Definitions.hex_cd.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerG2
import Definitions.hex_98.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_IsFolnerOfEquiv
import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_28.hex_03.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BesselLevi
import Definitions.hex_35.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerJ2
import Theorems.hex_7c.hex_88.Thm_Formalism_L2_S_Pv_FolnerJ_continuous_uMat
import Theorems.hex_ff.hex_e4.Thm_Formalism_L2_SG_Pf_WFL_conj_mem_UH
import Theorems.hex_ea.hex_11.Thm_Formalism_L2_SG_Pf_WFL_uMat_mem
import Theorems.hex_75.hex_2a.Thm_Formalism_L2_SG_WuDecayPf_continuous_uMat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.FolnerJ
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf.EnergyAbs Formalism.L2.S.Pv.FolnerS Formalism.L2.S.Pv.FolnerG
  Formalism.L2.S.Pv.FolnerT PI.QuotSetU.UnitaryGroupMassFormula.ModW PI.QuotSetU.UnitaryGroupMassFormula.ModW.MG
open Formalism.MainNotions.S (uMat)
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
  {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.L2.S.Pv.FolnerJ
theorem _root_.solution (hF : IsFrameJ ε e f wf z0) : Continuous (psiF hF).symm := by
  rw [continuous_iff_toM]
  have e1 : (fun s : Formalism.REAL.UJ ε => ((psiF hF).symm s).toM) = fun s => Qi ε e f wf z0 * uMat s * Qm e f wf z0 := by
    funext s; exact toM_ofM _ (conj_mem_UH hF (uMat_mem s))
  rw [e1]
  exact (continuous_const.matrix_mul continuous_uMat).matrix_mul continuous_const
end Formalism.L2.S.Pv.FolnerJ
