-- Prove2me | solution 1 for Formalism.L2.S.Pv.FolnerS.aT_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:01:16.315064+00:00
-- url     : https://prove2.me/submissions/8db00ac0-f945-4099-b98a-e5a6e08768e6

import Mathlib
import Definitions.hex_44.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerAbs
import Definitions.hex_66.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_ModBase
import Definitions.hex_bd.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnipotentRadicalContracting
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_cb.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_IsClosedS
import Definitions.hex_bd.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MaximalCompactIsCompact
import Definitions.hex_54.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerS2
import Theorems.hex_fe.hex_a9.Thm_Formalism_L2_S_Pv_FolnerS_toM_cjB_aT
import Theorems.hex_bd.hex_92.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_dS_conj_S_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal Pointwise
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.FolnerS
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula PI.QuotSetU.UnitaryGroupMassFormula.SW PI.QuotSetU.UnitaryGroupMassFormula.ModW PI.QuotSetU.UnitaryGroupMassFormula.ModW.MG
  Formalism.L2.S.Pv.FolnerAbs Formalism.L2.SG.Pf.EnergyAbs
variable {k r : ℕ}
variable {z : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.L2.S.Pv.FolnerS
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (s : GH k r) : s ∈ Sg k r z ↔ cjB (aT k r) s ∈ Sg k r z := by
  have e := toM_cjB_aT (k := k) (r := r) 1 s
  rw [pow_one, pow_one] at e
  show s.toM ∈ Sset k r z ↔ (cjB (aT k r) s).toM ∈ Sset k r z
  rw [e, dS_conj_S_iff (by norm_num : (1 / 2 : ℝ) ≠ 0)]
end Formalism.L2.S.Pv.FolnerS
