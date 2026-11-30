-- Prove2me | solution 1 for GlobalTheory.GaugeKExists.gaugeK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:02:57.752263+00:00
-- url     : https://prove2.me/submissions/ae2f9af6-e53c-42b9-b441-546ce361c0ca

import Mathlib
import Definitions.hex_c6.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushCut
import Definitions.hex_7c.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVolMt
import Definitions.hex_1c.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabiliserUnitaryGroupHasGaugeMeasure
import Theorems.hex_e4.hex_4e.Thm_Formalism_L2_SG_Pf_GV_gauge_measure_is_gauge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GaugeKExists
namespace GlobalTheory.GaugeKExists
theorem _root_.solution : PI.RhsWLim.W.GaugeK := by
  intro k r _
  exact ⟨Formalism.L2.SG.Pf.GV.nu0 k r, Formalism.L2.SG.Pf.GV.gauge_measure_is_gauge⟩
end GlobalTheory.GaugeKExists
