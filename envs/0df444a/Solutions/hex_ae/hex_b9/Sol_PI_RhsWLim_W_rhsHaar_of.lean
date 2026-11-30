-- Prove2me | solution 1 for PI.RhsWLim.W.rhsHaar_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T05:19:17.455223+00:00
-- url     : https://prove2.me/submissions/374b3f9e-667e-42cf-b1b6-8d865806a9d7

import Mathlib
import Definitions.hex_ae.hex_dc.Def_Formalism_PeriodIntegrals_RhsWLim
import Definitions.hex_1c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_VolumeLieE
import Definitions.hex_6c.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_MBaseMem
import Definitions.hex_6b.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_TBallMeas
import Definitions.hex_b4.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_HaarUniq
import Definitions.hex_f9.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_RhsHaar
import Theorems.hex_fb.hex_77.Thm_PI_RhsWLim_W_ZetaZeros_meas_chartF
import Theorems.hex_88.hex_d1.Thm_PI_RhsWLim_W_ZetaZeros_mem_chart
import Theorems.hex_98.hex_b8.Thm_PI_RhsWLim_W_ZetaZeros_src_null
import Theorems.hex_4e.hex_5a.Thm_PI_RhsWLim_W_ZetaZeros_repr
import Theorems.hex_1d.hex_94.Thm_PI_RhsWLim_W_ZetaZeros_nu_sigmaFinite
import Theorems.hex_63.hex_05.Thm_PI_RhsWLim_W_ZetaZeros_nu_ne_zero
import Theorems.hex_aa.hex_77.Thm_PI_RhsWLim_W_ZetaZeros_nu_inv
import Theorems.hex_56.hex_b6.Thm_PI_RhsWLim_W_ZetaZeros_nu_ball
import Theorems.hex_4a.hex_ea.Thm_PI_RhsWLim_W_HU_amb_closed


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
open scoped ENNReal
open PI PI.RhsWLim PI.RhsWLim.W
open PI.RhsWLim
open ZetaZeros
namespace PI.RhsWLim.W
theorem _root_.solution (hInv : RhsWInv) : RhsHaar := by
  intro k r z z' μW μW' a a' μsec hD
  have := hD.haarW.1
  have := hD.haarW'.1
  refine ⟨nuR k r z z' μW μW' μsec, ⟨nu_sigmaFinite hD, nu_ne_zero hD, ?_, fun s hs => nu_inv hInv hD s hs⟩,
    nu_ball hD, fun φ hφ => repr hD φ hφ⟩
  rw [nuR, Measure.map_apply (meas_chartF hD.sec) (s := {x : Mt k r | Matrix.of x ∉ UWb k r})
    HU.amb_closed.isOpen_compl.measurableSet]
  exact measure_mono_null (fun q hq hg => hq (mem_chart hD hg)) (src_null hD)
end PI.RhsWLim.W
