-- Prove2me | solution 1 for PI.RhsWLim.W.GE.lie_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T10:46:19.428457+00:00
-- url     : https://prove2.me/submissions/2551c821-15ff-4293-a571-a9a9816d2415

import Mathlib
import Definitions.hex_ae.hex_dc.Def_Formalism_PeriodIntegrals_RhsWLim
import Definitions.hex_1c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_VolumeLieE
import Definitions.hex_6c.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_MBaseMem
import Definitions.hex_6b.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_TBallMeas
import Definitions.hex_b4.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_HaarUniq
import Definitions.hex_3d.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_ChartLim
import Definitions.hex_2c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_GaugeExists
import Theorems.hex_16.hex_79.Thm_PI_RhsWLim_W_GE_dg_mem
import Theorems.hex_42.hex_59.Thm_PI_RhsWLim_W_GE_exp_dV
import Theorems.hex_be.hex_cd.Thm_PI_RhsWLim_W_GE_unit_exp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal NNReal
open PI PI.RhsWLim PI.RhsWLim.W
open PI.RhsWLim
open PI.RhsWLim.W.GE
variable {k r : ℕ}
namespace PI.RhsWLim.W.GE
theorem _root_.solution : Nontrivial (lieE (UWb k r)) := by
  rw [Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]
  refine ⟨(WithLp.equiv 2 _).symm (realifyFun (diagonal (dV k r))), Submodule.subset_span
    ⟨diagonal (dV k r), (show diagonal (dV k r) ∈ lieOf (UWb k r) from fun t => by
      rw [exp_dV]
      exact dg_mem _ (unit_exp t)), rfl⟩, ?_⟩
  intro h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool) =>
    x (p0 k r, p0 k r, true)) h
  simp [realifyFun, dV] at h1
end PI.RhsWLim.W.GE
