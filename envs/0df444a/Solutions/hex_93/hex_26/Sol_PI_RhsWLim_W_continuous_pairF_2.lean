-- Prove2me | solution 2 for PI.RhsWLim.W.continuous_pairF
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:34:03.993942+00:00
-- url     : https://prove2.me/submissions/83677391-f174-473b-8b8b-37692b9c484f

import Mathlib
import Definitions.hex_ae.hex_dc.Def_Formalism_PeriodIntegrals_RhsWLim
import Definitions.hex_1c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_VolumeLieE
import Definitions.hex_b4.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_HaarUniq
import Definitions.hex_d1.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_ConstCut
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
open scoped ENNReal
open PI PI.RhsWLim PI.RhsWLim.W
open PI.RhsWLim
theorem solution (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) : Continuous (pairF k r z z') := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold pairF; first | fun_prop | continuity | measurability | simp_all | aesop)
