-- Prove2me | solution 1 for P2M_PI_AmpOrbQuot_exists_cover__3505ced495b3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:45:53.633129+00:00
-- url     : https://prove2.me/submissions/e0922cd8-abd3-4cb4-822b-2c5f6f48e379

import Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
import Definitions.hex_40.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfDet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure Topology Set
open scoped ENNReal
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
namespace PI.AmpOrbQuot
theorem _root_.solution : ∃ K : ℕ → Set (Mt k r), (∀ n, IsCompact (K n)) ∧ ∀ x, ∃ n, x ∈ interior (K n) := by
  refine ⟨fun n => Metric.closedBall 0 n, fun n => isCompact_closedBall 0 n, fun x => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (dist x 0)
  exact ⟨n, mem_interior.mpr ⟨Metric.ball 0 n, Metric.ball_subset_closedBall, Metric.isOpen_ball, hn⟩⟩
end PI.AmpOrbQuot
