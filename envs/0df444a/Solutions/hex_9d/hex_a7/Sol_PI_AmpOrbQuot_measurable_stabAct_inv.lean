-- Prove2me | solution 1 for PI.AmpOrbQuot.measurable_stabAct_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:54:52.263252+00:00
-- url     : https://prove2.me/submissions/7552c2ff-6bd1-4267-9abb-0dbfd2c85ae6

import Definitions.hex_fa.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfUh
import Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
import Theorems.hex_89.hex_22.Thm_PI_AmpOrbQuot_measurable_minv
import Theorems.hex_de.hex_3f.Thm_PI_AmpOrbQuot_measurable_stabAct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure Topology
open scoped ENNReal
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
namespace PI.AmpOrbQuot
theorem _root_.solution (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    Measurable (fun p : Mt k r × PairSp k r => stabAct g (Matrix.of p.1)⁻¹ p.2) := by
  have hf : Measurable (fun p : Mt k r × PairSp k r => (minv p.1, p.2)) := by
    first
      | exact (measurable_minv.comp measurable_fst).prodMk measurable_snd
      | exact (measurable_minv.comp measurable_fst).prod_mk measurable_snd
  exact (measurable_stabAct g).comp hf
end PI.AmpOrbQuot
