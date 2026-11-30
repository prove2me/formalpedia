-- Prove2me | solution 1 for PI.AmpOrbQuot.measurable_Phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:11:37.892785+00:00
-- url     : https://prove2.me/submissions/e0e739aa-c942-4dc3-947c-ff1c814aec73

import Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
import Definitions.hex_40.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfDet
import Theorems.hex_cb.hex_61.Thm_PI_AmpOrbQuot_measurable_nInv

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
variable (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (μR : Measure (Mt k r)) (K : ℕ → Set (Mt k r))
namespace PI.AmpOrbQuot
theorem _root_.solution [SFinite μR] (hK : ∀ m, IsClosed (K m)) (m : ℕ) : Measurable (Phi g μR K m) := by
  have hs : MeasurableSet ((fun p : Mt k r × PairSp k r => nInv g p.1 p.2) ⁻¹' K m) :=
    measurable_nInv g (hK m).measurableSet
  first
    | exact measurable_measure_prodMk_right hs
    | exact measurable_measure_prod_mk_right hs
end PI.AmpOrbQuot
