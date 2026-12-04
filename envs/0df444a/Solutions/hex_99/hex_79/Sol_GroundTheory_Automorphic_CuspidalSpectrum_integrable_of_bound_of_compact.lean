-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.integrable_of_bound_of_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:11:56.036079+00:00
-- url     : https://prove2.me/submissions/013e646b-3eea-4e1a-82c6-39a80077deb2

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {m : Measure X} [IsFiniteMeasureOnCompacts m] {f : X → ℂ}
    (hf : AEStronglyMeasurable f m) {C : Set X} (hC : IsCompact C) (M : ℝ) (hM : ∀ x ∈ C, ‖f x‖ ≤ M)
    (h0 : ∀ x ∉ C, f x = 0) : Integrable f m := by
  have hon : IntegrableOn f C m :=
    Measure.integrableOn_of_bounded hC.measure_lt_top.ne hf
      (ae_restrict_of_forall_mem hC.isClosed.measurableSet hM)
  exact hon.integrable_of_forall_notMem_eq_zero h0
end GroundTheory.Automorphic.CuspidalSpectrum
