-- Prove2me | solution 1 for Kyprianou.Ch05.jointPassageMomentPartitionAlmostEveryBarrierV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:12:59.420117+00:00
-- url     : https://prove2.me/submissions/18aafee2-5fc6-483c-b7f7-e8999d3c783d

import Theorems.hex_b6.hex_58.Thm_Kyprianou_Ch05_jointPassageMomentPartitionAtLevelV1
import Theorems.hex_78.hex_37.Thm_Kyprianou_Ch05_unkilledJumpLandingNullAlmostEveryBarrierV1
import Theorems.hex_c3.hex_1e.Thm_Kyprianou_Ch05_unkilledFinitePassageBoundaryAEV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- For almost every positive barrier the full moment is the jump moment plus the discounted creeping probability. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (beta gamma : Real) (hb : 0 ≤ beta) (hg : 0 ≤ gamma)
    (hfin : ∀ x : Real, 0 < x → ∀ᵐ w ∂P, PassageFinite Y death x w) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : Real)),
      jointFirstPassageMoment P Y Yleft death beta gamma x false =
        jointFirstPassageMoment P Y Yleft death beta gamma x true +
          Real.exp (-beta*x)*creepingProbability P Y death x := by
  have hA := unkilledJumpLandingNullAlmostEveryBarrierV1 P Y Yleft death hKilled hLeft hfin
  filter_upwards [hA,ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hxA hx
  apply jointPassageMomentPartitionAtLevelV1 P Y Yleft death hKilled hLeft
    x beta gamma hx hb hg (hfin x hx)
  have hB := unkilledFinitePassageBoundaryAEV1 P Y Yleft death hKilled hLeft x hx
  have hn : ∀ᵐ w ∂P, ¬ (PassageFinite Y death x w ∧
      passageOvershoot Y death x w = 0 ∧ 0 < passageUndershoot Y Yleft death x w) := by
    rw [ae_iff]
    simpa only [not_not] using hxA
  filter_upwards [hn,hB,hfin x hx] with w hw hb hwf ho
  have hh : ¬ 0 < passageUndershoot Y Yleft death x w :=
    fun h => hw ⟨hwf,ho,h⟩
  have hu : 0 ≤ passageUndershoot Y Yleft death x w :=
    sub_nonneg.mpr (hb hwf).2.2.2
  have he : passageUndershoot Y Yleft death x w = 0 := le_antisymm (le_of_not_gt hh) hu
  unfold passageUndershoot at he
  rw [← sub_eq_zero.mp he]
