-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledJumpLandingNullAlmostEveryBarrierV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:33:33.951418+00:00
-- url     : https://prove2.me/submissions/55c20b41-e0c5-4deb-9b85-4f4ded9fbf39

import Theorems.hex_e3.hex_59.Thm_Kyprianou_Ch05_unkilledFinitePassageUnscaledPairAEV1
import Theorems.hex_0e.hex_52.Thm_Kyprianou_Ch05_creepingRationalPassageCoverV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Jump landings at a strict-passage barrier have zero probability at almost every positive barrier. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (hfin : ∀ x : Real, 0 < x → ∀ᵐ w ∂P, PassageFinite Y death x w) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : Real)),
      P {w : Omega | PassageFinite Y death x w ∧
        passageOvershoot Y death x w = 0 ∧
        0 < passageUndershoot Y Yleft death x w} = 0 := by
  classical
  let g : ℚ → Omega → Real := fun r w => if 0 < (r : Real) then
    passageOvershoot Y death (r : Real) w+(r : Real) else 0
  have hg (r : ℚ) : AEMeasurable (g r) P := by
    by_cases hr : 0 < (r : Real)
    · simp only [g,if_pos hr]
      exact (unkilledFinitePassageUnscaledPairAEV1 P Y Yleft death hKilled hLeft
        _ hr (hfin _ hr)).fst.add_const _
    · simp only [g,if_neg hr]
      exact aemeasurable_const
  let S : Set Real := ⋃ r : ℚ, {x : Real | 0 < P {w : Omega | g r w = x}}
  have hS : S.Countable := countable_iUnion fun r =>
    Measure.countable_meas_level_set_pos₀ (hg r).nullMeasurable
  have hA : ∀ᵐ x ∂volume.restrict (Ioi (0 : Real)), x ∉ S := by
    rw [ae_iff]
    simpa only [not_not, setOf_mem_eq] using hS.measure_zero (volume.restrict (Ioi (0 : Real)))
  filter_upwards [hA,ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hxS hx
  have hz (r : ℚ) : P {w : Omega | g r w = x} = 0 := by
    apply le_antisymm _ bot_le
    exact le_of_not_gt fun hp => hxS (mem_iUnion.mpr ⟨r,hp⟩)
  have hU : P (⋃ r : ℚ, {w : Omega | g r w = x}) = 0 :=
    measure_iUnion_null_iff.mpr hz
  have hC := creepingRationalPassageCoverV1 P Y Yleft death 0 hKilled hLeft x hx
  have hs : {w : Omega | PassageFinite Y death x w ∧
      passageOvershoot Y death x w = 0 ∧
      0 < passageUndershoot Y Yleft death x w} ≤ᵐ[P] (⋃ r : ℚ, {w | g r w = x}) := by
    filter_upwards [hC] with w hw h
    obtain ⟨r,hr,hrx,hf,ho,hm,hu⟩ := hw h.1 h.2.1 h.2.2
    refine mem_iUnion.mpr ⟨r,?_⟩
    change g r w = x
    have he : passageOvershoot Y death (r : Real) w = x-(r : Real) := hm
    simp only [g,if_pos hr,he,sub_add_cancel]
  exact le_antisymm ((measure_mono_ae hs).trans_eq hU) bot_le
