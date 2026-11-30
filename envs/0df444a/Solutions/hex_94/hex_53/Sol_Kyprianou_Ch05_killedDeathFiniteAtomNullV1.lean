-- Prove2me | solution 1 for Kyprianou.Ch05.killedDeathFiniteAtomNullV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:53:56.528914+00:00
-- url     : https://prove2.me/submissions/eed0573c-c5cb-44d0-83d6-3c7f518eadcb

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- The atom at a finite time plus strict survival there is bounded by survival at every smaller time. The exponential survival function is continuous, including its value one at time zero. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta) (t : NNReal) :
    P {w | death w = (t : WithTop NNReal)} = 0 := by
  let A : Set Omega := {w | death w = (t : WithTop NNReal)}
  let B : Set Omega := {w | (t : WithTop NNReal) < death w}
  have hB : MeasurableSet B := measurableSet_lt measurable_const hKilled.2.2.1
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro w hw hb
    change death w = (t : WithTop NNReal) at hw
    change (t : WithTop NNReal) < death w at hb
    rw [hw] at hb
    exact (lt_irrefl _) hb
  have he := measure_union hAB hB (μ := P)
  have hle : P A + P B ≤ P B := by
    rcases eq_or_lt_of_le (bot_le : (0 : NNReal) ≤ t) with ht | ht
    · have hb : P B = 1 := by
        change P {w | (t : WithTop NNReal) < death w} = 1
        rw [hKilled.2.2.2.2.1 t,← ht]
        simp
      rw [← he,hb,← measure_univ (μ := P)]
      exact measure_mono (subset_univ _)
    · letI : (nhdsWithin t (Iio t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
      have hlim : Tendsto (fun s : NNReal => ENNReal.ofReal (Real.exp (-eta*(s : ℝ))))
          (nhdsWithin t (Iio t)) (nhds (P B)) := by
        change Tendsto _ _ (nhds (P {w | (t : WithTop NNReal) < death w}))
        rw [hKilled.2.2.2.2.1 t]
        exact (ENNReal.continuous_ofReal.comp (show Continuous (fun s : NNReal =>
          Real.exp (-eta*(s : ℝ))) by fun_prop)).continuousAt.continuousWithinAt
      apply ge_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin (a := t) (s := Iio t)] with s hs
      rw [← he,← hKilled.2.2.2.2.1 s]
      apply measure_mono
      intro w hw
      change (s : WithTop NNReal) < death w
      rcases hw with ha | hb
      · change death w = (t : WithTop NNReal) at ha
        rw [ha]
        exact WithTop.coe_lt_coe.mpr hs
      · change (t : WithTop NNReal) < death w at hb
        exact (WithTop.coe_lt_coe.mpr hs).trans hb
  have hle' : P A + P B ≤ 0 + P B := by simpa using hle
  exact le_antisymm ((ENNReal.add_le_add_iff_right (measure_ne_top P B)).mp hle') bot_le

