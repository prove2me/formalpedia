-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.leftContinuityIffGridDifferenceV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:17:40.074866+00:00
-- url     : https://prove2.me/submissions/9ed48c00-60d2-43ba-ace5-3823471950b8

import Theorems.hex_33.hex_20.Thm_Kyprianou_Ch06_Bridges_strictGridHorizonLimitV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The left and right grid samples around a positive time converge to the
two one-sided path values. A vanishing sampled difference forces continuity
from the left. -/
theorem solution (f : NNReal → Real) (t : NNReal) (ht : 0 < t)
    (d : Nat → NNReal) (hd : ∀ n, 0 < d n) (hdl : Tendsto d atTop (𝓝 0))
    (hr : ContinuousWithinAt f (Ici t) t)
    (hl : ∃ y : Real, Tendsto f (𝓝[Iio t] t) (𝓝 y)) :
    let k := fun n => Nat.ceil ((t : Real)/(d n : Real))
    let a := fun n => ((k n-1 : Nat) : NNReal)*d n
    let b := fun n => (k n : NNReal)*d n
    (ContinuousWithinAt f (Iio t) t ↔
      Tendsto (fun n => f (a n)-f (b n)) atTop (𝓝 0)) := by
  dsimp only
  let k := fun n => Nat.ceil ((t : Real)/(d n : Real))
  let a := fun n => ((k n-1 : Nat) : NNReal)*d n
  let b := fun n => (k n : NNReal)*d n
  have ha : Tendsto a atTop (𝓝[Iio t] t) :=
    (Bridges.strictGridHorizonLimitV2 d hd hdl t ht).2
  have hb0 (n : Nat) : t ≤ b n := by
    apply NNReal.coe_le_coe.mp
    exact (div_le_iff₀ (by exact_mod_cast hd n)).mp
      (Nat.le_ceil ((t : Real)/(d n : Real)))
  have hb1 (n : Nat) : b n ≤ t+d n := by
    apply NNReal.coe_le_coe.mp
    have hdiv : 0 ≤ (t : Real)/(d n : Real) :=
      div_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hdiv)
      (show 0 < (d n : Real) from by exact_mod_cast hd n)
    rw [add_mul,div_mul_cancel₀ _ (by exact_mod_cast (hd n).ne'),one_mul] at h
    exact h.le
  have hupper : Tendsto (fun n => t+d n) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.add hdl
  have hb : Tendsto b atTop (𝓝[Ici t] t) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hb0 hb1,
       Eventually.of_forall hb0⟩
  have hright := hr.tendsto.comp hb
  constructor
  · intro h
    change Tendsto (fun n => f (a n)-f (b n)) atTop (𝓝 0)
    have hh := (h.tendsto.comp ha).sub hright
    change Tendsto (fun n => f (a n)-f (b n)) atTop (𝓝 (f t-f t)) at hh
    rwa [sub_self] at hh
  · intro h
    obtain ⟨y,hy⟩ := hl
    have hdiff := (hy.comp ha).sub hright
    have heq : y-f t = 0 := tendsto_nhds_unique hdiff h
    rw [sub_eq_zero.mp heq] at hy
    exact hy
