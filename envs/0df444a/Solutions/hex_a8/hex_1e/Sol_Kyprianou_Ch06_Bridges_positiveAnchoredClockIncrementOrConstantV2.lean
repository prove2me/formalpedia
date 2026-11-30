-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.positiveAnchoredClockIncrementOrConstantV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:33:07.233829+00:00
-- url     : https://prove2.me/submissions/018b8d5d-785c-4328-9326-7f92020b23c4

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- An almost surely increasing clock either remains at its initial value,
or has a strictly positive probability of a fixed positive anchored increment. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (L : NNReal → Omega → NNReal)
    (hm : ∀ᵐ w ∂P, Monotone (fun t => L t w)) :
    (∀ᵐ w ∂P, ∀ t, L t w = L 0 w) ∨
      ∃ u delta : NNReal, 0 < delta ∧
        0 < P {w | delta ≤ L u w - L 0 w} := by
  classical
  by_cases h : ∃ u delta : NNReal, 0 < delta ∧
      0 < P {w | delta ≤ L u w - L 0 w}
  · exact Or.inr h
  push_neg at h
  have hn (n : Nat) : P {w | L 0 w < L n w} = 0 := by
    have hsub : {w | L 0 w < L n w} ⊆
        ⋃ k : Nat, {w | (1 : NNReal) / (k+1) ≤ L n w - L 0 w} := by
      intro w hw
      have hp : 0 < L n w - L 0 w := tsub_pos_iff_lt.mpr hw
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hp
      exact mem_iUnion.mpr ⟨k, hk.le⟩
    apply measure_mono_null hsub
    apply measure_iUnion_null
    intro k
    exact le_antisymm (h n _ (by positivity)) bot_le
  have hae (n : Nat) : ∀ᵐ w ∂P, L n w ≤ L 0 w :=
    ae_iff.mpr (by simpa only [not_le] using hn n)
  have hall : ∀ᵐ w ∂P, ∀ n : Nat, L n w ≤ L 0 w :=
    ae_all_iff.mpr hae
  left
  filter_upwards [hm, hall] with w hmw hw
  intro t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact le_antisymm ((hmw hn).trans (hw n)) (hmw zero_le)
