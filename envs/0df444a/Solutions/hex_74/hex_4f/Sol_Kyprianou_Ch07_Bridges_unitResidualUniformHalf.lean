-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.unitResidualUniformHalf
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:46:42.572168+00:00
-- url     : https://prove2.me/submissions/5e6e5878-3823-4319-b71d-33ac4b90076a


import Theorems.hex_9c.hex_c3.Thm_Kyprianou_Ch07_Bridges_unitOscillationBoundsCadlag
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    ∃ K : Real, 0 ≤ K ∧ ∀ a : Real, K ≤ a → ∀ t : NNReal, t ≤ 1 →
      (1/2 : ENNReal) ≤ P {w | |X 1 w - X t w| ≤ a} := by
  let M := Kyprianou.Ch07.maximalUnitIncrement X 0
  let S (n : Nat) : Set Omega := {w | M w ≤ (n : Real)}
  have hS : Monotone S := by
    intro n m hnm w hw
    change M w ≤ (n : Real) at hw
    change M w ≤ (m : Real)
    exact hw.trans (by exact_mod_cast hnm)
  have hU : (⋃ n : Nat, S n) = univ := by
    ext w
    simp only [mem_iUnion, mem_univ, iff_true]
    exact exists_nat_ge (M w)
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hS
  rw [hU, measure_univ] at hlim
  obtain ⟨N, hN⟩ : ∃ n : Nat, (1/2 : ENNReal) ≤ P (S n) := by
    by_contra! h
    have he : (1 : ENNReal) ≤ (1/2 : ENNReal) :=
      le_of_tendsto' hlim (fun n => (h n).le)
    norm_num at he
  refine ⟨(N : Real), Nat.cast_nonneg _, ?_⟩
  intro a ha t ht
  let B : Set Real := {z | |z| ≤ a}
  have hB : MeasurableSet B := measurableSet_le measurable_id.abs measurable_const
  have hl := hX.2.2.1 t (1-t)
  rw [add_tsub_cancel_of_le ht] at hl
  have he : P {w | |X 1 w - X t w| ≤ a} =
      P {w | |X (1-t) w| ≤ a} := by
    change P ((fun w => X 1 w - X t w) ⁻¹' B) = P (X (1-t) ⁻¹' B)
    have hmap := congrArg (fun mu : Measure Real => mu B) hl
    rw [Measure.map_apply (show Measurable (fun w => X 1 w - X t w) from
      (hX.1 1).sub (hX.1 t)) hB, Measure.map_apply (hX.1 (1-t)) hB] at hmap
    exact hmap
  rw [he]
  apply hN.trans
  apply measure_mono_ae
  filter_upwards [Kyprianou.Ch07.Bridges.unitOscillationBoundsCadlag P X hX, hX.2.1] with w hb h0
  intro hw
  have h := hb 0 (1-t) (by simp) (by simp)
  simp only [Nat.cast_zero, h0, sub_zero] at h
  exact h.trans (hw.trans ha)
