-- Prove2me | solution 1 for Kyprianou.Ch05.aeExistsOfMeasureRealLowerBoundOneV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:42:19.950421+00:00
-- url     : https://prove2.me/submissions/2ee54ca5-adc3-4cca-9c4a-b097efdf922f

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (A : ℕ → Set Omega)
    (hA : ∀ n, MeasurableSet (A n)) (c : ℕ → ℝ)
    (hc : Tendsto c atTop (nhds 1))
    (hb : ∀ n, c n ≤ (P (A n)).toReal) :
    ∀ᵐ w ∂P, ∃ n, w ∈ A n  := by
  let S := ⋃ n, A n
  have hS : MeasurableSet S := MeasurableSet.iUnion hA
  have hle (n : ℕ) : c n ≤ (P S).toReal :=
    (hb n).trans (ENNReal.toReal_mono (measure_ne_top P S)
      (measure_mono (subset_iUnion A n)))
  have h1 : 1 ≤ (P S).toReal := le_of_tendsto hc (Eventually.of_forall hle)
  have h2 : (P S).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤)
      (show P S ≤ 1 from (measure_mono (subset_univ S)).trans_eq measure_univ)
  have he : P S = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P S), le_antisymm h2 h1,
      ENNReal.ofReal_one]
  have hn : P Sᶜ = 0 := by
    rw [measure_compl hS (measure_ne_top P S),he,measure_univ,tsub_self]
  have ha : ∀ᵐ w ∂P, w ∈ S := by
    rw [ae_iff]
    exact hn
  filter_upwards [ha] with w hw
  exact mem_iUnion.mp hw
