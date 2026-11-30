-- Prove2me | solution 1 for Kyprianou.Ch06.twoClockSurvivalIndependentOfOutsideCountVector
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:34:54.830132+00:00
-- url     : https://prove2.me/submissions/6cf6e293-cb91-455a-9ada-bba011d672a1

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.Independence.Basic
import Theorems.hex_28.hex_1b.Thm_Kyprianou_Ch06_twoClockSurvivalAeZeroCountsV1
import Theorems.hex_34.hex_ae.Thm_Kyprianou_Ch06_twoZeroCountsIndependentOfArbitraryOutsideCountVector
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (n : Measure E) (N : Omega → NNReal → Set E → Nat)
    (hPPP : Kyprianou.Ch06.IsMarkedPoissonPointProcess P n N)
    (A B D : Set E) (hA : MeasurableSet A) (hFA : n A < ⊤)
    (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hBD : Disjoint B D) (hFB : n B < ⊤) (hFD : n D < ⊤)
    (hBA : B ⊆ A) (hDA : D ⊆ A)
    (m : Nat) (times : Fin m → NNReal) (C : Fin m → Set E)
    (counts : Fin m → Nat)
    (hC : ∀ i, MeasurableSet (C i) ∧ C i ⊆ Aᶜ ∧ n (C i) < ⊤)
    (s t : NNReal) :
    let f : Omega → WithTop NNReal := fun omega =>
      sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
        {u : NNReal | 0 < u ∧ 0 < N omega u B})
    let g : Omega → WithTop NNReal := fun omega =>
      sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
        {u : NNReal | 0 < u ∧ 0 < N omega u D})
    let H : Set Omega := {omega | ∀ i, N omega (times i) (C i) = counts i}
    P {omega | (s : WithTop NNReal) < f omega ∧
      (t : WithTop NNReal) < g omega ∧ omega ∈ H} =
    P {omega | (s : WithTop NNReal) < f omega ∧
      (t : WithTop NNReal) < g omega} * P H := by
  dsimp only
  have he := Kyprianou.Ch06.twoClockSurvivalAeZeroCountsV1
    P n N hPPP B D hB hD hBD hFB hFD s t
  have ha : {w | (s : WithTop NNReal) <
      sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
        {u : NNReal | 0 < u ∧ 0 < N w u B}) ∧
      (t : WithTop NNReal) <
      sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
        {u : NNReal | 0 < u ∧ 0 < N w u D})} =ᵐ[P]
      {w | N w s B - N w 0 B = 0 ∧ N w t D - N w 0 D = 0} := by
    filter_upwards [he, hPPP.2.1] with w hw hzero
    change _ = (N w s B - N w 0 B = 0 ∧ N w t D - N w 0 D = 0)
    rw [hzero.1 B, hzero.1 D, Nat.sub_zero, Nat.sub_zero]
    exact hw
  have hb := ha.inter (Filter.EventuallyEq.rfl :
    {w | ∀ i, N w (times i) (C i) = counts i} =ᵐ[P]
    {w | ∀ i, N w (times i) (C i) = counts i})
  have hc := Kyprianou.Ch06.twoZeroCountsIndependentOfArbitraryOutsideCountVector
    P n N hPPP A B D hA hFA hB hD hBD hFB hFD hBA hDA m times C counts hC s t
  rw [measure_congr ha]
  calc
    _ = P {w | N w s B - N w 0 B = 0 ∧
        N w t D - N w 0 D = 0 ∧
        ∀ i, N w (times i) (C i) = counts i} := by
      simpa only [Set.inter_def, Set.mem_ofPred_eq, and_assoc] using measure_congr hb
    _ = _ := hc
