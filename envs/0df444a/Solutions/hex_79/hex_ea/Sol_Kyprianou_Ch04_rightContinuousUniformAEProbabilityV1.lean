-- Prove2me | solution 1 for Kyprianou.Ch04.rightContinuousUniformAEProbabilityV1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T21:26:39.924171+00:00
-- url     : https://prove2.me/submissions/a0f87d97-dcea-4867-81d4-bd6d2df8fef2

import Mathlib
import Theorems.hex_57.hex_2a.Thm_Kyprianou_Ch04_rightContinuousCompactEnvelopeV1
import Theorems.hex_00.hex_b6.Thm_Kyprianou_Ch04_outerAEEventTailV1
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → NNReal → Ω → ℝ) (T : NNReal)
    (hM : ∀ n t, AEMeasurable (Y n t) P)
    (hR : ∀ n, ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => Y n s w) (Ici t) t)
    (hC : ∀ᵐ w ∂P, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ T, |Y n t w| < δ)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => (P {w | ∃ t ≤ T, δ ≤ |Y n t w|}).toReal) atTop (nhds 0) := by
  -- Measurable envelopes for each `Y n` from the compact-envelope donor.
  have henv : ∀ n, ∃ S : Ω → ℝ≥0∞, Measurable S ∧ ∀ᵐ w ∂P,
      (∀ t ≤ T, ENNReal.ofReal |Y n t w| ≤ S w) ∧
      (∀ d : ℝ, (∀ t ≤ T, |Y n t w| ≤ d) → S w ≤ ENNReal.ofReal d) :=
    fun n => Kyprianou.Ch04.rightContinuousCompactEnvelopeV1 P (Y n) T (hM n) (hR n)
  choose S hSmeas hSprop using henv
  refine Kyprianou.Ch04.outerAEEventTailV1 P
    (fun n => {w | ∃ t ≤ T, δ ≤ |Y n t w|})
    (fun n => {w | ENNReal.ofReal δ ≤ S n w}) ?_ ?_ ?_
  · -- The envelope superlevel sets are measurable.
    intro n
    exact hSmeas n measurableSet_Ici
  · -- On the envelope's good set, the bad event is inside the superlevel set.
    intro n
    filter_upwards [hSprop n] with w hw hwA
    obtain ⟨t, htT, htδ⟩ := hwA
    exact le_trans (ENNReal.ofReal_le_ofReal htδ) (hw.1 t htT)
  · -- Almost every sample eventually leaves every superlevel set:
    -- combine the a.e. uniform convergence with all envelope properties at once.
    have hall : ∀ᵐ w ∂P, ∀ n,
        (∀ t ≤ T, ENNReal.ofReal |Y n t w| ≤ S n w) ∧
        (∀ d : ℝ, (∀ t ≤ T, |Y n t w| ≤ d) → S n w ≤ ENNReal.ofReal d) := by
      rw [ae_all_iff]
      exact hSprop
    filter_upwards [hC, hall] with w hwC hwS
    obtain ⟨N, hN⟩ := hwC (δ / 2) (by linarith)
    refine ⟨N, fun n hn hbad => ?_⟩
    have hle : S n w ≤ ENNReal.ofReal (δ / 2) :=
      (hwS n).2 (δ / 2) (fun t ht => le_of_lt (hN n hn t ht))
    have hlt : ENNReal.ofReal (δ / 2) < ENNReal.ofReal δ :=
      (ENNReal.ofReal_lt_ofReal_iff hδ).2 (by linarith)
    exact not_lt_of_ge (le_trans hbad hle) hlt
