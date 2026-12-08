-- Prove2me | solution 1 for Noba2018.Periodic.observation_increment_weighted_mean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:45:20.441254+00:00
-- url     : https://prove2.me/submissions/0768bc8d-c60d-4bf5-9574-fdb51c2d2d29

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_42.hex_ca.Thm_ProbabilityTheory_leanlevy_lintegral_id_poissonMeasure
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- Mean of a future observation-count increment weighted by nonnegative past information.
This is the predictable compensation calculation on a generating time interval. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (s t : ℝ≥0) (hst : s ≤ t) (w : Ω → ℝ≥0∞) (hw : Measurable[𝓕 s] w) :
    (∫⁻ ω, (↑(count T t ω - count T s ω) : ℝ≥0∞) * w ω ∂P) =
      (↑(Real.toNNReal r * (t-s)) : ℝ≥0∞) * ∫⁻ ω, w ω ∂P := by
  obtain ⟨_,_,_,hPclock,hN,_,hF⟩ := hT
  let j := fun ω => (L.X t ω-L.X s ω, count T t ω-count T s ω)
  let k := fun ω => count T t ω-count T s ω
  have hmK : Measurable k := hN.measurable.sub hN.measurable
  have hmJ : Measurable j :=
    (L.adapted.measurable.sub L.adapted.measurable).prodMk hmK
  have hJ : MeasurableSpace.comap j inferInstance ≤ mΩ :=
    measurable_iff_comap_le.1 hmJ
  have hCast : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := measurable_of_countable _
  have hJK : Measurable[MeasurableSpace.comap j inferInstance]
      (fun ω => (k ω : ℝ≥0∞)) :=
    (hCast.comp measurable_snd).comp (Measurable.of_comap_le le_rfl)
  have hLaw : P.map k = poissonMeasure (Real.toNNReal r * (t-s)) := by
    simpa [k, add_tsub_cancel_of_le hst] using hPclock.increment_poisson s (t-s)
  have hK : (∫⁻ ω, (k ω : ℝ≥0∞) ∂P) = ↑(Real.toNNReal r * (t-s)) := by
    rw [← lintegral_map hCast hmK, hLaw]
    exact leanlevy_lintegral_id_poissonMeasure _
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      hJ (𝓕.le _) (hF s t hst) hJK hw, hK]


