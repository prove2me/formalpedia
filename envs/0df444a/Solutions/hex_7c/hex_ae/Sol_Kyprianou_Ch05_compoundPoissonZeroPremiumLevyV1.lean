-- Prove2me | solution 1 for Kyprianou.Ch05.compoundPoissonZeroPremiumLevyV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:33:08.284308+00:00
-- url     : https://prove2.me/submissions/5959c8dc-b3ea-4234-a3e2-5b8f2a8a63b3

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_aa.hex_46.Def_Kyprianou_Ch01_RiskQueueCore
import Theorems.hex_fe.hex_02.Thm_Kyprianou_Ch01_aggregateClaims_hasIndependentIncrements
import Theorems.hex_19.hex_96.Thm_Kyprianou_Ch01_riskSurplus_increment_stationary
import Theorems.hex_bb.hex_63.Thm_Kyprianou_Ch01_riskSurplus_isCadlag_ae
import Theorems.hex_40.hex_b5.Thm_Kyprianou_Ch01_compoundPoissonOfMeasurableSequences
import Theorems.hex_56.hex_34.Thm_Kyprianou_Ch06_levyProcessOfWeakGridIndependence
import Mathlib.Tactic.Abel
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Zero-premium risk surplus has independent and stationary increments and càdlàg paths. After normalising its initial value pointwise, it is a Lévy process. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (τ M : ℕ → Ω → ℝ) (r : ℝ≥0) (hr : 0 < r)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hd : IsCompoundPoissonDriver τ M r F Q)
    (h0 : ∀ᵐ w ∂Q, Kyprianou.Ch01.riskSurplus τ M 0 0 0 w = 0) :
    IsLevyProcess (fun t w => if t = 0 then 0 else
      Kyprianou.Ch01.riskSurplus τ M 0 0 t w) Q := by
  let X := Kyprianou.Ch01.riskSurplus τ M 0 0
  have hm (t : ℝ≥0) : Measurable (X t) := by
    have h := (Kyprianou.Ch01.compoundPoissonOfMeasurableSequences
      τ M hd.measurable_interarrival hd.measurable_mark).comp
        (measurable_id.prodMk (measurable_const (a := t)))
    have h' : Measurable (fun w : Ω => compoundPoisson 0 τ M (t : ℝ) w) := h
    change Measurable (fun w : Ω => 0 + 0 * (t : ℝ) - compoundPoisson 0 τ M (t : ℝ) w)
    simp only [zero_mul, add_zero, zero_sub]
    exact measurable_neg.comp h'
  have hl (s t : ℝ≥0) : Q.map (fun w => X (s + t) w - X s w) = Q.map (X t) := by
    simpa only [X, add_tsub_cancel_left] using
      Kyprianou.Ch01.riskSurplus_increment_stationary Q τ M r hr F hd 0 s (s + t)
        (le_add_of_nonneg_right zero_le)
  have hi : HasIndependentIncrements X Q := by
    intro n ts hts
    have h := (Kyprianou.Ch01.aggregateClaims_hasIndependentIncrements Q τ M r hr F hd) n ts hts
    have hn := h.comp (fun _ : Fin n => fun z : ℝ => -z) (fun _ => measurable_neg)
    convert hn using 1
    funext i w
    simp [X, ProbabilityTheory.increment, Kyprianou.Ch01.riskSurplus, sub_neg_eq_add]
    abel
  have hc := Kyprianou.Ch01.riskSurplus_isCadlag_ae Q τ M r F hd hr 0 0
  apply Kyprianou.Ch06.levyProcessOfWeakGridIndependence Q X hm h0 hl hi
  filter_upwards [hc] with w hw t
  exact ⟨(hw t).1, Or.inr (hw t).2⟩

