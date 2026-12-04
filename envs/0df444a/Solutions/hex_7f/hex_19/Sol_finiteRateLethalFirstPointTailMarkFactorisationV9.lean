-- Prove2me | solution 1 for finiteRateLethalFirstPointTailMarkFactorisationV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:52:35.93894+00:00
-- url     : https://prove2.me/submissions/e09ed758-f2ac-4e9e-b845-ee7e2f151e81

import Theorems.hex_c7.hex_e3.Thm_Kyprianou_Ch06_markedPoissonPositiveRateFirstMarkIndependence
import Theorems.hex_18.hex_48.Thm_Kyprianou_Ch06_markedPoissonFirstArrivalSurvivalAndRestriction
open MeasureTheory Set Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsFiniteMeasure ν]
    (C : Ω → NNReal → Set E → Nat) (σ : Ω → WithTop NNReal) (J : Ω → Option E)
    (hPPP : IsMarkedPoissonPointProcess P ν C)
    (hσ : ∀ w, σ w = sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
       {t : NNReal | 0 < t ∧ 0 < C w t univ}))
    (hJ : ∀ᵐ w ∂P, (σ w = ⊤ → J w = none) ∧
      (σ w ≠ ⊤ → ∃ e : E, J w = some e ∧ 0 < C w ((σ w).untopD 0) {e}))
    (hp : 0 < ν univ) :
    ∀ t : NNReal, ∀ B : Set E, MeasurableSet B →
      P {w | (t : WithTop NNReal) < σ w ∧ J w ∈ Option.some '' B} =
        ENNReal.ofReal (Real.exp (-(ν univ).toReal * (t:ℝ))) * (ν B / ν univ) := by
  let L (w : Ω) := sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
       {t : NNReal | 0 < t ∧ 0 < C w t univ})
  have eqL : L = σ := funext fun w => (hσ w).symm
  have hw : ∀ᵐ w ∂P, (L w = ⊤ → J w = none) ∧
      (L w ≠ ⊤ → ∃ x : E, J w = some x ∧ x ∈ univ ∧ 0 < C w ((L w).untopD 0) {x}) := by
    rw [eqL]
    simpa using hJ
  have hi := markedPoissonPositiveRateFirstMarkIndependence P ν C univ J hPPP
    MeasurableSet.univ (measure_lt_top _ _) hw hp
  have hs := (markedPoissonFirstArrivalSurvivalAndRestriction P ν C univ J hPPP
    MeasurableSet.univ (measure_lt_top _ _) hw).1
  intro t B hB
  have h1 := hi 0 Fin.elim0 Fin.elim0 Fin.elim0 t B (fun i => i.elim0) hB
  have h2 := hs t
  change P {w | (t:WithTop NNReal) < L w} = _ at h2
  rw [eqL] at h2
  change P {w | J w ∈ Option.some '' B ∧ (t:WithTop NNReal) < L w ∧ _} =
    _ * P {w | (t:WithTop NNReal) < L w ∧ _} at h1
  simp only [eqL,Fin.forall_fin_zero,and_true,true_and,inter_univ,h2] at h1
  have event : {w | (t:WithTop NNReal) < σ w ∧ J w ∈ Option.some '' B} =
      {w | J w ∈ Option.some '' B ∧ (t:WithTop NNReal) < σ w} := by ext w; exact and_comm
  rw [event,h1,mul_comm (ν B / ν univ)]
  simp only [neg_mul]
