-- Prove2me | solution 1 for Kyprianou.Ch05.killedSubordinatorProductLifetimeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T08:57:55.08432+00:00
-- url     : https://prove2.me/submissions/463f7275-e239-4c4a-93a3-f01b6221484f

import Theorems.hex_2a.hex_67.Thm_Kyprianou_Ch05_isLevyProcessLiftProductFstAEV1
import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (Y : NNReal → Omega → ℝ)
    (death : Omega → WithTop NNReal) (eta : ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (Q : Measure (WithTop NNReal)) [IsProbabilityMeasure Q]
    (alpha : ℝ) (ha : 0 < alpha)
    (hQ : ∀ t : NNReal, Q (Ioi (t : WithTop NNReal)) =
      ENNReal.ofReal (Real.exp (-alpha*(t : ℝ)))) :
    IsKilledSubordinator (P.prod Q) (fun t (p : Omega × WithTop NNReal) => Y t p.1)
      Prod.snd alpha  := by
  have hp : MeasurePreserving Prod.fst (P.prod Q) P := measurePreserving_fst
  have hq : MeasurePreserving Prod.snd (P.prod Q) Q := measurePreserving_snd
  have hmono : ∀ᵐ p ∂(P.prod Q), Monotone (fun t => Y t p.1) := by
    have hm : ∀ᵐ w ∂((P.prod Q).map Prod.fst), Monotone (fun t => Y t w) := by
      simpa only [hp.map_eq] using hKilled.1.2
    exact ae_of_ae_map measurable_fst.aemeasurable hm
  refine ⟨⟨isLevyProcessLiftProductFstAEV1 P Q Y hKilled.1.1,hmono⟩,
    ha.le,measurable_snd,?_,?_,?_⟩
  · intro h
    exact (ne_of_gt ha h).elim
  · intro t
    change (P.prod Q) (Prod.snd ⁻¹' Ioi (t : WithTop NNReal)) = _
    rw [← Measure.map_apply measurable_snd measurableSet_Ioi,hq.map_eq,hQ t]
  · have hW : AEMeasurable (fun w t => Y t w) P :=
      Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P Y hKilled.1.1.cadlag_ae
        (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1)
    exact (indepFun_prod₀ hW (aemeasurable_id : AEMeasurable id Q)).symm
