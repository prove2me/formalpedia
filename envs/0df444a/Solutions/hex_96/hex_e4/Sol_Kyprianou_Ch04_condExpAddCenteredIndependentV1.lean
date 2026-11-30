-- Prove2me | solution 1 for Kyprianou.Ch04.condExpAddCenteredIndependentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T09:34:00.538261+00:00
-- url     : https://prove2.me/submissions/88d4880a-71a6-4aab-9403-50f1212d17dc

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory
set_option autoImplicit false
/-- A sum of a past-measurable integrable variable and an independent centred integrable increment has conditional expectation equal to the past variable. -/
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L G : MeasurableSpace Ω) (hL : L ≤ mΩ) (hG : G ≤ mΩ)
    (X Y Z : Ω → ℝ) (hX : StronglyMeasurable[G] X) (hY : StronglyMeasurable[L] Y)
    (hXi : Integrable X P) (hYi : Integrable Y P)
    (hmean : (∫ w, Y w ∂P) = 0) (hind : Indep L G P)
    (hZ : Z =ᵐ[P] X + Y) :
    P[Z | G] =ᵐ[P] X := by
  have hce := condExp_indep_eq hL hG hY hind
  have hz : P[Y | G] =ᵐ[P] (fun _ : Ω => (0 : ℝ)) := by
    rw [hmean] at hce
    exact hce
  have ha : P[Z | G] =ᵐ[P] P[X + Y | G] := condExp_congr_ae hZ
  refine ha.trans ((condExp_add hXi hYi G).trans ?_)
  rw [condExp_of_stronglyMeasurable hG hX hXi]
  filter_upwards [hz] with w hw
  change X w + P[Y | G] w = X w
  rw [hw,add_zero]
