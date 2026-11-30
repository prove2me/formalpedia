-- Prove2me | solution 1 for Kyprianou.Ch05.uniformSplitTriangleFubiniFiniteV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:04:08.845952+00:00
-- url     : https://prove2.me/submissions/6307b46b-c9d9-47cc-8ac5-8f7d8924fa67

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Fubini over the finite triangle. -/
theorem solution
    (Pi : Measure Real) [SigmaFinite Pi]
    (hMass : (Pi.prod volume) {p : Real × Real | 0 ≤ p.2 ∧ p.2 < p.1} < ⊤)
    (f : Real × Real → Real) (hf : IsBoundedContinuousTest f) :
    (∫ y in Ici (0 : Real), ∫ v in Ioi y, f (v-y,y) ∂Pi ∂volume) =
      ∫ v, ∫ y in Ico (0 : Real) v, f (v-y,y) ∂volume ∂Pi := by
  classical
  let S : Set (Real × Real) := {p | 0 ≤ p.2 ∧ p.2 < p.1}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  let F : Real × Real → Real := fun p => f (p.1-p.2,p.2)
  have hfC : Continuous f := hf.1
  have hF : Continuous F := by fun_prop
  obtain ⟨M,hM,hb⟩ := hf.2
  have hmass : (Pi.prod volume) S < ⊤ := hMass
  have hi : Integrable (S.indicator F) (Pi.prod volume) := by
    apply IntegrableOn.integrable_indicator _ hS
    apply (integrableOn_const (C := M) hmass.ne).mono' hF.aestronglyMeasurable
    exact Eventually.of_forall fun p => by
      simpa [F, Real.norm_eq_abs] using hb (p.1-p.2,p.2)
  have hsec (v : Real) :
      (fun y => S.indicator F (v,y)) = (Ico 0 v).indicator (fun y => f (v-y,y)) := by
    rfl
  have hsec' (y : Real) :
      (fun v => S.indicator F (v,y)) =
        if 0 ≤ y then (Ioi y).indicator (fun v => f (v-y,y)) else 0 := by
    funext v
    by_cases hy : 0 ≤ y <;> simp [S,F,hy,indicator_apply]
  calc
    _ = ∫ y, ∫ v, S.indicator F (v,y) ∂Pi ∂volume := by
      rw [← integral_indicator measurableSet_Ici]
      apply integral_congr_ae
      filter_upwards with y
      rw [hsec']
      by_cases hy : 0 ≤ y
      · simp [hy, indicator_apply, integral_indicator measurableSet_Ioi]
      · simp [hy, indicator_apply]
    _ = ∫ p, S.indicator F p ∂(Pi.prod volume) :=
      (integral_prod_symm _ hi).symm
    _ = _ := by
      rw [integral_prod _ hi]
      apply integral_congr_ae
      filter_upwards with v
      rw [hsec, integral_indicator measurableSet_Ico]
