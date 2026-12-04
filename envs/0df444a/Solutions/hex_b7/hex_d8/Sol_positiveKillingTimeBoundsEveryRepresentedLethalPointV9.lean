-- Prove2me | solution 1 for positiveKillingTimeBoundsEveryRepresentedLethalPointV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T12:11:43.400471+00:00
-- url     : https://prove2.me/submissions/9005b1b1-1350-4a68-8fd7-73aab32330cd

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {W : Type} [MeasurableSpace W] (R : Measure W) [IsProbabilityMeasure R]
    (N : W → Measure (NNReal × ExcursionMarkV2)) (T : W → WithTop NNReal)
    (hT : Measurable T) (I : Set ExcursionMarkV2) (hI : MeasurableSet I)
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal, (t : WithTop NNReal) < l →
       ∃ k, t ≤ v k ∧ (v k : WithTop NNReal) < l)
    (hz : R {w | ((0:NNReal):WithTop NNReal) < T w} = 1)
    (hc : ∀ᵐ w ∂ R, ∀ k, (v k : WithTop NNReal) < T w → N w (Ioc 0 (v k) ×ˢ I) = 0) :
    ∀ᵐ w ∂ R, ((0:NNReal):WithTop NNReal) < T w ∧ ∀ A : Set (NNReal × ExcursionMarkV2),
      (∀ a ∈ A, 0 < a.1) → N w = Measure.sum (fun a : A => Measure.dirac a.val) →
        ∀ a ∈ A, a.2 ∈ I → T w ≤ (a.1 : WithTop NNReal) := by
  have hpos : ∀ᵐ w ∂ R, ((0:NNReal):WithTop NNReal) < T w :=
    (mem_ae_iff_prob_eq_one (hT measurableSet_Ioi)).mpr hz
  filter_upwards [hc,hpos] with w hw h0
  refine ⟨h0,fun A hp hN a ha haI => ?_⟩
  by_contra! h
  obtain ⟨k,hak,hkT⟩ := hv a.1 (T w) h
  have rz := hw k hkT
  have hU : MeasurableSet (Ioc 0 (v k) ×ˢ I) := measurableSet_Ioc.prod hI
  rw [hN,Measure.sum_apply _ hU,ENNReal.tsum_eq_zero] at rz
  have e := rz (⟨a,ha⟩ : A)
  have hm : a ∈ Ioc 0 (v k) ×ˢ I := ⟨⟨hp a ha,hak⟩,haI⟩
  rw [Measure.dirac_apply' _ hU, Set.indicator_of_mem hm] at e
  exact one_ne_zero e
