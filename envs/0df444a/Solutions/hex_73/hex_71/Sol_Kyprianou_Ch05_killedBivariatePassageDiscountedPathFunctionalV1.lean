-- Prove2me | solution 1 for Kyprianou.Ch05.killedBivariatePassageDiscountedPathFunctionalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:45:16.758285+00:00
-- url     : https://prove2.me/submissions/9ba0aea4-00fd-4846-9077-d93acbf0ce99

import Theorems.hex_94.hex_27.Thm_Kyprianou_Ch05_independentRandomClockSurvivalGenericV1
import Theorems.hex_a9.hex_89.Thm_Kyprianou_Ch05_bivariateMarkedEventBorelV1
import Theorems.hex_18.hex_e9.Thm_Kyprianou_Ch05_bivariateKilledMarkedEventAtClockV1
import Theorems.hex_60.hex_29.Thm_Kyprianou_Ch05_monotoneMarkedCrossingSumExtraV1
import Theorems.hex_8c.hex_37.Thm_Kyprianou_Ch05_bivariateWholePathAEMeasurableV1
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Theorems.hex_09.hex_5a.Thm_Kyprianou_Ch05_monotonePassageClockBorelV1
import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.Order.LeftRightLim
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y Xleft Yleft : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal)
    (η d e : ℝ) (Pi : Measure (ℝ × ℝ))
    (h : IsKilledBivariateSubordinator P X Y death η d e Pi)
    (hLeftX : IsLeftLimitVersion P X Xleft) (hLeftY : IsLeftLimitVersion P Y Yleft)
    (x : ℝ) (hx : 0 < x) (T S B A : Set ℝ)
    (hT : MeasurableSet T) (hS : MeasurableSet S) (hB : MeasurableSet B) (hA : MeasurableSet A)
    (hBp : B ⊆ Icc (0 : ℝ) x) (hAp : A ⊆ Ioi (0 : ℝ)) :
    ∃ H : (NNReal → ℝ × ℝ) → ENNReal, Measurable H ∧
      P {w | PassageFinite Y death x w ∧
        (X (passageFiniteTime Y death x w) w-Xleft (passageFiniteTime Y death x w) w) ∈ T ∧
        Xleft (passageFiniteTime Y death x w) w ∈ S ∧
        x-Yleft (passageFiniteTime Y death x w) w ∈ B ∧
        Y (passageFiniteTime Y death x w) w-x ∈ A} =
        ∫⁻ f, H f ∂(P.map (fun w t => (X t w,Y t w))) ∧
      ∀ f g : NNReal → ℝ, Monotone f → Monotone g → g 0 = 0 →
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t, ContinuousWithinAt g (Ici t) t) →
        H (fun t => (f t,g t)) =
          ∑' t : NNReal, if 0 < t ∧ g t > x ∧ Function.leftLim g t ∈ Icc (0 : ℝ) x ∧
            g t-x ∈ A ∧ x-Function.leftLim g t ∈ B ∧
            f t-Function.leftLim f t ∈ T ∧ Function.leftLim f t ∈ S
          then ENNReal.ofReal (Real.exp (-η*(t : ℝ))) else 0 := by
  classical
  obtain ⟨u0,hu0,huEq⟩ := monotonePassageClockBorelV1 x hx
  let u : (NNReal → ℝ × ℝ) → ENNReal := fun w => u0 (fun t => (w t).2)
  have hu : Measurable u := hu0.comp (measurable_pi_lambda _ fun t =>
    measurable_snd.comp (measurable_pi_apply t))
  obtain ⟨C,hC,hCE⟩ := bivariateMarkedEventBorelV1 u hu x T S B A hT hS hB hA
  let H : (NNReal → ℝ × ℝ) → ENNReal := fun f =>
    if f ∈ C ∧ u f ≠ ⊤ then ENNReal.ofReal (Real.exp (-η*(u f).toReal)) else 0
  have hTop : MeasurableSet {f | u f ≠ ⊤} :=
    (measurableSet_singleton (⊤ : ENNReal)).compl.preimage hu
  have hH : Measurable H := Measurable.ite (hC.inter hTop)
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((ENNReal.measurable_toReal.comp hu).const_mul (-η)))) measurable_const
  refine ⟨H,hH,?_,?_⟩
  · let W : Ω → NNReal → ℝ × ℝ := fun w t => (X t w,Y t w)
    have hW : AEMeasurable W P := bivariateWholePathAEMeasurableV1 P X Y h.1.1 h.2.1.1
    have hh := h
    rcases hh with ⟨_,_,_,_,_,hd,_,hSurv,hIndep,_,_,_⟩
    have hev : {w | PassageFinite Y death x w ∧
        X (passageFiniteTime Y death x w) w-Xleft (passageFiniteTime Y death x w) w ∈ T ∧
        Xleft (passageFiniteTime Y death x w) w ∈ S ∧
        x-Yleft (passageFiniteTime Y death x w) w ∈ B ∧
        Y (passageFiniteTime Y death x w) w-x ∈ A} =ᵐ[P]
      {w | W w ∈ C ∧ u (W w) < (death w : ENNReal)} := by
      filter_upwards [h.1.2,h.2.1.2,h.1.1.cadlag_ae,h.2.1.1.cadlag_ae,hLeftX,hLeftY] with w hm hn hc hd' hl hk
      let f := fun t => X t w
      let g := fun t => Y t w
      have h0 : g 0 = 0 := congrFun h.2.1.1.start_zero w
      have hclock := strictKilledClockFromUnkilledV1 Y death x w (u (W w)) (huEq g hn h0)
      have hLX (t : NNReal) (ht : 0 < t) : Xleft t w = Function.leftLim f t := by
        letI : (nhdsWithin t (Iio t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
        exact (leftLim_eq_of_tendsto (hl t ht)).symm
      have hLY (t : NNReal) (ht : 0 < t) : Yleft t w = Function.leftLim g t := by
        letI : (nhdsWithin t (Iio t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
        exact (leftLim_eq_of_tendsto (hk t ht)).symm
      have he := bivariateKilledMarkedEventAtClockV1 X Y Xleft Yleft death x hx w T S B A hBp hAp h0
        (u (W w)) hclock hLX hLY
      have hCE' := hCE f g hm hn (fun t => (hc t).1) (fun t => (hd' t).1)
      exact propext (he.trans (and_congr hCE'.symm Iff.rfl))
    rw [measure_congr hev]
    exact independentRandomClockSurvivalGenericV1 P W hW death hd hIndep η hSurv u hu C hC
  · intro f g hf hg hz hfr hgr
    let W : NNReal → ℝ × ℝ := fun t => (f t,g t)
    have he := hCE f g hf hg hfr hgr
    have hsum := monotoneMarkedCrossingSumExtraV1 g hg x η A B
      (fun t => f t-Function.leftLim f t ∈ T ∧ Function.leftLim f t ∈ S)
      (u W) (huEq g hg hz)
    change H W = _
    unfold H
    rw [show (W ∈ C) = (0 < (u W).toNNReal ∧ g (u W).toNNReal > x ∧
      Function.leftLim g (u W).toNNReal ∈ Icc (0 : ℝ) x ∧
      g (u W).toNNReal-x ∈ A ∧ x-Function.leftLim g (u W).toNNReal ∈ B ∧
      f (u W).toNNReal-Function.leftLim f (u W).toNNReal ∈ T ∧
      Function.leftLim f (u W).toNNReal ∈ S) from propext he]
    simp only [and_assoc] at hsum ⊢
    refine hsum.trans ?_
    apply tsum_congr
    intro t
    split_ifs <;> rfl
