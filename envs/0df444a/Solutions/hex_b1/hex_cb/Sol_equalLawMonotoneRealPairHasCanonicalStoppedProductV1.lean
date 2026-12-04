-- Prove2me | solution 1 for equalLawMonotoneRealPairHasCanonicalStoppedProductV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T23:55:25.28359+00:00
-- url     : https://prove2.me/submissions/c598c17b-c1f8-4570-94ec-dd80b30944e8

import Theorems.hex_6f.hex_c1.Thm_independentLifetimeProductPreservesWholeStoppedLawV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.MeasureTheory.Measure.Prod

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
set_option autoImplicit false

private theorem sameRealPairLawCensorsToSameIndependentStoppedPathV1
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Y : NNReal → Ω → NNReal × NNReal)
    (R S : NNReal → Γ → ℝ)
    (E : Ω → WithTop NNReal) (hE : Measurable E)
    (hY : ∀ t, Measurable (Y t)) (hR : ∀ t, Measurable (R t)) (hS : ∀ t, Measurable (S t))
    (hInd : IndepFun E (fun w t => Y t w) P)
    (hLaw : P.map (fun w t => (((Y t w).1:ℝ),((Y t w).2:ℝ))) =
      Q.map (fun w t => (R t w,S t w))) :
    let mu := P.map E
    IsProbabilityMeasure mu ∧
    (∀ t : NNReal, mu (Ioi (t:WithTop NNReal)) = P {w | (t:WithTop NNReal) < E w}) ∧
    P.map (fun w (t : NNReal) => if (t:WithTop NNReal) < E w then
        (((Y t w).1:WithTop NNReal),((Y t w).2:WithTop NNReal)) else (⊤,⊤)) =
      (Q.prod mu).map (fun z (t : NNReal) => if (t:WithTop NNReal) < z.2 then
        (((R t z.1).toNNReal:WithTop NNReal),((S t z.1).toNNReal:WithTop NNReal))
        else (⊤,⊤)) := by
  dsimp only
  refine ⟨⟨by rw [Measure.map_apply hE MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩,
    fun t => Measure.map_apply hE measurableSet_Ioi,?_⟩
  let x (w : Ω) (t : NNReal) : ℝ × ℝ := (((Y t w).1:ℝ),((Y t w).2:ℝ))
  let y (w : Γ) (t : NNReal) : ℝ × ℝ := (R t w,S t w)
  let C (f : NNReal → NNReal × NNReal) (t : NNReal) : ℝ × ℝ := (((f t).1:ℝ),((f t).2:ℝ))
  have hCcast : Measurable (fun z : NNReal × NNReal => ((z.1:ℝ),(z.2:ℝ))) :=
    (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk
      (NNReal.continuous_coe.measurable.comp measurable_snd)
  have hC : Measurable C := measurable_pi_lambda _ (fun t => hCcast.comp (measurable_pi_apply t))
  have hx : Measurable x := hC.comp (measurable_pi_lambda _ hY)
  have hy : Measurable y := measurable_pi_lambda _ fun t => (hR t).prodMk (hS t)
  have hI : IndepFun E x P := hInd.comp measurable_id hC
  let stop (z : (NNReal → ℝ × ℝ) × WithTop NNReal) (t : NNReal) :
      WithTop NNReal × WithTop NNReal :=
    if (t:WithTop NNReal) < z.2 then
      ((((z.1 t).1).toNNReal:WithTop NNReal),(((z.1 t).2).toNNReal:WithTop NNReal))
      else (⊤,⊤)
  have hStop : Measurable stop := by
    apply measurable_pi_lambda
    intro t
    have hP : Measurable (fun z : (NNReal → ℝ × ℝ) × WithTop NNReal => z.1 t) :=
      (measurable_pi_apply t).comp measurable_fst
    have hN : Measurable (fun z : ℝ => (z.toNNReal:WithTop NNReal)) :=
      WithTop.measurable_coe.comp continuous_real_toNNReal.measurable
    exact Measurable.ite (measurable_snd measurableSet_Ioi)
      ((hN.comp hP.fst).prodMk (hN.comp hP.snd)) measurable_const
  have h := independentLifetimeProductPreservesWholeStoppedLawV1
    P Q x y E hx hy hE hI hLaw stop hStop
  simpa [stop,x,y] using h

private theorem stoppedMonotoneRightContinuousPathHasRightEnvelopeV1
    (f : NNReal → NNReal) (D : WithTop NNReal)
    (hm : Monotone f) (hr : ∀ t, ContinuousWithinAt f (Ici t) t) :
    let p (t : NNReal) : WithTop NNReal := if (t:WithTop NNReal) < D then f t else ⊤
    Monotone p ∧ (∀ s, p s = ⨅ r : NNReal, if s < r then p r else ⊤) := by
  classical
  dsimp only
  let p (t : NNReal) : WithTop NNReal := if (t:WithTop NNReal) < D then f t else ⊤
  have hp : Monotone p := by
    intro s t hst
    by_cases ht : (t:WithTop NNReal) < D
    · have hs := (WithTop.coe_le_coe.mpr hst).trans_lt ht
      simp only [p,if_pos ht,if_pos hs,WithTop.coe_le_coe]
      exact hm hst
    · have hTop : p t = ⊤ := if_neg ht
      rw [hTop]
      exact le_top
  have hc : Continuous (fun x : NNReal => (x:WithTop NNReal)) := WithTop.continuous_coe
  refine ⟨hp,?_⟩
  · intro s
    change p s = ⨅ r : NNReal, if s < r then p r else ⊤
    let A := ⨅ r : NNReal, if s < r then p r else ⊤
    apply le_antisymm
    · apply le_iInf
      intro r
      by_cases hsr : s < r
      · simpa only [if_pos hsr] using hp hsr.le
      · rw [if_neg hsr]; exact le_top
    · have ht : Tendsto p (𝓝[>] s) (𝓝 (p s)) := by
        by_cases hs : (s:WithTop NNReal) < D
        · have hCT : Tendsto (fun r : NNReal => (r:WithTop NNReal))
              (𝓝[>] s) (𝓝 (s:WithTop NNReal)) := (hc.tendsto s).mono_left nhdsWithin_le_nhds
          have hJ : ∀ᶠ r : NNReal in 𝓝[>] s, (r:WithTop NNReal) < D :=
            hCT (Iio_mem_nhds hs)
          have hR : Tendsto f (𝓝[>] s) (𝓝 (f s)) :=
            (hr s).mono (Ioi_subset_Ici_self)
          rw [show p s = (f s:WithTop NNReal) from if_pos hs]
          apply (hc.continuousAt.tendsto.comp hR).congr'
          filter_upwards [hJ] with r h
          change (f r:WithTop NNReal) = p r
          exact (if_pos h).symm
        · have hJ : ∀ᶠ r in 𝓝[>] s, p r = p s := by
            filter_upwards [self_mem_nhdsWithin] with r hr
            have h := (not_lt.mp hs).trans (WithTop.coe_le_coe.mpr (show s < r from hr).le)
            have h1 : p r = ⊤ := if_neg (not_lt.mpr h)
            have h2 : p s = ⊤ := if_neg hs
            rw [h1,h2]
          exact tendsto_const_nhds.congr' (hJ.mono fun _ h => h.symm)
      haveI : NeBot (𝓝[>] s) := nhdsGT_neBot s
      refine ge_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hh : s < r := hr
      have he := iInf_le (fun r : NNReal => if s < r then p r else ⊤) r
      simpa only [if_pos hh] using he

theorem solution
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Y : NNReal → Ω → NNReal × NNReal)
    (R S : NNReal → Γ → ℝ)
    (E : Ω → WithTop NNReal) (hE : Measurable E)
    (hY : ∀ t, Measurable (Y t)) (hR : ∀ t, Measurable (R t)) (hS : ∀ t, Measurable (S t))
    (hInd : IndepFun E (fun w t => Y t w) P)
    (hReg : ∀ᵐ w ∂Q, Monotone (fun t => R t w) ∧ Monotone (fun t => S t w) ∧
      ∀ t, ContinuousWithinAt (fun u => R u w) (Ici t) t ∧
        ContinuousWithinAt (fun u => S u w) (Ici t) t)
    (hLaw : P.map (fun w t => (((Y t w).1:ℝ),((Y t w).2:ℝ))) =
      Q.map (fun w t => (R t w,S t w))) :
    let mu := P.map E
    let C (z : Γ × WithTop NNReal) (t : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (t:WithTop NNReal) < z.2 then
        (((R t z.1).toNNReal:WithTop NNReal),((S t z.1).toNNReal:WithTop NNReal)) else (⊤,⊤)
    IsProbabilityMeasure mu ∧ Measurable C ∧
    (∀ t : NNReal, mu (Ioi (t:WithTop NNReal)) = P {w | (t:WithTop NNReal) < E w}) ∧
    P.map (fun w (t : NNReal) => if (t:WithTop NNReal) < E w then
        (((Y t w).1:WithTop NNReal),((Y t w).2:WithTop NNReal)) else (⊤,⊤)) =
      (Q.prod mu).map C ∧
    (∀ᵐ z ∂(Q.prod mu),
      Monotone (fun t => (C z t).1) ∧ Monotone (fun t => (C z t).2) ∧
      (∀ s, (C z s).1 = ⨅ t : NNReal, if s < t then (C z t).1 else ⊤) ∧
      (∀ s, (C z s).2 = ⨅ t : NNReal, if s < t then (C z t).2 else ⊤)) := by
  classical
  dsimp only
  let mu := P.map E
  let C (z : Γ × WithTop NNReal) (t : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (t:WithTop NNReal) < z.2 then
      (((R t z.1).toNNReal:WithTop NNReal),((S t z.1).toNNReal:WithTop NNReal)) else (⊤,⊤)
  obtain ⟨hmu,htail,hlaw⟩ :=
    sameRealPairLawCensorsToSameIndependentStoppedPathV1 P Q Y R S E hE hY hR hS hInd hLaw
  letI : IsProbabilityMeasure mu := hmu
  have hC : Measurable C := by
    apply measurable_pi_lambda
    intro t
    have hN : Measurable (fun x : ℝ => (x.toNNReal:WithTop NNReal)) :=
      WithTop.measurable_coe.comp continuous_real_toNNReal.measurable
    exact Measurable.ite (measurable_snd measurableSet_Ioi)
      ((hN.comp ((hR t).comp measurable_fst)).prodMk
        (hN.comp ((hS t).comp measurable_fst))) measurable_const
  refine ⟨hmu,hC,htail,hlaw,?_⟩
  have hmap : MeasurePreserving (Prod.fst : Γ × WithTop NNReal → Γ) (Q.prod mu) Q :=
    measurePreserving_fst
  have hLift (p : Γ → Prop) (hp : ∀ᵐ w ∂Q, p w) :
      ∀ᵐ z ∂(Q.prod mu), p z.1 := by
    rw [ae_iff] at hp ⊢
    obtain ⟨N,hN,hmN,hz⟩ := exists_measurable_superset_of_null hp
    apply measure_mono_null (preimage_mono hN)
    rw [← Measure.map_apply hmap.measurable hmN,hmap.map_eq,hz]
  filter_upwards [hLift _ hReg] with z hz
  obtain ⟨hMr,hMs,hCont⟩ := hz
  have h1 := stoppedMonotoneRightContinuousPathHasRightEnvelopeV1
    (fun t => (R t z.1).toNNReal) z.2 (fun _ _ ht => Real.toNNReal_mono (hMr ht))
      (fun t => continuous_real_toNNReal.continuousAt.comp_continuousWithinAt (hCont t).1)
  have h2 := stoppedMonotoneRightContinuousPathHasRightEnvelopeV1
    (fun t => (S t z.1).toNNReal) z.2 (fun _ _ ht => Real.toNNReal_mono (hMs ht))
      (fun t => continuous_real_toNNReal.continuousAt.comp_continuousWithinAt (hCont t).2)
  have hEq1 : (fun t => (C z t).1) =
      fun (t : NNReal) => if (t:WithTop NNReal) < z.2 then ((R t z.1).toNNReal:WithTop NNReal) else ⊤ := by
    funext t
    by_cases ht : (t:WithTop NNReal) < z.2
    · simp only [C, if_pos ht]
    · simp only [C, if_neg ht]
  have hEq2 : (fun t => (C z t).2) =
      fun (t : NNReal) => if (t:WithTop NNReal) < z.2 then ((S t z.1).toNNReal:WithTop NNReal) else ⊤ := by
    funext t
    by_cases ht : (t:WithTop NNReal) < z.2
    · simp only [C, if_pos ht]
    · simp only [C, if_neg ht]
  change Monotone (fun t => (C z t).1) ∧ Monotone (fun t => (C z t).2) ∧
      (∀ s, (C z s).1 = ⨅ t : NNReal, if s < t then (C z t).1 else ⊤) ∧
      (∀ s, (C z s).2 = ⨅ t : NNReal, if s < t then (C z t).2 else ⊤)
  refine ⟨hEq1.symm ▸ h1.1,hEq2.symm ▸ h2.1,?_,?_⟩
  · intro s
    simpa only [fun r : NNReal => congrFun hEq1 r] using h1.2 s
  · intro s
    simpa only [fun r : NNReal => congrFun hEq2 r] using h2.2 s
