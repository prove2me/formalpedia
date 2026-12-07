-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_normalized_reverse_splice_has_compensated_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:59:38.320497+00:00
-- url     : https://prove2.me/submissions/26a03e65-dbb8-4665-8b76-b8c2e4488831

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Independence.Integration
import Theorems.hex_ae.hex_85.Thm_Kyprianou_Ch10_LampertiRepair_actual_encoded_splice_geometry
import Theorems.hex_a2.hex_74.Thm_Kyprianou_Ch10_LampertiRepair_actual_independent_splice_finite_moments
import Theorems.hex_e4.hex_ee.Thm_Kyprianou_Ch10_LampertiRepair_actual_splice_mean_compensation
import Theorems.hex_88.hex_f6.Thm_Kyprianou_Ch10_LampertiRepair_actual_late_splice_cylinder_compensation
import Theorems.hex_1b.hex_3c.Thm_Kyprianou_Ch10_LampertiRepair_actual_spliced_full_history_compensation
import Theorems.hex_66.hex_2d.Thm_Kyprianou_Ch10_LampertiRepair_absolute_compensators_give_relative_history_test
import Theorems.hex_87.hex_c1.Thm_Kyprianou_Ch10_LampertiRepair_real_splice_time_conversion
import Theorems.hex_60.hex_2d.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_copy_joint_moments

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω ξ : Type} [m : MeasurableSpace Ω] [MeasurableSpace ξ] [Nonempty ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration Time m)
    (U U' : Time → Ω → Mass) (hU : Measurable (fun u : Time × Ω => U u.1 u.2))
    (hU' : ∀ t, Measurable[F t] (U' t)) (hVersions : ∀ t, U' t =ᵐ[P] U t)
    (L L₀ : Ω → Mass) (Z : Ω → Bool) (hL₀ : Measurable L₀)
    (hClock : ∀ w, L₀ w = if Z w then L w else ⊤)
    (hFreeze : ∀ w (t : Time), L w ≠ ⊤ → L w ≤ (t : Mass) →
      U t w = if Z w then 0 else ⊤)
    (hZero : ∀ w (t : Time), L₀ w ≠ ⊤ → U t w ≠ ⊤)
    (hCem : ∀ w (s t : Time), s ≤ t → U s w = ⊤ → U t w = ⊤)
    (hPast : ∀ a : Time, ∃ D : Set Ω, MeasurableSet[F a] D ∧
      ∀ᵐ w ∂P, w ∈ D ↔ (a : Mass) ≤ L₀ w)
    (X : Levy.PositiveJumpPaths ξ) (hX : Levy.HasLevyLaw X)
    (hXJ : Measurable (fun u : Time × ξ => X.path u.1 u.2))
    (ζ : ξ → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hExp : HasKilledLaplaceExponent X ζ T)
    (hI : IndependentKilling X ζ) (hK : Killing.HasExponentialKilling (X.law 0) ζ T.killing)
    (hOrig : ∀ q : Time, 0 < q → ∀ a b : Time, a ≤ b →
      ∀ A : Set Ω, MeasurableSet[F a] A →
      let S (v : Time) (w : Ω) :=
        (expNegMass q (U v w)).toReal - Mechanism.psi T q *
          ∫ u in (0:ℝ)..(min (v : Mass) (L w)).toReal,
            (expNegMass q (U (Real.toNNReal u) w)).toReal
      (∫ w in A, S b w ∂P) = ∫ w in A, S a w ∂P) :
    let Q := X.law 0
    let V (t : Time) (p : Ω × ξ) :=
      if L₀ p.1 < (t : Mass) then
        let d := t - (L₀ p.1).toNNReal
        encodeKilled (Killing.atLifetime X.path ζ d p.2)
      else
        if U t p.1 = ⊤ then ((0,1) : ℝ × ℝ) else ((U t p.1).toReal,0)
    Measurable (fun u : Time × (Ω × ξ) => V u.1 u.2) ∧
    (∀ t p, (V t p).2 = 0 ∨ V t p = (0,1)) ∧
    (∀ a b : Time, a ≤ b → {p | (V b p).2 = 0} ⊆ {p | (V a p).2 = 0}) ∧
    ∀ a q : Time, 0 < q → ∀ A : Set (Ω × ξ),
      MeasurableSet[MeasurableSpace.comap
        (fun p : Ω × ξ => fun i : {i : Time // i ≤ a} => V i.1 p) inferInstance] A →
      let H (u : ℝ × (Ω × ξ)) :=
        if (V (Real.toNNReal u.1) u.2).2 = 0 then
          Real.exp (-((q : ℝ) * (V (Real.toNNReal u.1) u.2).1)) else 0
      (∀ s t : ℝ, Integrable H ((volume.restrict (Ioc s t)).prod ((P.prod Q).restrict A))) ∧
      (∀ t : ℝ, Integrable (fun p => H (t,p)) ((P.prod Q).restrict A)) ∧
      (∀ s ≥ (a : ℝ),
        (∫ p in A, H (s,p) - Mechanism.psi T q * (∫ t in (a : ℝ)..s, H (t,p)) ∂(P.prod Q)) =
          ∫ p in A, H (a,p) ∂(P.prod Q)) := by
  let Q := X.law 0
  letI : IsProbabilityMeasure Q := X.probability 0
  let enc (y : Mass) : ℝ × ℝ := if y = ⊤ then (0,1) else (y.toReal,0)
  let D (t : Time) (z : ξ) := encodeKilled (Killing.atLifetime X.path ζ t z)
  let V (t : Time) (p : Ω × ξ) := if L₀ p.1 < (t : Mass) then
    D (t-(L₀ p.1).toNNReal) p.2 else enc (U t p.1)
  obtain ⟨hV,hMark,hSurv,hVE⟩ := Kyprianou.Ch10.LampertiRepair.actual_encoded_splice_geometry U hU X.path hXJ ζ hζ L₀ hL₀ hCem hZero
  have hVc (t : Time) : Measurable (V t) := hV.comp (measurable_const.prodMk measurable_id)
  refine ⟨hV,hMark,hSurv,?_⟩
  intro a q hq A hA
  let ψ := Mechanism.psi T q
  let K (t : Time) (w : Ω) := (expNegMass q (U t w)).toReal
  let H (u : ℝ × (Ω × ξ)) :=
    if (V (Real.toNNReal u.1) u.2).2 = 0 then
      Real.exp (-((q : ℝ) * (V (Real.toNNReal u.1) u.2).1)) else 0
  let G (u : ℝ × ξ) :=
    let t := Real.toNNReal u.1
    if (t : Mass) < ζ u.2 then Real.exp (-((q : ℝ) * X.path t u.2)) else 0
  have he (u : ℝ × (Ω × ξ)) : H u =
    if L₀ u.2.1 < (Real.toNNReal u.1 : Mass) then
      G (((Real.toNNReal u.1 - (L₀ u.2.1).toNNReal : Time) : ℝ),u.2.2)
    else K (Real.toNNReal u.1) u.2.1 := by
    simpa only [H,G,K,Real.toNNReal_coe] using hVE q hq (Real.toNNReal u.1) u.2
  have hKm : Measurable (fun u : Time × Ω => K u.1 u.2) := by
    apply Measurable.ennreal_toReal
    unfold expNegMass
    exact measurable_const.piecewise (hU (measurableSet_singleton ⊤))
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((hU.ennreal_toReal.const_mul (q : ℝ)).neg)))
  have hKB (t : Time) (w : Ω) : K t w ∈ Icc (0:ℝ) 1 := by
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    by_cases h : U t w = ⊤
    · simp [K,expNegMass,h,hq.ne']
    · simp [K,expNegMass,h,ENNReal.toReal_ofReal (Real.exp_nonneg _),Real.exp_le_one_iff,
        mul_nonneg q.coe_nonneg ENNReal.toReal_nonneg]
  obtain ⟨hHm,hHt,hHJ,hHslice⟩ := Kyprianou.Ch10.LampertiRepair.actual_independent_splice_finite_moments P X hXJ ζ hζ T hExp
    L₀ hL₀ K hKm hKB q
  have ef : H = _ := funext fun u => hVE q hq (Real.toNNReal u.1) u.2
  rw [← ef] at hHt hHJ hHslice
  obtain ⟨_,hGt,_⟩ := Kyprianou.Ch10.LampertiRepair.actual_killed_copy_joint_moments X hXJ ζ hζ T hExp q
  refine ⟨fun s t => (hHJ s t).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self),
    fun t => (hHt t).integrableOn,?_⟩
  intro s hs
  let b := Real.toNNReal s
  have hb : (b : ℝ) = s := Real.coe_toNNReal _ (a.coe_nonneg.trans hs)
  have hab : a ≤ b := NNReal.coe_le_coe.mp (hb.symm ▸ hs)
  let M (t : Time) (p : Ω × ξ) := H (t,p) - ψ * (∫ u in (0:ℝ)..(t : ℝ), H (u,p))
  let R (t : Time) (w : Ω) := K t w - ψ *
    ∫ u in (0:ℝ)..(min (t : Mass) (L w)).toReal,K (Real.toNNReal u) w
  have hM (t : Time) : Integrable (M t) (P.prod Q) := by
    have H₀ := (hHJ 0 (t : ℝ)).integral_prod_right
    have H₁ : Integrable (fun p => ∫ u in (0:ℝ)..(t : ℝ), H (u,p)) (P.prod Q) := by
      simpa only [intervalIntegral.integral_of_le t.coe_nonneg] using H₀
    exact (hHt _).sub (H₁.const_mul ψ)
  have hMean (t : Time) (w : Ω) : (∫ z, M t (w,z) ∂Q) = R t w := by
    have hKI (u v : ℝ) : IntervalIntegrable (fun t => K (Real.toNNReal t) w) volume u v := by
      have hkm : Measurable (fun t : ℝ => K (Real.toNNReal t) w) :=
        hKm.comp (measurable_real_toNNReal.prodMk measurable_const)
      have I (u v : ℝ) : IntegrableOn (fun t : ℝ => K (Real.toNNReal t) w) (Ioc u v) volume := by
        letI : IsFiniteMeasure (volume.restrict (Ioc u v)) := ⟨by simp [measure_Ioc_lt_top]⟩
        exact (integrable_const (1:ℝ)).mono' hkm.aestronglyMeasurable
          (Eventually.of_forall fun t => by simpa [Real.norm_of_nonneg (hKB _ _).1] using (hKB (Real.toNNReal t) w).2)
      exact ⟨I u v,I v u⟩
    have hFr (hfin : L w ≠ ⊤) (u : ℝ) (hu : (L w).toReal ≤ u) :
        K (Real.toNNReal u) w = if Z w then 1 else 0 := by
      have hu' : L w ≤ (Real.toNNReal u : Mass) := by
        rw [← ENNReal.coe_toNNReal hfin,ENNReal.coe_le_coe,← NNReal.coe_le_coe,
          Real.coe_toNNReal _ (ENNReal.toReal_nonneg.trans hu)]
        exact hu
      change (expNegMass q (U (Real.toNNReal u) w)).toReal = _
      rw [hFreeze w _ hfin hu']
      cases hZ : Z w <;> simp [hZ,expNegMass,hq.ne']
    have hv (u : ℝ) (hu : 0 ≤ u) (z : ξ) : H (u,(w,z)) =
      if L w ≠ ⊤ ∧ Z w = true ∧ (L w).toReal < u then
        let d := Real.toNNReal (u-(L w).toReal)
        if (d : Mass) < ζ z then Real.exp (-((q : ℝ) * X.path d z)) else 0
      else K (Real.toNNReal u) w := by
      rw [he]
      cases hZ : Z w
      · simp [hClock,hZ]
      · by_cases hL : L w = ⊤
        · simp [hClock,hZ,hL]
        · obtain ⟨hcmp,hd⟩ := Kyprianou.Ch10.LampertiRepair.real_splice_time_conversion (L w) hL u hu
          rw [hClock w]
          by_cases hlt : (L w).toReal < u
          · simp [hZ,hL,hcmp,hd,G,hlt,max_eq_left (sub_nonneg.mpr hlt.le)]
          · simp [hZ,hL,hcmp,hd,G,hlt]
    have hOne : Integrable (fun z => H (t,(w,z))) Q := by
      simpa only [he,Real.toNNReal_coe] using
        (show Integrable (fun z => if L₀ w < (t : Mass) then
          G (((t-(L₀ w).toNNReal : Time) : ℝ),z) else K t w) Q from by
          split
          · exact hGt _
          · exact integrable_const _)
    simpa only [M,R,K,ψ,Q,Real.toNNReal_coe] using
      Kyprianou.Ch10.LampertiRepair.actual_splice_mean_compensation X ζ hζ T hExp q
        (fun u => K (Real.toNNReal u) w) (L w) (Z w) t hKI hFr
        (fun u => H (u.1,(w,u.2))) hv hOne (hHslice w 0 t)
  have hLate (I : Finset {r : Time // r ≤ a}) (B : {r : Time // r ≤ a} → Set (ℝ × ℝ))
      (hB : ∀ r, MeasurableSet (B r)) :
      ∀ᵐ w ∂P, L₀ w < (a : Mass) →
        let C := {z : ξ | ∀ r ∈ I, V r.1 (w,z) ∈ B r}
        (∫ z in C,M b (w,z) ∂Q) = ∫ z in C,M a (w,z) ∂Q := by
    exact Kyprianou.Ch10.LampertiRepair.actual_late_splice_cylinder_compensation P (fun t w => enc (U t w)) L₀ X hX hXJ ζ hζ T hExp
      hI hK K H q he hHslice a b hab I B hB
  obtain ⟨A₀,hA₀,hA₀eq⟩ := hPast a
  have hEnc : Measurable enc :=
    measurable_const.piecewise (measurableSet_singleton ⊤)
      (measurable_id.ennreal_toReal.prodMk measurable_const)
  have hTest : (∫ p in A, M b p ∂(P.prod Q)) = ∫ p in A, M a p ∂(P.prod Q) :=
    Kyprianou.Ch10.LampertiRepair.actual_spliced_full_history_compensation P Q F
      (fun t w => enc (U t w)) (fun t w => enc (U' t w))
      (fun t => hEnc.comp (hU' t)) (fun t => (hVersions t).mono fun w h => congrArg enc h)
      V hVc L₀ hL₀ a
      (Eventually.of_forall fun w t z ht => if_neg (not_lt_of_ge ht))
      A₀ hA₀ hA₀eq (M b) (M a) (hM b) (hM a) (R b) (R a)
      (Eventually.of_forall fun w _ => hMean b w) (Eventually.of_forall fun w _ => hMean a w)
      (hOrig q hq a b hab) hLate A hA
  have h := Kyprianou.Ch10.LampertiRepair.absolute_compensators_give_relative_history_test (P.prod Q) H ψ
    (a : ℝ) (b : ℝ) a.coe_nonneg (NNReal.coe_le_coe.mpr hab) A
    (fun t => (hHt t).integrableOn)
    (fun l u => (hHJ l u).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)) hTest
  rwa [hb] at h
