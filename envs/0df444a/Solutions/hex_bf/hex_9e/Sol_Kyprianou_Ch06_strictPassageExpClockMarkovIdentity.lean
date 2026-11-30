-- Prove2me | solution 1 for Kyprianou.Ch06.strictPassageExpClockMarkovIdentity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:52:40.500172+00:00
-- url     : https://prove2.me/submissions/44916d85-235b-49cc-8411-7eaff3efef07

import Theorems.hex_e5.hex_16.Thm_Kyprianou_Ch06_strictPassageClockIdentityComplete
import Theorems.hex_6a.hex_3a.Thm_Kyprianou_Ch06_randomPositiveTimeMaximumMeasurable
import Theorems.hex_62.hex_b2.Thm_Kyprianou_Ch06_strictUpperEntranceAEMeasurable
import Theorems.hex_74.hex_ed.Thm_Kyprianou_Ch01_aemeasurableRightContinuousRealRandomTimeEvaluation
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open MeasureTheory Filter Set Kyprianou.Ch06
theorem solution
    {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (expTime : Real → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hExpTimeMeas : ∀ alpha : Real, 0 < alpha → Measurable (expTime alpha))
    (hExpTime : ∀ (alpha : Real), 0 < alpha →
      ∀ t : NNReal,
        P {omega | t < expTime alpha omega} =
          ENNReal.ofReal (Real.exp (-alpha * (t : Real))))
    (hExpIndependent : ∀ alpha : Real, 0 < alpha →
      ∀ (m : Nat) (times : Fin m → NNReal)
        (A : Fin m → Set Real) (B : Set NNReal),
        (∀ i, MeasurableSet (A i)) → MeasurableSet B →
        P {omega | expTime alpha omega ∈ B ∧
          (∀ i : Fin m, X (times i) omega ∈ A i)} =
            P {omega | expTime alpha omega ∈ B} *
            P {omega |
              ∀ i : Fin m, X (times i) omega ∈ A i}) :
    (∀ (alpha beta x : Real), 0 < alpha → 0 ≤ beta →
      (∫ omega,
        let tau := firstEntranceTime X 0 (Set.Ioi x) omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-alpha * (↑(tau.untopD 0) : Real) -
          beta * X (tau.untopD 0) omega) ∂P) =
      (∫ omega,
        if x < runningMaximum X (expTime alpha omega) omega
        then Real.exp (-beta *
          runningMaximum X (expTime alpha omega) omega)
        else (0 : Real) ∂P) /
      (∫ omega,
        Real.exp (-beta *
          runningMaximum X (expTime alpha omega) omega) ∂P)) := by
  intro alpha beta x ha hb
  let Y0 : NNReal → Omega → ℝ := fun t w => X t w - X 0 w
  let Y : NNReal → NullMeasurableSpace Omega P → ℝ := fun t w => Y0 t w
  let e : NullMeasurableSpace Omega P → NNReal := fun w => expTime alpha w
  let _ : IsProbabilityMeasure P.completion := ⟨show P univ = 1 from measure_univ⟩
  have hId : @Measurable (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) := fun _ hs => hs.nullMeasurableSet
  have hmap : @Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) P.completion = P := by
    ext A hA
    rw [Measure.map_apply hId hA]
    rfl
  have hEq : ∀ᵐ w ∂P, ∀ t, Y0 t w = X t w := by
    filter_upwards [hX.2.1] with w hw
    intro t
    change X t w - X 0 w = X t w
    rw [hw,sub_zero]
  have hEqC : ∀ᵐ w ∂P.completion, ∀ t, Y t w = X t w := hEq
  have hm0 (t : NNReal) : Measurable (Y0 t) := (hX.1 t).sub (hX.1 0)
  have hm (t : NNReal) : Measurable (Y t) := fun _ hs => (hm0 t hs).nullMeasurableSet
  have hmapf (f : Omega → ℝ) (hf : Measurable f) :
      P.completion.map (fun w : NullMeasurableSpace Omega P => f w) = P.map f := by
    have hfc : Measurable (fun w : NullMeasurableSpace Omega P => f w) :=
      fun _ hs => (hf hs).nullMeasurableSet
    ext A hA
    rw [Measure.map_apply hfc hA,Measure.map_apply hf hA]
    rfl
  have hY : IsRealLevyProcess P.completion Y := by
    refine ⟨hm,Eventually.of_forall (fun w => by simp [Y,Y0]),?_,?_,?_⟩
    · intro s t
      have h1 : (fun w : NullMeasurableSpace Omega P => Y (s+t) w-Y s w) =
          (fun w : NullMeasurableSpace Omega P => X (s+t) w-X s w) := by
        funext w
        dsimp [Y,Y0]
        ring
      rw [h1, hmapf (fun w => X (s+t) w-X s w) ((hX.1 (s+t)).sub (hX.1 s))]
      have hh : Y t =ᵐ[P.completion] (fun w : NullMeasurableSpace Omega P => X t w) :=
        hEqC.mono (fun w hw => hw t)
      rw [Measure.map_congr hh,hmapf (X t) (hX.1 t)]
      exact hX.2.2.1 s t
    · intro n ts hts A hA
      change P {w | ∀ i : Fin n, Y0 (ts i.succ) w-Y0 (ts i.castSucc) w ∈ A i} =
        ∏ i : Fin n, P {w | Y0 (ts i.succ) w-Y0 (ts i.castSucc) w ∈ A i}
      have hdiff (u v : NNReal) (w : Omega) :
          Y0 u w - Y0 v w = X u w - X v w := by
        dsimp [Y0]
        ring
      simp only [hdiff]
      exact hX.2.2.2.1 n ts hts A hA
    · have hc : ∀ᵐ w ∂P.completion, ∀ t : NNReal,
          ContinuousWithinAt (fun u => X u w) (Ici t) t ∧
          (t = 0 ∨ ∃ r : ℝ, Tendsto (fun u => X u w) (nhdsWithin t (Iio t)) (nhds r)) :=
        hX.2.2.2.2
      filter_upwards [hEqC,hc] with w hw hcw
      have heq : (fun t => Y t w) = fun t => X t w := funext hw
      change ∀ t : NNReal, ContinuousWithinAt (fun u => Y u w) (Ici t) t ∧
        (t = 0 ∨ ∃ r : ℝ, Tendsto (fun u => Y u w) (nhdsWithin t (Iio t)) (nhds r))
      rw [heq]
      exact hcw
  have he : Measurable e := fun _ hs => ((hExpTimeMeas alpha ha) hs).nullMeasurableSet
  have heLaw (t : NNReal) : P.completion {w | t < e w} =
      ENNReal.ofReal (Real.exp (-alpha*(t:ℝ))) := hExpTime alpha ha t
  have heInd (k : Nat) (ts : Fin k → NNReal) (A : Fin k → Set ℝ) (B : Set NNReal)
      (hA : ∀ i, MeasurableSet (A i)) (hB : MeasurableSet B) :
      P.completion {w | e w ∈ B ∧ ∀ i, Y (ts i) w ∈ A i} =
        P.completion {w | e w ∈ B} * P.completion {w | ∀ i, Y (ts i) w ∈ A i} := by
    change P {w | expTime alpha w ∈ B ∧ ∀ i, Y0 (ts i) w ∈ A i} =
      P {w | expTime alpha w ∈ B} * P {w | ∀ i, Y0 (ts i) w ∈ A i}
    have h1 : {w | expTime alpha w ∈ B ∧ ∀ i, Y0 (ts i) w ∈ A i} =ᵐ[P]
        {w | expTime alpha w ∈ B ∧ ∀ i, X (ts i) w ∈ A i} := by
      filter_upwards [hEq] with w hw
      apply propext
      change (expTime alpha w ∈ B ∧ ∀ i, Y0 (ts i) w ∈ A i) ↔
        (expTime alpha w ∈ B ∧ ∀ i, X (ts i) w ∈ A i)
      simp only [hw]
    have h2 : {w | ∀ i, Y0 (ts i) w ∈ A i} =ᵐ[P] {w | ∀ i, X (ts i) w ∈ A i} := by
      filter_upwards [hEq] with w hw
      apply propext
      change (∀ i, Y0 (ts i) w ∈ A i) ↔ (∀ i, X (ts i) w ∈ A i)
      simp only [hw]
    rw [measure_congr h1,measure_congr h2]
    exact hExpIndependent alpha ha k ts A B hA hB
  have hC := strictPassageClockIdentityComplete P.completion Y hY (fun w => by simp [Y,Y0])
    e he alpha beta x ha hb heLaw heInd
  let tau := firstEntranceTime X 0 (Ioi x)
  let a (w : Omega) := if tau w = ⊤ then (0:ℝ) else
    Real.exp (-alpha * (((tau w).untopD 0 : NNReal):ℝ) -
      beta * X ((tau w).untopD 0) w)
  let b (w : Omega) := if x < runningMaximum X (expTime alpha w) w then
    Real.exp (-beta * runningMaximum X (expTime alpha w) w) else 0
  let c (w : Omega) := Real.exp (-beta * runningMaximum X (expTime alpha w) w)
  have htau : AEMeasurable tau P := strictUpperEntranceAEMeasurable P X hX x
  have hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t :=
    hX.2.2.2.2.mono (fun _ hw t => (hw t).1)
  let T (w : Omega) := (tau w).untopD 0
  have hT : AEMeasurable T P := by
    refine ((htau.measurable_mk.untopD 0).aemeasurable).congr ?_
    filter_upwards [htau.ae_eq_mk] with w hw
    simp [T,hw]
  have hXt : AEMeasurable (fun w => X (T w) w) P := by
    refine (Kyprianou.Ch01.aemeasurableRightContinuousRealRandomTimeEvaluation
      P X hX.1 hr (hT.mk T) hT.measurable_mk).congr ?_
    filter_upwards [hT.ae_eq_mk] with w hw
    rw [hw]
  have haM : AEMeasurable a P := by
    have hm : Measurable (fun w : Omega => if htau.mk tau w = ⊤ then (0:ℝ) else
      Real.exp (-alpha * ((hT.mk T w : NNReal):ℝ) -
        beta * hXt.mk (fun w => X (T w) w) w)) := by
      exact Measurable.ite (htau.measurable_mk (measurableSet_singleton ⊤)) measurable_const
        (((measurable_const.mul (NNReal.continuous_coe.measurable.comp hT.measurable_mk)).sub
          (measurable_const.mul hXt.measurable_mk)).exp)
    refine hm.aemeasurable.congr ?_
    filter_upwards [htau.ae_eq_mk,hT.ae_eq_mk,hXt.ae_eq_mk] with w hw ht hx
    simp only [a,← hw,← ht,← hx,T]
  have hepos : ∀ᵐ w ∂P, 0 < expTime alpha w := by
    have hh := hExpTime alpha ha 0
    simp at hh
    rw [ae_iff]
    rw [show {w | ¬ 0 < expTime alpha w} = {w | 0 < expTime alpha w}ᶜ from rfl, measure_compl (measurableSet_lt measurable_const (hExpTimeMeas alpha ha)) (measure_ne_top _ _), measure_univ, hh, tsub_self]
  have hMax := (randomPositiveTimeMaximumMeasurable P X hX (expTime alpha)
    (hExpTimeMeas alpha ha) hepos).1
  have hcM : AEMeasurable c P := (aemeasurable_const.mul hMax).exp
  have hbM : AEMeasurable b P := by
    have hm : Measurable (fun w : Omega =>
      if x < hMax.mk (fun w => runningMaximum X (expTime alpha w) w) w then
        Real.exp (-beta * hMax.mk (fun w => runningMaximum X (expTime alpha w) w) w)
      else 0) := Measurable.ite (measurableSet_lt measurable_const hMax.measurable_mk)
        ((measurable_const.mul hMax.measurable_mk).exp) measurable_const
    refine hm.aemeasurable.congr ?_
    filter_upwards [hMax.ae_eq_mk] with w hw
    simp only [b,← hw]
  have hInt (f : Omega → ℝ) (hf : AEMeasurable f P) :
      (∫ w : NullMeasurableSpace Omega P, f w ∂P.completion) = ∫ w, f w ∂P := by
    have hh := integral_map hId.aemeasurable
      (show AEStronglyMeasurable f (@Measure.map (NullMeasurableSpace Omega P) Omega
        inferInstance mOmega (fun w => w) P.completion) by rw [hmap]; exact hf.aestronglyMeasurable)
    rw [hmap] at hh
    exact hh.symm
  have hAeq : (fun w : NullMeasurableSpace Omega P =>
      let tau := firstEntranceTime Y 0 (Ioi x) w
      if tau = ⊤ then 0 else Real.exp (-alpha * (((tau.untopD 0 : NNReal):ℝ)) -
        beta * Y (tau.untopD 0) w)) =ᵐ[P.completion] a := by
    filter_upwards [hEqC] with w hw
    have ht : firstEntranceTime Y 0 (Ioi x) w = tau w := by simp only [tau,firstEntranceTime,hw]
    simp only [a,ht,hw]
  have hBeq : (fun w : NullMeasurableSpace Omega P =>
      if x < runningMaximum Y (e w) w then Real.exp (-beta * runningMaximum Y (e w) w)
      else 0) =ᵐ[P.completion] b := by
    filter_upwards [hEqC] with w hw
    change _ = (if x < runningMaximum X (expTime alpha w) w then Real.exp (-beta * runningMaximum X (expTime alpha w) w) else 0)
    simp only [e,runningMaximum,hw]
    rfl
  have hCeq : (fun w : NullMeasurableSpace Omega P =>
      Real.exp (-beta * runningMaximum Y (e w) w)) =ᵐ[P.completion] c := by
    filter_upwards [hEqC] with w hw
    change _ = Real.exp (-beta * runningMaximum X (expTime alpha w) w)
    simp only [e,runningMaximum,hw]
  rw [integral_congr_ae hAeq,integral_congr_ae hBeq,integral_congr_ae hCeq,
    hInt a haM,hInt b hbM,hInt c hcM] at hC
  exact hC

