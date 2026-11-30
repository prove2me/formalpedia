-- Prove2me | solution 1 for Kyprianou.Ch06.closedRegularStoppedRationalGerm
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:41:21.998676+00:00
-- url     : https://prove2.me/submissions/86e49791-0e9c-40ba-88de-7adb259dd61c

import Theorems.hex_e6.hex_86.Thm_Kyprianou_Ch06_closedRegularRationalNonnegativeGerm
import Theorems.hex_e2.hex_ee.Thm_Kyprianou_Ch06_strictPassageStoppedStateInterface
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- At every rational strict upper passage the shifted path has the closed-regular germ. -/
theorem solution {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (hreg : IsRegularFor P X 0 (Ici 0)) :
    ∀ᵐ w ∂P, ∀ x : ℚ,
      let tau := firstEntranceTime X 0 (Ioi (x:ℝ)) w
      tau ≠ ⊤ → ∀ d : ℚ, 0 < d → ∃ q : ℚ, 0 < q ∧ q < d ∧
        X (tau.untopD 0 + Real.toNNReal (q:ℝ)) w ≥ X (tau.untopD 0) w := by
  let Y0 : NNReal → Omega → ℝ := fun t w => X t w - X 0 w
  let Y : NNReal → NullMeasurableSpace Omega P → ℝ := fun t w => Y0 t w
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
  have hregY : IsRegularFor P.completion Y 0 (Ici 0) := by
    unfold IsRegularFor at hreg ⊢
    change P {w | firstEntranceTime Y0 0 (Ici 0) w = 0} = 1
    have he : {w | firstEntranceTime Y0 0 (Ici 0) w = 0} =ᵐ[P]
        {w | firstEntranceTime X 0 (Ici 0) w = 0} := by
      filter_upwards [hEq] with w hw
      have heq : firstEntranceTime Y0 0 (Ici 0) w = firstEntranceTime X 0 (Ici 0) w := by
        unfold firstEntranceTime
        simp only [hw]
      apply propext
      change (firstEntranceTime Y0 0 (Ici 0) w = 0) ↔ (firstEntranceTime X 0 (Ici 0) w = 0)
      rw [heq]
    rw [measure_congr he]
    exact hreg
  let G : Set (NNReal → ℝ) := {f | ∀ d : ℚ, 0 < d →
      ∃ q : ℚ, 0 < q ∧ q < d ∧ 0 ≤ f (Real.toNNReal (q:ℝ))}
  have hG := closedRegularRationalNonnegativeGerm P.completion Y hY hregY
  change MeasurableSet G ∧ ∀ᵐ w ∂P.completion, (fun t => Y t w) ∈ G at hG
  have hnull : P.completion {w | (fun t => Y t w) ∉ G} = 0 := ae_iff.mp hG.2
  have hpoint : ∀ x : ℚ, ∀ᵐ w ∂P.completion,
      let tau := firstEntranceTime Y 0 (Ioi (x:ℝ)) w
      tau ≠ ⊤ → (fun u => Y (tau.untopD 0+u) w-Y (tau.untopD 0) w) ∈ G := by
    intro x
    let tau := firstEntranceTime Y 0 (Ioi (x:ℝ))
    let U : NullMeasurableSpace Omega P → NNReal × ℝ := fun w =>
      ((tau w).untopD 0, if tau w = ⊤ then 0 else Y ((tau w).untopD 0) w)
    let V : NullMeasurableSpace Omega P → NNReal → ℝ := fun w u =>
      Y ((tau w).untopD 0 + u) w - Y ((tau w).untopD 0) w
    let m := P.completion.restrict {w | tau w ≠ ⊤}
    have hh := strictPassageStoppedStateInterface P.completion Y hY
      (fun w => by simp [Y,Y0]) (x:ℝ)
    change Measurable tau ∧ Measurable U ∧ Measurable V ∧
      Measure.map (fun w => (U w,V w)) m =
        (Measure.map U m).prod (Measure.map (fun w t => Y t w) P.completion) at hh
    have h := congrArg (fun N : Measure ((NNReal × ℝ) × (NNReal → ℝ)) =>
      N (univ ×ˢ Gᶜ)) hh.2.2.2
    rw [Measure.map_apply (hh.2.1.prodMk hh.2.2.1)
      (MeasurableSet.univ.prod hG.1.compl),Measure.prod_prod,
      Measure.map_apply (measurable_pi_lambda _ hm) hG.1.compl] at h
    have hpre : (fun w => (U w,V w)) ⁻¹' (univ ×ˢ Gᶜ) =
        {w | V w ∉ G} := by ext w; simp
    rw [hpre] at h
    change m {w | V w ∉ G} = _ at h
    rw [show (fun w t => Y t w) ⁻¹' Gᶜ = {w | (fun t => Y t w) ∉ G} from rfl,
      hnull,mul_zero] at h
    have hmeas : MeasurableSet {w | V w ∉ G} := hh.2.2.1 hG.1.compl
    dsimp only [m] at h
    rw [Measure.restrict_apply hmeas] at h
    apply ae_iff.mpr
    have he : {w | ¬ (tau w ≠ ⊤ → V w ∈ G)} =
        {w | V w ∉ G} ∩ {w | tau w ≠ ⊤} := by ext w; simp [and_comm]
    rw [he]
    exact h
  have ha : ∀ᵐ w ∂P.completion, ∀ x : ℚ,
      let tau := firstEntranceTime Y 0 (Ioi (x:ℝ)) w
      tau ≠ ⊤ → (fun u => Y (tau.untopD 0+u) w-Y (tau.untopD 0) w) ∈ G :=
    ae_all_iff.mpr hpoint
  have hb : ∀ᵐ w ∂P, ∀ x : ℚ,
      let tau := firstEntranceTime Y0 0 (Ioi (x:ℝ)) w
      tau ≠ ⊤ → (fun u => Y0 (tau.untopD 0+u) w-Y0 (tau.untopD 0) w) ∈ G := ha
  filter_upwards [hb,hEq] with w hw he
  intro x
  have hEqT : firstEntranceTime Y0 0 (Ioi (x:ℝ)) w =
      firstEntranceTime X 0 (Ioi (x:ℝ)) w := by
    unfold firstEntranceTime
    simp only [he]
  have h := hw x
  simp only [hEqT,he] at h
  dsimp only
  intro ht d hd
  obtain ⟨q,hq,hqd,hval⟩ := h ht d hd
  exact ⟨q,hq,hqd,sub_nonneg.mp hval⟩
