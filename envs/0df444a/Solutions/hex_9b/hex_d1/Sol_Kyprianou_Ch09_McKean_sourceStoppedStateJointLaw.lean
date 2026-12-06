-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.sourceStoppedStateJointLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:43:11.505992+00:00
-- url     : https://prove2.me/submissions/2a3567dd-acdb-4a89-85ef-ef5b2109e437

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_3c.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
import Theorems.hex_f2.hex_15.Thm_Kyprianou_Ch04_ito43_levy_joint_version
import Theorems.hex_ff.hex_1f.Thm_Kyprianou_Ch08_StageB_p2m810_bounded_stop_eval_measurable
import Theorems.hex_01.hex_c7.Thm_Kyprianou_Ch06_strictPassageStoppedObservableJointLaw
import Mathlib.Probability.Process.Stopping

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- In the source Lévy filtration, a finite stopped time and position are
measurable and the surviving law of the shifted path is independent
of that stopped state. No restriction on the stopping strategy is made. -/
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ)
    (hX : Kyprianou.Ch09.B1.SourceModel P X F) (τ : Ω → WithTop ℝ≥0)
    (hStop : Kyprianou.Ch09.B1.AdmissibleStop F τ) :
    let T := fun w => (τ w).untopD (0 : ℝ≥0)
    let U := fun w => (T w, X (T w) w)
    let V := fun w u => X (T w + u) w - X (T w) w
    let M := P.restrict {w | τ w ≠ ⊤}
    Measurable τ ∧ Measurable U ∧ Measurable V ∧
      M.map (fun w => (U w,V w)) =
        (M.map U).prod (P.map (fun w t => X t w)) := by
  intro T U V M
  have hτ : IsStoppingTime F τ := hStop
  have hX' := Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
    P X hX.1
  obtain ⟨Y, hYj, hYX, hYcad⟩ := Kyprianou.Ch04.ito43_levy_joint_version P X hX'
  have hPast (s t : ℝ≥0) (hst : s ≤ t) : Measurable[F t] (X s) := by
    apply Measurable.of_comap_le
    rw [hX.2.1 t]
    apply le_sup_of_le_left
    unfold PerfCorrMSQ.natFiltr
    exact le_iSup_of_le s (le_iSup_of_le hst le_rfl)
  have hNull (t : ℝ≥0) (A : Set Ω) (hA : P A = 0) : MeasurableSet[F t] A := by
    rw [hX.2.1 t]
    apply MeasurableSpace.measurableSet_sup.mpr
    exact .basic A (Or.inr (MeasurableSpace.measurableSet_generateFrom
      ⟨toMeasurable P A, measurableSet_toMeasurable _ _,
        (measure_toMeasurable (μ := P) A).trans hA, subset_toMeasurable _ _⟩))
  have hNullAmb (A : Set Ω) (hA : P A = 0) : MeasurableSet A :=
    F.le 0 A (hNull 0 A hA)
  let D := {w | ¬∀ t, Y t w = X t w}
  have hn : P D = 0 := ae_iff.mp hYX
  have hTransfer {S : Type} [mS : MeasurableSpace S] {m : MeasurableSpace Ω}
      {a b : Ω → S} (hN : ∀ s, P s = 0 → @MeasurableSet Ω m s)
      (ha : @Measurable Ω S m mS a) (hab : ∀ w ∉ D, a w = b w) :
      @Measurable Ω S m mS b := by
    intro s hs
    have hE : b ⁻¹' s = ((a ⁻¹' s) \ D) ∪ ((b ⁻¹' s) ∩ D) := by
      ext w
      by_cases hw : w ∈ D <;> simp [hw, hab]
    rw [hE]
    exact MeasurableSet.union (MeasurableSet.diff (ha hs) (hN D hn))
      (hN _ (measure_mono_null inter_subset_right hn))
  have hYa (t : ℝ≥0) : Measurable[F t] (Y t) := by
    apply hTransfer (hNull t) (hPast t t le_rfl)
    intro w hw
    exact ((not_not.mp hw) t).symm
  have hAt {S : Ω → ℝ≥0} (hS : Measurable S) : Measurable (fun w => X (S w) w) := by
    apply hTransfer hNullAmb (hYj.comp (hS.prodMk measurable_id))
    intro w hw
    exact (not_not.mp hw) (S w)
  have hτm : Measurable τ := hτ.measurable.mono hτ.measurableSpace_le le_rfl
  have hTm : Measurable T := hτm.untopD _
  have hU : Measurable U := hTm.prodMk (hAt hTm)
  have hV : Measurable V := measurable_pi_lambda _ fun u =>
    (hAt (hTm.add_const u)).sub (hAt hTm)
  have hfinite (w : Ω) (hw : τ w ≠ ⊤) : τ w = (T w : WithTop ℝ≥0) := by
    dsimp only [T]
    lift τ w to ℝ≥0 using hw with k
    rw [WithTop.untopD_coe]
  have hStopped (C : Set (ℝ≥0 × ℝ)) (hC : MeasurableSet C) (s : ℝ≥0) :
      MeasurableSet[F s] (U ⁻¹' C ∩ {w | τ w ≤ (s : WithTop ℝ≥0)}) := by
    let S := fun w => (min (τ w) (s : WithTop ℝ≥0)).untopD (0 : ℝ≥0)
    let c := fun w => min (τ w) (s : WithTop ℝ≥0)
    have hc (w : Ω) : c w = (S w : WithTop ℝ≥0) := by
      have hnw : c w ≠ ⊤ := ne_of_lt ((min_le_right _ _).trans_lt (WithTop.coe_lt_top s))
      change c w = (((c w).untopD (0 : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0)
      lift c w to ℝ≥0 using hnw with k
      rw [WithTop.untopD_coe]
    have hSτ : IsStoppingTime F (fun w => (S w : WithTop ℝ≥0)) := by
      rw [show (fun w => (S w : WithTop ℝ≥0)) = c from funext fun w => (hc w).symm]
      exact hτ.min_const s
    have hSb (w : Ω) : S w ≤ s := WithTop.coe_le_coe.mp ((hc w).symm ▸ min_le_right (τ w) _)
    have hSm : Measurable[F s] S := ((hτ.min_const s).measurable_of_le fun _ =>
      min_le_right _ _).untopD _
    have hSY : Measurable[F s] (fun w => Y (S w) w) :=
      Kyprianou.Ch08.StageB.p2m810_bounded_stop_eval_measurable F Y hYa
        (fun w t => (hYcad w t).1) S hSτ s hSb
    have hSX : Measurable[F s] (fun w => X (S w) w) := by
      apply hTransfer (hNull s) hSY
      intro w hw
      exact (not_not.mp hw) (S w)
    have hE : (U ⁻¹' C ∩ {w | τ w ≤ (s : WithTop ℝ≥0)}) =
        (fun w => (S w, X (S w) w)) ⁻¹' C ∩ {w | τ w ≤ (s : WithTop ℝ≥0)} := by
      ext w
      constructor
      · rintro ⟨hwC,hwτ⟩
        change τ w ≤ (s : WithTop ℝ≥0) at hwτ
        exact ⟨by simpa only [U, S, T, Set.mem_preimage, min_eq_left hwτ] using hwC, hwτ⟩
      · rintro ⟨hwC,hwτ⟩
        change τ w ≤ (s : WithTop ℝ≥0) at hwτ
        exact ⟨by simpa only [U, S, T, Set.mem_preimage, min_eq_left hwτ] using hwC, hwτ⟩
    rw [hE]
    exact ((hSm.prodMk hSX) hC).inter (hτ.measurableSet_le s)
  exact ⟨hτm, hU, hV, Kyprianou.Ch06.strictPassageStoppedObservableJointLaw
    P F X hX' hX.2.1 τ hτ T hfinite U hU hStopped hV⟩
