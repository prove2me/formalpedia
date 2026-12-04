-- Prove2me | solution 1 for rogozinCompletedStableIntervalExitStoppedPathProductV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:51:00.346369+00:00
-- url     : https://prove2.me/submissions/9245e5ca-69ec-4277-8632-a3706465a838

import Theorems.hex_fc.hex_dc.Thm_MeasureTheory_StronglyAdapted_isStronglyProgressive_of_rightContinuous
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
import Theorems.hex_6a.hex_88.Thm_Kyprianou_Ch07_Bridges_strictPassageStoppingTimeComplete
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_19.hex_65.Thm_Kyprianou_Ch03_strongMarkovDeterministicRestrictedPathV1
import Theorems.hex_3f.hex_50.Thm_Kyprianou_Ch04_exercise49StoppedPathProductV7
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch07
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (h0 : ∀ w, X 0 w = 0)
    (hR : ∀ w t, ContinuousWithinAt (fun r => X r w) (Ici t) t)
    (x : ℝ) :
    let U := firstUpOfOne X x
    let D := firstDownOfZero X x
    let τ := fun w => min (U w) (D w)
    let A := {w | τ w ≠ ⊤}
    let a := fun w => (τ w).untopD 0
    let I := fun w => -X (a w) w
    let Z := fun w r => X (a w+r) w-X (a w) w
    MeasurableSet A ∧ Measurable I ∧ Measurable Z ∧
    (P.restrict A).map (fun w => (I w,Z w)) =
      ((P.restrict A).map I).prod (P.map (fun w r => X r w)) := by
  dsimp only
  let N := fun t w => -X t w
  have hN := Kyprianou.Ch07.realLevyProcessNegation P X hX
  have hY : (fun (t : NNReal) (w : Ω) => if t=0 then (0:ℝ) else X t w) = X := by
    funext t w
    by_cases ht : t=0 <;> simp [ht,h0]
  have hNy : (fun (t : NNReal) (w : Ω) => if t=0 then (0:ℝ) else N t w) = N := by
    funext t w
    by_cases ht : t=0 <;> simp [N,ht,h0]
  obtain ⟨F,hF,hLevy,_,hU⟩ := Kyprianou.Ch07.Bridges.strictPassageStoppingTimeComplete P X hX
  obtain ⟨G,hG,_,_,hD⟩ := Kyprianou.Ch07.Bridges.strictPassageStoppingTimeComplete P N hN
  rw [hY] at hF hLevy
  rw [hNy] at hG
  have heNat (t : NNReal) : PerfCorrMSQ.natFiltr X t = PerfCorrMSQ.natFiltr N t := by
    unfold PerfCorrMSQ.natFiltr
    apply iSup_congr
    intro s
    apply iSup_congr
    intro hst
    apply le_antisymm
    · apply measurable_iff_comap_le.mp
      have hn : @Measurable Ω ℝ (MeasurableSpace.comap (N s) inferInstance) inferInstance (N s) :=
        measurable_iff_comap_le.mpr le_rfl
      convert hn.neg using 1
      funext w
      change X s w = - -X s w
      simp
    · exact measurable_iff_comap_le.mp
        ((measurable_iff_comap_le.mpr le_rfl :
          @Measurable Ω ℝ (MeasurableSpace.comap (X s) inferInstance) inferInstance (X s)).neg)
  have hFG (t : NNReal) : F t = G t := by rw [hF t,hG t,heNat]
  have hUP : firstUpOfOne X x = Kyprianou.Ch05.strictUpcrossing X (fun _ => ⊤) (1-x) := by
    funext w
    unfold firstUpOfOne Kyprianou.Ch05.strictUpcrossing
    apply congrArg sInf
    apply congrArg ((fun t : NNReal => (t:WithTop NNReal)) '' ·)
    ext t
    simp only [mem_setOf_eq,WithTop.coe_lt_top,true_and]
    constructor <;> rintro ⟨ht,h⟩ <;> exact ⟨ht,by linarith⟩
  have hDN : firstDownOfZero X x = Kyprianou.Ch05.strictUpcrossing N (fun _ => ⊤) x := by
    funext w
    unfold firstDownOfZero Kyprianou.Ch05.strictUpcrossing
    apply congrArg sInf
    apply congrArg ((fun t : NNReal => (t:WithTop NNReal)) '' ·)
    ext t
    simp only [mem_setOf_eq,WithTop.coe_lt_top,true_and,N]
    constructor <;> rintro ⟨ht,h⟩ <;> exact ⟨ht,by linarith⟩
  have hU' : IsStoppingTime F (firstUpOfOne X x) := hUP ▸ hU (1-x)
  have hD' : IsStoppingTime F (firstDownOfZero X x) := by
    rw [hDN]
    intro t
    rw [hFG t]
    exact hD x t
  let τ := fun w => min (firstUpOfOne X x w) (firstDownOfZero X x w)
  have hτ : IsStoppingTime F τ := by
    intro t
    have he : {w | τ w ≤ (t:WithTop NNReal)} =
      {w | firstUpOfOne X x w ≤ (t:WithTop NNReal)} ∪
      {w | firstDownOfZero X x w ≤ (t:WithTop NNReal)} := by
      ext w
      change min (firstUpOfOne X x w) (firstDownOfZero X x w) ≤ (t:WithTop NNReal) ↔ _
      rcases le_total (firstUpOfOne X x w) (firstDownOfZero X x w) with h | h
      · rw [min_eq_left h]; exact ⟨Or.inl,fun z => z.elim id (h.trans ·)⟩
      · rw [min_eq_right h]; exact ⟨Or.inr,fun z => z.elim (h.trans ·) id⟩
    rw [he]
    exact (hU' t).union (hD' t)
  let a := fun w => (τ w).untopD 0
  have hmτ : Measurable τ := hτ.measurable.mono hτ.measurableSpace_le le_rfl
  have hmA : Measurable a := hmτ.untopD 0
  have ha (w : Ω) (h : τ w ≠ ⊤) : τ w = (a w : WithTop NNReal) := by
    cases ht : τ w with
    | top => exact (h ht).elim
    | coe t => rw [show a w = (τ w).untopD 0 from rfl,ht,WithTop.untopD_coe]
  have hAdapt := Kyprianou.Ch03.completedNaturalCoordinateAdaptedV1 P X F hF
  have hProg : IsStronglyProgressive F X :=
    StronglyAdapted.isStronglyProgressive_of_rightContinuous
      (fun t => (hAdapt t).stronglyMeasurable)
      (fun w t => (hR w t).mono (fun _ h => (Set.mem_Ioi.mp h).le))
  have hDet := Kyprianou.Ch03.strongMarkovDeterministicRestrictedPathV1 P F X hLevy hF
  have hJoint := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X hX.1 hR
  have hLoc : Measurable (fun w => X (a w) w) := hJoint.comp (hmA.prodMk measurable_id)
  have hZ : Measurable (fun w (r : NNReal) => X (a w+r) w-X (a w) w) :=
    measurable_pi_iff.mpr (fun r => (hJoint.comp ((hmA.add_const r).prodMk measurable_id)).sub hLoc)
  exact ⟨(hmτ (measurableSet_singleton ⊤)).compl,hLoc.neg,hZ,
    Kyprianou.Ch04.exercise49StoppedPathProductV7 F X τ hτ a ha P hX.1 hR hmA hProg hDet⟩
