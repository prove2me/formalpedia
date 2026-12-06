-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.oldNovikovShiryaevWithoutClockMeasurabilityFalse
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:04:05.421095+00:00
-- url     : https://prove2.me/submissions/794319fb-96ab-4c02-b9e5-6ad10f19f074

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_3d.hex_57.Def_Kyprianou_Ch09_ClockCountermodel

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators

namespace Kyprianou.Ch09.ClockCountermodel

def X (t : ℝ≥0) (_ : Unit) : ℝ := t

private theorem drift_levy :
    letI : MeasurableSpace Unit := ⊥
    LevyFoundations.IsLevyProcess X (Measure.dirac ()) := by
  letI : MeasurableSpace Unit := ⊥
  let P : Measure Unit := Measure.dirac ()
  refine ⟨by funext w; simp [X], ?_, ?_, ?_⟩
  · intro n t ht
    apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro S sets hs
    let c := fun i : Fin n => (t i.succ : ℝ) - (t i.castSucc : ℝ)
    change P (⋂ i ∈ S, (fun _ : Unit => c i) ⁻¹' sets i) =
      ∏ i ∈ S, P ((fun _ : Unit => c i) ⁻¹' sets i)
    by_cases hall : ∀ i ∈ S, c i ∈ sets i
    · have hpre : ∀ i ∈ S, (fun _ : Unit => c i) ⁻¹' sets i = univ := by
        intro i hi
        ext w
        simp [hall i hi]
      have hI : (⋂ i ∈ S, (fun _ : Unit => c i) ⁻¹' sets i) = univ := by
        ext w
        simpa using hall
      rw [hI]
      simp only [measure_univ]
      exact (Finset.prod_eq_one fun i hi => by rw [hpre i hi, measure_univ]).symm
    · push_neg at hall
      obtain ⟨i, hi, hni⟩ := hall
      have hpre : (fun _ : Unit => c i) ⁻¹' sets i = ∅ := by
        ext w
        simp [hni]
      have hI : (⋂ i ∈ S, (fun _ : Unit => c i) ⁻¹' sets i) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun w hw =>
          hni ((mem_iInter.mp (mem_iInter.mp hw i)) hi)
      rw [hI, measure_empty]
      exact (Finset.prod_eq_zero hi (by rw [hpre, measure_empty])).symm
  · intro s h
    change IdentDistrib (fun _ : Unit => ((s + h : ℝ≥0) : ℝ) - s)
      (fun _ : Unit => (h : ℝ) - ((0 : ℝ≥0) : ℝ)) P P
    simp only [NNReal.coe_add, add_sub_cancel_left, NNReal.coe_zero, sub_zero]
    exact IdentDistrib.refl measurable_const.aemeasurable
  · refine ae_of_all _ fun w t => ?_
    exact ⟨NNReal.continuous_coe.continuousWithinAt, (t : ℝ),
      NNReal.continuous_coe.continuousWithinAt⟩

theorem drift_source :
    letI : MeasurableSpace Unit := ⊥
    B1.SourceModel (Measure.dirac ()) X
      (⊥ : Filtration ℝ≥0 (⊥ : MeasurableSpace Unit)) := by
  letI : MeasurableSpace Unit := ⊥
  refine ⟨drift_levy, ?_, ?_⟩
  · intro t
    change (⊥ : MeasurableSpace Unit) = PerfCorrMSQ.natFiltr X t ⊔ _
    apply le_antisymm bot_le
    apply sup_le
    · apply iSup₂_le
      intro i hi
      exact measurable_const.comap_le
    · apply MeasurableSpace.generateFrom_le
      intro A hA
      by_cases h : () ∈ A
      · have hAu : A = univ := by ext w; cases w; simp [h]
        simpa [hAu] using (@MeasurableSet.univ Unit (⊥ : MeasurableSpace Unit))
      · have hAe : A = ∅ := by ext w; cases w; simp [h]
        simpa [hAe] using (@MeasurableSet.empty Unit (⊥ : MeasurableSpace Unit))
  · intro t
    change (⊥ : MeasurableSpace Unit) = ⨅ s ∈ Ioi t, ⊥
    apply le_antisymm bot_le
    exact iInf₂_le (f := fun (s : ℝ≥0) (_ : s ∈ Ioi t) => (⊥ : MeasurableSpace Unit))
      (t + 1) (by simp)

theorem horizon : B1.ExponentialHorizon ν 1 clock :=
  Or.inr ⟨zero_lt_one, fun t => by simpa only [neg_one_mul] using clock_tail t⟩

private theorem finite_sup (s : ℝ≥0) (w : Unit) :
    B1.pathSupAt X (↑s) w = (s : ℝ) := by
  unfold B1.pathSupAt
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact ⟨(s : ℝ), s, (show (s : WithTop ℝ≥0) ≤ ↑s from le_rfl), rfl⟩
  · rintro b ⟨z, hz, rfl⟩
    exact NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp hz)
  · intro y hy
    exact ⟨(s : ℝ), ⟨s, (show (s : WithTop ℝ≥0) ≤ ↑s from le_rfl), rfl⟩, hy⟩

theorem observed_sup (w : Unit) (η : Space) : B1.pathSupAt X (clock η) w = observed η := by
  unfold clock observed
  split
  · exact finite_sup _ _
  · exact finite_sup _ _

end Kyprianou.Ch09.ClockCountermodel
open Kyprianou.Ch09.ClockCountermodel

theorem solution : ¬ Kyprianou.Ch09.novikovShiryaevOptimalStopping := by
  letI m : MeasurableSpace Unit := ⊥
  let P : Measure Unit := Measure.dirac ()
  let F : Filtration ℝ≥0 m := ⊥
  let jump : Measure ℝ := 0
  have hj : Kyprianou.Ch09.B1.IsJumpMeasureFor P X jump := by
    refine ⟨by simp [jump], by simp [jump], 1, 0, le_rfl, ?_⟩
    intro θ
    refine ⟨by simp [jump], ?_⟩
    intro t
    simp [P, X, jump]
    congr 1
    ring
  have hm : Kyprianou.Ch09.B1.PositiveJumpMoment jump 1 := by
    simp [Kyprianou.Ch09.B1.PositiveJumpMoment, IntegrableOn, jump]
  intro h
  obtain ⟨Q, hQ, _⟩ := h P ν F X clock jump 1 1 drift_source hj le_rfl zero_lt_one hm horizon
  let Y := Kyprianou.Ch09.B1.expMaximum X clock
  have hder : (Q 1).derivative = 1 := by
    simpa [hQ.1] using hQ.2.1 0 Nat.one_pos
  let D := Q 1 - Polynomial.X
  have hD0 : D.derivative = 0 := by
    simp [D, hder]
  have hD := Polynomial.eq_C_of_derivative_eq_zero hD0
  have hEval (w : Unit × Space) : (Q 1).eval (Y w) - D.coeff 0 = Y w := by
    have he := congrArg (fun p : Polynomial ℝ => p.eval (Y w)) hD
    change ((Q 1) - Polynomial.X).eval (Y w) = (Polynomial.C (D.coeff 0)).eval (Y w) at he
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at he
    linarith
  have hMax : AEMeasurable Y (P.prod ν) :=
    ((hQ.2.2 1 le_rfl le_rfl).1.aemeasurable.sub aemeasurable_const).congr
      (Eventually.of_forall hEval)
  have hObs : AEMeasurable (fun p : Unit × Space => observed p.2) (P.prod ν) :=
    hMax.congr (Eventually.of_forall fun p => observed_sup p.1 p.2)
  dsimp only [P] at hObs
  rw [Measure.dirac_prod] at hObs
  have hone : AEMeasurable observed ν :=
    hObs.comp_aemeasurable (measurable_const.prodMk measurable_id).aemeasurable
  exact not_aemeasurable_exp_observed (Real.continuous_exp.measurable.comp_aemeasurable hone.neg)
