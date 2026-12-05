-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.actual_down_overshoot_clock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:53:18.98931+00:00
-- url     : https://prove2.me/submissions/9ca0e9d5-afbc-46d1-bb30-63c6a46ec44e

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_f5.hex_69.Thm_Kyprianou_Ch08_StageB_sourceCompletedNaturalGOUFiltrationV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_ca.hex_2f.Thm_Kyprianou_Ch08_StageB_finite_positive_first_contact_in_closure
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

/-- The raw first lower clock is a stopping time on the completed source model;
    its stopped reserve is measurable and nonpositive on finite downcrossings. -/
theorem solution (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [P.IsComplete] (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ) (x : ℝ) :
    let τ := tauMinus (shifted D.X x) 0
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    let ξ : Ω → ℝ := fun w => x + D.X (r w) w
    (∃ F : Filtration ℝ≥0 m, HasCompletedNaturalFiltration P D F ∧ MeasureTheory.IsStoppingTime F τ) ∧
    Measurable τ ∧ Measurable ξ ∧
    (∀ᵐ w ∂P, τ w ≠ ⊤ → ξ w ≤ 0) ∧ τ = tauMinus D.X (-x) := by
  intro τ r ξ
  obtain ⟨F,hF,_,hNull,hPast⟩ := sourceCompletedNaturalGOUFiltrationV1 Ω P D
  haveI : F.IsRightContinuous :=
    Kyprianou.Ch03.completedNaturalLevyFiltrationRightContinuous P D.X D.levy F hF
  let Y : ℝ≥0 → Ω → ℝ := shifted D.X x
  let N : ℝ≥0 → Ω → ℝ := fun t w => -Y t w
  have hτEq : tauPlus N 0 = τ := by
    funext ω
    change tauPlus N 0 ω = tauMinus Y 0 ω
    unfold tauPlus tauMinus
    congr 1
    ext s
    simp only [mem_ofPred_eq,N,neg_pos]
  have hτ : MeasureTheory.IsStoppingTime F τ := by
    rw [← hτEq]
    exact strictPassageStoppingTimeWithPastNullSetsV1 P F N 0
      (fun s t h => (measurable_const.add (hPast s t h)).neg) hNull
      (D.levy.cadlag_ae.mono fun ω h t => (continuousWithinAt_const.add (h t).1).neg)
  have htm := hτ.measurable'
  have hr : Measurable r := (WithTop.measurable_untopD 0).comp htm
  obtain ⟨F',A,hAX,_⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  have hJ := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation
    A.X (fun _ => A.adapted.measurable) A.rightCont
  have hmA : Measurable (fun w => x + A.X (r w) w) :=
    measurable_const.add (hJ.comp (hr.prodMk measurable_id))
  have hm : Measurable ξ := (hmA.aemeasurable.congr (hAX.mono fun w hw => by simp [ξ,hw])).nullMeasurable.measurable_of_complete
  have hneg : ∀ᵐ w ∂P, τ w ≠ ⊤ → ξ w ≤ 0 := by
    filter_upwards [D.levy.cadlag_ae] with w hw
    intro hfin
    have hF : τ w = ((r w : ℝ≥0) : WithTop ℝ≥0) := by
      obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hfin
      unfold r
      rw [← hs,WithTop.untopD_coe]
    have h := finite_positive_first_contact_in_closure (fun t => Y t w) (Iio 0)
      (r w) (continuousWithinAt_const.add (hw (r w)).1) hF
    simpa only [closure_Iio,mem_Iic,Y,shifted,ξ] using h
  refine ⟨⟨F,hF,hτ⟩,htm,hm,hneg,?_⟩
  funext w
  unfold τ tauMinus shifted
  congr 1
  ext t
  simp only [mem_ofPred_eq]
  constructor <;> rintro ⟨u,hu,ht,hv⟩ <;> exact ⟨u,hu,ht,by linarith⟩
