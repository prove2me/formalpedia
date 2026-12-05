-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.independentAvramComponentsNoCommonPositiveJumpV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:50:32.961045+00:00
-- url     : https://prove2.me/submissions/6aa63507-34be-48d4-92fa-3c21e7b60023

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_fc.hex_4b.Thm_Kyprianou_Ch08_StageB_cadlagCylinderJumpJointMeasurableV1
import Theorems.hex_41.hex_7d.Thm_AvramDividend_Classical_avram_wave7_01_two_sign_cadlag_measurable_candidate_time_enumeration
import Theorems.hex_b4.hex_40.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_no_fixed_positive_time_jump_ae
import Theorems.hex_8c.hex_a3.Thm_Kyprianou_Ch08_StageB_independentCountableClocksAvoidFixedTimeNullEventsV1
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (n : ℕ)
    (X : Fin n → AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (hI : iIndepFun (fun i w t => (X i).X t w) P) :
    ∀ᵐ w ∂P, ∀ i j : Fin n, i ≠ j → ∀ t : ℝ≥0, 0 < t →
      (X i).X t w - Function.leftLim (fun u => (X i).X u w) t ≠ 0 →
      (X j).X t w - Function.leftLim (fun u => (X j).X u w) t = 0 := by
  obtain ⟨grid,hgrid⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  obtain ⟨pairs,hpairs⟩ := exists_surjective_nat (ℕ × ℚ)
  obtain ⟨T,hT,hC⟩ :=
    AvramDividend.Classical.avram_wave7_01_two_sign_cadlag_measurable_candidate_time_enumeration grid hgrid pairs hpairs
  let R := fun (i : Fin n) (w : Ω) => (⟨(fun t => (X i).X t w), fun t =>
    ⟨(X i).rightCont w t, by
      rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht
      · refine ⟨(X i).X 0 w,?_⟩
        have he : Iio (0 : ℝ≥0) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          (fun s => not_lt_of_ge (zero_le : 0 ≤ s))
        simp [he]
      · exact (X i).leftLim w t ht⟩⟩ : {f : ℝ≥0 → ℝ // ProbabilityTheory.IsCadlag f})
  have hm (i : Fin n) : Measurable (R i) := by
    apply Measurable.subtype_mk
    exact measurable_pi_lambda _ fun t => ((X i).adapted t).mono (F.le t) le_rfl
  let J := fun p : ℝ≥0 × {f : ℝ≥0 → ℝ // ProbabilityTheory.IsCadlag f} => p.2.1 p.1-Function.leftLim p.2.1 p.1
  have hJ : Measurable J := cadlagCylinderJumpJointMeasurableV1
  have hI' : iIndepFun R P := by
    change iIndep (fun i => MeasurableSpace.comap (R i) (inferInstance : MeasurableSpace {f : ℝ≥0 → ℝ // ProbabilityTheory.IsCadlag f})) P
    change iIndep (fun i => MeasurableSpace.comap (fun w t => (X i).X t w)
        (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))) P at hI
    have he (i : Fin n) : MeasurableSpace.comap (R i) (inferInstance : MeasurableSpace {f : ℝ≥0 → ℝ // ProbabilityTheory.IsCadlag f}) =
        MeasurableSpace.comap (fun w t => (X i).X t w) (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) := by
      change ((inferInstance : MeasurableSpace (ℝ≥0 → ℝ)).comap Subtype.val).comap (R i) = _
      rw [MeasurableSpace.comap_comp]
      rfl
    simpa only [he] using hI
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ hn => (hn hij).elim
  let P₁ := P.map (R i)
  let P₂ := P.map (R j)
  let S := fun k (f : {f : ℝ≥0 → ℝ // ProbabilityTheory.IsCadlag f}) => T k f.1
  have hS (k : ℕ) : Measurable (S k) := (hT k).comp measurable_subtype_coe
  have h0 (t : ℝ≥0) : ∀ᵐ f ∂P₂, J (t,f) = 0 := by
    have hM : MeasurableSet {f : {f : ℝ≥0 → ℝ // ProbabilityTheory.IsCadlag f} | J (t,f) = 0} :=
      measurableSet_eq_fun (hJ.comp (measurable_const.prodMk measurable_id)) measurable_const
    apply (ae_map_iff (hm j).aemeasurable hM).mpr
    rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht
    · exact Eventually.of_forall fun w => by
        change (X j).X 0 w - Function.leftLim (fun u => (X j).X u w) 0 = 0
        rw [leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from fun a => zero_le), sub_self]
    · exact AvramDividend.Classical.avram_wave5_01_actual_source_no_fixed_positive_time_jump_ae (X j) t ht
  have hProd : P.map (fun w => (R i w,R j w)) = P₁.prod P₂ :=
    (hI'.indepFun hij).map_prod_eq_prod_map_map (hm i).aemeasurable (hm j).aemeasurable
  have hNull := independentCountableClocksAvoidFixedTimeNullEventsV1 P₁ P₂ S hS J hJ h0
  have hMeas : MeasurableSet {p : {f : ℝ≥0 → ℝ // ProbabilityTheory.IsCadlag f} × {f : ℝ≥0 → ℝ // ProbabilityTheory.IsCadlag f} |
      ∀ k : ℕ, J (S k p.1,p.2) = 0} := by
    rw [show {p : {f : ℝ≥0 → ℝ // ProbabilityTheory.IsCadlag f} × {f : ℝ≥0 → ℝ // ProbabilityTheory.IsCadlag f} |
      ∀ k : ℕ, J (S k p.1,p.2) = 0} =
      ⋂ k : ℕ, {p | J (S k p.1,p.2) = 0} by ext p; simp]
    exact MeasurableSet.iInter fun k =>
      measurableSet_eq_fun (hJ.comp (((hS k).comp measurable_fst).prodMk measurable_snd)) measurable_const
  rw [← hProd, ae_map_iff ((hm i).prodMk (hm j)).aemeasurable hMeas] at hNull
  filter_upwards [hNull] with w hw
  intro _ t ht hn
  obtain ⟨k,hk⟩ := hC (fun s => (X i).X s w) ((X i).rightCont w)
    (fun s hs => tendsto_leftLim_of_tendsto ((X i).leftLim w s hs)) t ht hn
  have h := hw k
  change J (T k (fun s => (X i).X s w), R j w) = 0 at h
  rw [hk] at h
  exact h
