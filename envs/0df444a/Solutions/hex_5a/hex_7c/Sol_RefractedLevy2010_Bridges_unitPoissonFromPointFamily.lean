-- Prove2me | solution 1 for RefractedLevy2010.Bridges.unitPoissonFromPointFamily
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:43:44.120756+00:00
-- url     : https://prove2.me/submissions/ce2570de-ee31-4ce7-ace6-ab9a2a47419a

import Mathlib
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model
import Theorems.hex_04.hex_6c.Thm_ProbabilityTheory_exists_isPoissonPointFamily
import Theorems.hex_9d.hex_ab.Thm_ProbabilityTheory_map_poissonRandomMeasure_apply
import Theorems.hex_c0.hex_43.Thm_ProbabilityTheory_iIndepFun_natCast_poissonRandomMeasure_apply
import Theorems.hex_e6.hex_fd.Thm_RefractedLevy2010_Bridges_locallyFiniteCountingPathCadlag
import Theorems.hex_d1.hex_cb.Thm_RefractedLevy2010_Bridges_finitePoissonCountIsNatural

open MeasureTheory ProbabilityTheory Set Filter
open BellWilliams2001.ThresholdPolicy
open scoped ENNReal NNReal Topology Function
noncomputable section
set_option maxHeartbeats 650000

theorem solution :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → ℝ → ℝ),
      IsProbabilityMeasure P ∧ ManyServerQED.Scheduling.IsPoissonProcess P N 1 := by
  classical
  obtain ⟨Ω,mΩ,P,K,J,hP,hJ⟩ := exists_isPoissonPointFamily (volume : Measure ℝ)
  letI := mΩ
  letI := hP
  let M (ω : Ω) := poissonRandomMeasure K J ω
  have hMeas (A : Set ℝ) (hA : MeasurableSet A) : Measurable (fun ω => M ω A) :=
    measurable_poissonRandomMeasure_apply hJ.measurable_count hJ.measurable_point hA
  let Good := {ω : Ω | ∀ n : ℕ, M ω (Ioc 0 (n:ℝ)) < ⊤}
  have hGood : MeasurableSet Good := by
    convert MeasurableSet.iInter (fun n : ℕ => measurableSet_lt (hMeas (Ioc 0 (n:ℝ))
      measurableSet_Ioc) (measurable_const : Measurable (fun _ : Ω => (⊤ : ℝ≥0∞)))) using 1
    ext ω
    simp [Good]
  have hVol (s t : ℝ) : volume (Ioc s t) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hGoodAE : ∀ᵐ ω ∂P, ω ∈ Good :=
    ae_all_iff.mpr fun n => ae_poissonRandomMeasure_apply_lt_top hJ measurableSet_Ioc (hVol 0 n)
  have hFinite (ω : Ω) (hw : ω∈Good) (t : ℝ) : M ω (Ioc 0 t) < ⊤ := by
    obtain ⟨n,hn⟩ := exists_nat_ge t
    exact (measure_mono (Ioc_subset_Ioc_right hn)).trans_lt (hw n)
  let N (ω : Ω) (t : ℝ) := if ω∈Good then (M ω (Ioc 0 t)).toReal else 0
  have hInc (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      (fun ω => N ω t-N ω s) =ᵐ[P] fun ω => (M ω (Ioc s t)).toReal := by
    filter_upwards [hGoodAE] with ω hw
    simp only [N,if_pos hw]
    have H : (M ω).real (Ioc 0 t)=(M ω).real (Ioc 0 s)+(M ω).real (Ioc s t) := by
      rw [← Ioc_union_Ioc_eq_Ioc hs hst]
      exact measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hFinite ω hw s).ne
        ((measure_mono (Ioc_subset_Ioc_left hs)).trans_lt (hFinite ω hw t)).ne
    change (M ω).real (Ioc 0 t) - (M ω).real (Ioc 0 s) = (M ω).real (Ioc s t)
    linarith
  refine ⟨Ω,mΩ,P,N,hP,⟨zero_le_one,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro ω; simp [N]
  · intro ω t ht
    by_cases h : ω∈Good
    · obtain ⟨n,hn⟩ := RefractedLevy2010.Bridges.finitePoissonCountIsNatural
        K J ω (Ioc 0 t) measurableSet_Ioc (hFinite ω h t)
      exact ⟨n,by simp only [N,if_pos h,M] at hn ⊢; rw [hn,ENNReal.toReal_natCast]⟩
    · exact ⟨0,by simp [N,h]⟩
  · intro ω s hs t ht hst
    by_cases h : ω∈Good
    · simp only [N,if_pos h]
      exact ENNReal.toReal_mono (hFinite ω h t).ne (measure_mono (Ioc_subset_Ioc_right hst))
    · simp [N,h]
  · intro ω
    by_cases h : ω∈Good
    · simpa only [N,if_pos h] using
        RefractedLevy2010.Bridges.locallyFiniteCountingPathCadlag (M ω) (hFinite ω h)
    · simp only [N,if_neg h]
      exact ⟨fun _ _ => continuousWithinAt_const,fun _ _ => ⟨0,tendsto_const_nhds⟩⟩
  · intro t
    exact (hMeas _ measurableSet_Ioc).ennreal_toReal.ite hGood measurable_const
  · intro m s hs hm
    let I (j : Fin m) := Ioc (s j.castSucc) (s j.succ)
    have hDj : Pairwise (Disjoint on I) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h|h
      · exact Ioc_disjoint_Ioc_of_le (hm (show i.succ ≤ j.castSucc from h))
      · exact (Ioc_disjoint_Ioc_of_le (hm (show j.succ ≤ i.castSucc from h))).symm
    have hR := iIndepFun_natCast_poissonRandomMeasure_apply hJ
      (A := I) (fun _ => measurableSet_Ioc) (fun j => hVol _ _) hDj
    apply hR.congr
    intro j
    exact (hInc _ _ (hs.trans (hm (Fin.zero_le _))) (hm (Fin.castSucc_le_succ _))).symm
  · intro s t hs hst j
    have hL := map_poissonRandomMeasure_apply hJ (A := Ioc s t) measurableSet_Ioc (hVol s t)
    have hH := congrArg (Measure.map ENNReal.toReal) hL
    change (P.map (fun ω => M ω (Ioc s t))).map ENNReal.toReal =
      ((poissonMeasure (volume (Ioc s t)).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)).map ENNReal.toReal at hH
    have hReal : Measurable ENNReal.toReal := measurable_id.ennreal_toReal
    rw [Measure.map_map hReal (hMeas (Ioc s t) measurableSet_Ioc),
      Measure.map_map hReal (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞))] at hH
    have hEq : ENNReal.toReal ∘ (Nat.cast : ℕ → ℝ≥0∞) = (Nat.cast : ℕ → ℝ) := by
      funext n
      simp
    have hv : ((volume (Ioc s t)).toNNReal) = (t-s).toNNReal := by
      rw [Real.volume_Ioc]
      rfl
    rw [hEq,hv] at hH
    rw [one_mul]
    have H := congrArg (fun μ : Measure ℝ => μ {(j:ℝ)}) hH
    simp only [Measure.map_apply (hReal.comp (hMeas (Ioc s t) measurableSet_Ioc))
        (measurableSet_singleton (j:ℝ)),
      Measure.map_apply (measurable_of_countable (Nat.cast : ℕ → ℝ)) (measurableSet_singleton (j:ℝ))] at H
    have hJ' : (Nat.cast : ℕ → ℝ) ⁻¹' {(j:ℝ)} = {j} := by ext n; simp
    rw [hJ'] at H
    let A : Set Ω := {ω | N ω t-N ω s=(j:ℝ)}
    let B : Set Ω := (ENNReal.toReal ∘ fun ω => M ω (Ioc s t)) ⁻¹' {(j:ℝ)}
    have hAB : A =ᵐ[P] B := by
      filter_upwards [hInc s t hs hst] with w hw
      apply propext
      show (N w t-N w s=(j:ℝ)) ↔ (M w (Ioc s t)).toReal=(j:ℝ)
      rw [hw]
    have hμAB : P A = P B := measure_congr hAB
    change P A = (poissonMeasure (t-s).toNNReal) {j}
    rw [hμAB]
    exact H
