-- Prove2me | solution 1 for Kyprianou.Ch06.inverseLocalTimeStoppingTimes
-- status  : ACCEPTED   (disprove)
-- author  : @WillR
-- created : 2026-11-27T12:05:09.372522+00:00
-- url     : https://prove2.me/submissions/2d95510e-d69f-40dc-81c9-299e302ce1b7

import Mathlib
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set Kyprianou.Ch06 Classical
open scoped NNReal ENNReal
set_option autoImplicit false
noncomputable section
private abbrev W := ℝ
private def good : W := 2
local instance : MeasurableSpace W := ⊤
local instance : MeasurableSingletonClass W := ⟨fun _ => trivial⟩
@[instance_reducible] private def ccSpace : MeasurableSpace W where
  MeasurableSet' A := A.Countable ∨ Aᶜ.Countable
  measurableSet_empty := Or.inl countable_empty
  measurableSet_compl A h := by simpa only [compl_compl] using h.symm
  measurableSet_iUnion A h := by
    by_cases ha : ∀ n, (A n).Countable
    · exact Or.inl (countable_iUnion ha)
    · obtain ⟨n, hn⟩ := not_forall.mp ha
      exact Or.inr ((h n).resolve_left hn |>.mono (compl_subset_compl.mpr (subset_iUnion A n)))
@[instance_reducible] private def F : NNReal → MeasurableSpace W := fun _ => ccSpace
private def X : NNReal → W → ℝ := fun _ _ => 0
private def P : Measure W := Measure.dirac good
local instance : IsProbabilityMeasure P := by unfold P; infer_instance
private def L (t : NNReal) (w : W) : NNReal :=
  if w = good then t else if w = (t : ℝ) ∧ w ∈ Icc 0 1 then 3 else 0
private theorem L_good (t : NNReal) : L t good = t := by simp [L]
private theorem adapt (t : NNReal) : @Measurable W NNReal (F t) inferInstance (L t) := by
  let _ : MeasurableSpace W := ccSpace
  let _ : MeasurableSingletonClass W := ⟨fun x => Or.inl (countable_singleton x)⟩
  apply (measurable_const : Measurable (fun _ : W => (0 : NNReal))).measurable_of_countable_ne
  apply ((countable_singleton good).union (countable_singleton (t : ℝ))).mono
  intro w hw
  by_contra hn
  exact hw (by simp [L, show w ≠ good from fun h => hn (Or.inl h),
    show w ≠ (t : ℝ) from fun h => hn (Or.inr h)])
private theorem a_max_zero (t : NNReal) (w : W) : runningMaximum X t w = 0 := by
  unfold runningMaximum X; rw [(show (Icc (0 : NNReal) t).Nonempty from ⟨0, le_rfl, zero_le⟩).image_const, csSup_singleton]
private theorem support : HasLocalTimeSupportAtMaximum X L good := by
  let f : StieltjesFunction NNReal :=
    ⟨fun t => (t : ℝ), fun _ _ h => h, fun _ => continuous_subtype_val.continuousWithinAt⟩
  refine ⟨f, fun t => by simp [f, L_good], ?_⟩
  have hc : MaximumContactTimes X good = univ := by ext t; simp [MaximumContactTimes, X, a_max_zero]
  simp only [hc, closure_univ, L_good, NNReal.coe_zero, ENNReal.ofReal_zero, zero_smul, add_zero]
  apply eq_univ_iff_forall.mpr
  intro t; rw [Measure.mem_support_iff_forall]; intro U hU
  obtain ⟨u, htu, hu⟩ := exists_Ico_subset_of_mem_nhds hU (exists_gt t)
  obtain ⟨v, htv, hvu⟩ := exists_between htu
  apply lt_of_lt_of_le _ (measure_mono (show Ioc t v ⊆ U from fun _ hx => hu ⟨hx.1.le, hx.2.trans_lt hvu⟩))
  rw [f.measure_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr htv)
private theorem regular : IsRegularFor P X 0 (Ici 0) := by
  apply Measure.dirac_apply_of_mem; change firstEntranceTime X 0 (Ici 0) good = 0
  simp only [firstEntranceTime, X, add_zero, mem_Ici, le_refl, and_true]
  change sInf ((fun t : NNReal => (t : WithTop NNReal)) '' Ioi 0) = 0
  rw [← WithTop.coe_sInf' (show (Ioi (0 : NNReal)).Nonempty from ⟨1, by norm_num⟩) (OrderBot.bddBelow _), csInf_Ioi]
  rfl
private theorem regen : LocalTimeRegeneration P F X L := by
  intro T _ _ A _ B _
  have he (ht : T good ≠ ⊤) : ShiftedLocalTimeTriple X L T good = OriginalLocalTimeTriple X L good := by
    funext u; simp [ShiftedLocalTimeTriple, OriginalLocalTimeTriple, ht, X, drawdown, a_max_zero, L_good]
  by_cases ht : T good = ⊤
  · simp [P, Set.indicator, ht]
  · simp [P, Set.indicator, ht, he ht]; split_ifs <;> simp_all
private theorem adm : IsAdmissibleLocalTimeAtMaximum P F X L := by
  refine ⟨⟨fun _ _ _ => le_rfl, fun _ => le_top⟩, ?_, adapt, ?_, ?_, regen, ?_, ?_⟩
  · intro t
    let _ : Nonempty {u : NNReal // t < u} := ⟨⟨t + 1, by simp⟩⟩
    change ccSpace = ⨅ _ : {u : NNReal // t < u}, ccSpace; simp
  · change ∀ᵐ w ∂Measure.dirac good, _
    rw [ae_dirac_eq]
    change (∀ t : NNReal, ContinuousWithinAt (fun u => L u good) (Ici t) t) ∧ Monotone (fun t => L t good) ∧ _
    simp only [L_good]; exact ⟨fun _ => (continuous_id : Continuous (fun u : NNReal => u)).continuousWithinAt, fun _ _ h => h, support⟩
  · exact ⟨1, by change 0 < Measure.dirac good _; rw [Measure.dirac_apply_of_mem (by simp [L_good])]; norm_num⟩
  · intro _; change ∀ᵐ w ∂Measure.dirac good, _
    rw [ae_dirac_eq]
    change Continuous (fun t : NNReal => L t good) ∧ L 0 good = 0
    simp only [L_good]; exact ⟨continuous_id, trivial⟩
  · intro hi; exact (zero_ne_one (hi ▸ regular : (0 : ℝ≥0∞) = 1)).elim
private theorem stop_event : {w | inverseLocalTime L 2 w ≤ (1 : WithTop NNReal)} = Icc 0 1 := by
  ext w; simp only [Set.mem_ofPred_eq]
  constructor
  · intro h; by_contra hn
    have hle : (2 : WithTop NNReal) ≤ inverseLocalTime L 2 w := by
      apply le_sInf; rintro _ ⟨t, ht, rfl⟩
      have hh : L t w ≤ t := by by_cases hw : w = good <;> simp [L, hw, hn]
      exact WithTop.coe_le_coe.mpr (le_trans ht.le hh)
    exact (by norm_num : ¬(2 : WithTop NNReal) ≤ 1) (hle.trans h)
  · intro h
    let t : NNReal := ⟨w, h.1⟩
    have hw : w ≠ good := by intro he; have := h.2; norm_num [he, good] at this
    exact le_trans (sInf_le ⟨t, by change 2 < L t w; have ht : (t : ℝ) = w := rfl; norm_num [L, hw, ht, h], rfl⟩) (WithTop.coe_le_coe.mpr h.2)
theorem solution : ¬ (∀ {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (_hL : IsAdmissibleLocalTimeAtMaximum P F X L), ∀ s : NNReal,
    IsStopTime F (fun omega => inverseLocalTime L s omega) ∧
    IsStopTime F (fun omega => inverseLocalTimeLeft L s omega)) := by
  intro h
  have hm := (h P F X L adm 2).1 1
  change @MeasurableSet W (F 1) {w | inverseLocalTime L 2 w ≤ (1 : WithTop NNReal)} at hm
  rw [stop_event] at hm
  change (Icc (0 : ℝ) 1).Countable ∨ (Icc (0 : ℝ) 1)ᶜ.Countable at hm
  rcases hm with hc | hc
  · norm_num at hc
  · have := hc.mono (show Ioo (1 : ℝ) 2 ⊆ (Icc 0 1)ᶜ from fun _ hx h => (not_lt_of_ge h.2) hx.1)
    norm_num at this
end
