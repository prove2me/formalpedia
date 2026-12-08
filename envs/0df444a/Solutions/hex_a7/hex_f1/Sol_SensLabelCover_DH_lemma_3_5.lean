-- Prove2me | solution 1 for SensLabelCover.DH.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:59:29.540676+00:00
-- url     : https://prove2.me/submissions/a5315e82-a27f-494f-b233-15d78d34deac

import Mathlib
import Definitions.hex_51.hex_46.Def_SensLabelCover_DH_ThresholdSelection

open MeasureTheory

namespace Sol
open SensLabelCover.DH

lemma sel_some {R : ℕ} (q : Fin R → ℝ) (θ : ℝ) (i : Fin R) :
    select q θ = some i ↔ θ ≤ q i ∧ ∀ j < i, q j < θ := by
  unfold select
  split_ifs with h
  · rw [Option.some_inj]
    constructor
    · rintro rfl
      have hm := Finset.min'_mem (Finset.univ.filter (fun i => θ ≤ q i))
        (by obtain ⟨i, hi⟩ := h; exact ⟨i, by simp [hi]⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      refine ⟨hm, fun j hj => ?_⟩
      by_contra hc
      have := Finset.min'_le (Finset.univ.filter (fun i => θ ≤ q i)) j
        (by simp [not_lt.1 hc])
      exact absurd hj (not_lt.2 this)
    · rintro ⟨h1, h2⟩
      apply le_antisymm
      · exact Finset.min'_le _ _ (by simp [h1])
      · apply Finset.le_min'
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        by_contra hc
        exact absurd hj (not_le.2 (h2 j (not_le.1 hc)))
  · exact iff_of_false (by simp) (fun hh => h ⟨i, hh.1⟩)

lemma sel_none {R : ℕ} (q : Fin R → ℝ) (θ : ℝ) :
    select q θ = none ↔ ∀ j, q j < θ := by
  unfold select
  split_ifs with h
  · exact iff_of_false (by simp)
      (fun hall => by obtain ⟨i, hi⟩ := h; exact absurd hi (not_le.2 (hall i)))
  · exact iff_of_true rfl (fun j => not_le.1 (fun hj => h ⟨j, hj⟩))

lemma sel_eq_of {R : ℕ} (q q' : Fin R → ℝ) (θ : ℝ) (h : ∀ i, θ ≤ q i ↔ θ ≤ q' i) :
    select q θ = select q' θ := by
  have hlt : ∀ i, q i < θ ↔ q' i < θ := fun i => by
    rw [← not_le, ← not_le, h i]
  rcases hs : select q θ with _ | i
  · symm
    rw [sel_none] at hs ⊢
    exact fun j => (hlt j).1 (hs j)
  · symm
    rw [sel_some] at hs ⊢
    exact ⟨(h i).1 hs.1, fun j hj => (hlt j).1 (hs.2 j hj)⟩

lemma meas_sel {R : ℕ} (q : Fin R → ℝ) (k : Option (Fin R)) :
    MeasurableSet {θ | select q θ = k} := by
  cases k with
  | none =>
    have : {θ | select q θ = none} = ⋂ j, Set.Ioi (q j) := by
      ext θ; simp [sel_none]
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_Ioi
  | some i =>
    have : {θ | select q θ = some i} = Set.Iic (q i) ∩ ⋂ j, ⋂ (_ : j < i), Set.Ioi (q j) := by
      ext θ; simp [sel_some]
    rw [this]
    exact measurableSet_Iic.inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_Ioi)

lemma diff_sub {R : ℕ} (J : Set ℝ) (q q' : Fin R → ℝ) :
    {θ | select q θ ≠ select q' θ} ∩ J ⊆
      ⋃ i ∈ crossingSet J q q', Set.Ioc (min (q i) (q' i)) (max (q i) (q' i)) := by
  rintro θ ⟨hne, hJ⟩
  by_contra hc
  apply hne
  apply sel_eq_of
  intro i
  by_contra hi
  apply hc
  have hmem : min (q i) (q' i) < θ ∧ θ ≤ max (q i) (q' i) := by
    rw [min_lt_iff, le_max_iff]
    by_cases h1 : θ ≤ q i
    · have h2 : ¬ θ ≤ q' i := fun h2 => hi ⟨fun _ => h2, fun _ => h1⟩
      exact ⟨Or.inr (not_le.1 h2), Or.inl h1⟩
    · have h2 : θ ≤ q' i := by
        by_contra h2
        exact hi ⟨fun a => absurd a h1, fun a => absurd a h2⟩
      exact ⟨Or.inl (not_le.1 h1), Or.inr h2⟩
  refine Set.mem_iUnion₂.2 ⟨i, ?_, hmem⟩
  unfold crossingSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨θ, ⟨hmem.1.le, hmem.2⟩, hJ⟩

lemma vol_diff {R : ℕ} (J : Set ℝ) (q q' : Fin R → ℝ) :
    volume ({θ | select q θ ≠ select q' θ} ∩ J) ≤
      ∑ i ∈ crossingSet J q q', ENNReal.ofReal |q i - q' i| := by
  refine (measure_mono (diff_sub J q q')).trans ((measure_biUnion_finset_le _ _).trans ?_)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.volume_Ioc]
  congr 1
  rcases le_total (q i) (q' i) with h | h
  · rw [min_eq_left h, max_eq_right h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]

lemma prob_diff {R : ℕ} (J : Set ℝ) (w : ℝ) (hw : 0 < w) (q q' : Fin R → ℝ) :
    thresholdProb J w {θ | select q θ ≠ select q' θ} ≤
      (1 / w) * ∑ i ∈ crossingSet J q q', |q i - q' i| := by
  unfold thresholdProb
  rw [div_eq_mul_one_div, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := vol_diff J q q'
  have hfin : (∑ i ∈ crossingSet J q q', ENNReal.ofReal |q i - q' i|) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => ENNReal.ofReal_ne_top
  calc (volume ({θ | select q θ ≠ select q' θ} ∩ J)).toReal
      ≤ (∑ i ∈ crossingSet J q q', ENNReal.ofReal |q i - q' i|).toReal :=
        ENNReal.toReal_mono hfin h
    _ = ∑ i ∈ crossingSet J q q', |q i - q' i| := by
        rw [ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)]
        exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal (abs_nonneg _)

lemma vol_ne_top (J : Set ℝ) (w : ℝ) (hJw : volume J = ENNReal.ofReal w) (S : Set ℝ) :
    volume (S ∩ J) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [hJw]; exact ENNReal.ofReal_ne_top)
    (measure_mono Set.inter_subset_right)

lemma prob_nonneg (J : Set ℝ) (w : ℝ) (hw : 0 < w) (S : Set ℝ) : 0 ≤ thresholdProb J w S :=
  div_nonneg ENNReal.toReal_nonneg hw.le

lemma prob_le_one (J : Set ℝ) (w : ℝ) (hw : 0 < w) (hJw : volume J = ENNReal.ofReal w)
    (S : Set ℝ) : thresholdProb J w S ≤ 1 := by
  unfold thresholdProb
  rw [div_le_one hw]
  have := ENNReal.toReal_mono (by rw [hJw]; exact ENNReal.ofReal_ne_top)
    (measure_mono (μ := volume) (Set.inter_subset_right : S ∩ J ⊆ J))
  rwa [hJw, ENNReal.toReal_ofReal hw.le] at this

lemma off_sum {R : ℕ} (J : Set ℝ) (w : ℝ) (hw : 0 < w) (hJw : volume J = ENNReal.ofReal w)
    (hJm : MeasurableSet J) (q q' : Fin R → ℝ) :
    ∑ kk : Option (Fin R) × Option (Fin R),
        (if kk.1 ≠ kk.2 then
          thresholdProb J w {θ | select q θ = kk.1 ∧ select q' θ = kk.2} else 0) ≤
      thresholdProb J w {θ | select q θ ≠ select q' θ} := by
  rw [← Finset.sum_filter]
  unfold thresholdProb
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hw.le
  rw [← ENNReal.toReal_sum (fun kk _ => vol_ne_top J w hJw _)]
  apply ENNReal.toReal_mono (vol_ne_top J w hJw _)
  rw [← measure_biUnion_finset]
  · apply measure_mono
    intro θ hθ
    obtain ⟨kk, hkk, ⟨h1, h2⟩, hJ⟩ := Set.mem_iUnion₂.1 hθ
    refine ⟨?_, hJ⟩
    show select q θ ≠ select q' θ
    rw [h1, h2]
    exact (Finset.mem_filter.1 hkk).2
  · intro a _ b _ hab
    refine Set.disjoint_left.2 ?_
    rintro θ ⟨⟨h1, h2⟩, _⟩ ⟨⟨h3, h4⟩, _⟩
    exact hab (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
  · intro kk _
    exact ((meas_sel q kk.1).inter (meas_sel q' kk.2)).inter hJm

end Sol

open MeasureTheory in
open SensLabelCover.DH in
theorem solution (J : Set ℝ) (w : ℝ) (hw : 0 < w) (hJ : J.OrdConnected)
    (hJ01 : J ⊆ Set.Icc 0 1) (hJw : volume J = ENNReal.ofReal w) {R : ℕ} (q q' : Fin R → ℝ)
    (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (hq' : ∀ i, q' i ∈ Set.Icc (0 : ℝ) 1) :
    thresholdProb J w {θ | select q θ ≠ select q' θ} ≤
        (1 / w) * ∑ i ∈ crossingSet J q q', |q i - q' i| ∧
      ∀ (Alph : Type) [Fintype Alph] [DecidableEq Alph] (N : ℕ), 0 < N →
        ∀ z z' : Option (Fin R) → (Fin N → Alph), z' none = z none →
          ∑ kk : Option (Fin R) × Option (Fin R),
              thresholdProb J w {θ | select q θ = kk.1 ∧ select q' θ = kk.2} *
                (hammingDist (z kk.1) (z' kk.2) : ℝ) ≤
            ∑ i : Fin R, (hammingDist (z (some i)) (z' (some i)) : ℝ) +
              ((N : ℝ) / w) * ∑ i ∈ crossingSet J q q', |q i - q' i| := by
  refine ⟨Sol.prob_diff J w hw q q', ?_⟩
  intro Alph _ _ N hN z z' hz
  have hham : ∀ kk : Option (Fin R) × Option (Fin R),
      (hammingDist (z kk.1) (z' kk.2) : ℝ) ≤ N := fun kk => by
    have := (hammingDist_le_card_fintype (x := z kk.1) (y := z' kk.2))
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hterm : ∀ kk : Option (Fin R) × Option (Fin R),
      thresholdProb J w {θ | select q θ = kk.1 ∧ select q' θ = kk.2} *
          (hammingDist (z kk.1) (z' kk.2) : ℝ) ≤
        (if kk.1 = kk.2 then (hammingDist (z kk.1) (z' kk.2) : ℝ) else 0) +
          (N : ℝ) * (if kk.1 ≠ kk.2 then
            thresholdProb J w {θ | select q θ = kk.1 ∧ select q' θ = kk.2} else 0) := by
    intro kk
    have hP0 := Sol.prob_nonneg J w hw {θ | select q θ = kk.1 ∧ select q' θ = kk.2}
    have hP1 := Sol.prob_le_one J w hw hJw {θ | select q θ = kk.1 ∧ select q' θ = kk.2}
    have hh0 : (0 : ℝ) ≤ hammingDist (z kk.1) (z' kk.2) := Nat.cast_nonneg _
    by_cases h : kk.1 = kk.2
    · rw [if_pos h, if_neg (not_not.2 h), mul_zero, add_zero]
      exact mul_le_of_le_one_left hh0 hP1
    · rw [if_neg h, if_pos h, zero_add, mul_comm]
      exact mul_le_mul_of_nonneg_right (hham kk) hP0
  have h1 : ∑ kk : Option (Fin R) × Option (Fin R),
      (if kk.1 = kk.2 then (hammingDist (z kk.1) (z' kk.2) : ℝ) else 0) =
      ∑ i : Fin R, (hammingDist (z (some i)) (z' (some i)) : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [Fintype.sum_option, hz]
  have h2 := (Sol.off_sum J w hw hJw hJ.measurableSet q q').trans (Sol.prob_diff J w hw q q')
  calc ∑ kk : Option (Fin R) × Option (Fin R),
        thresholdProb J w {θ | select q θ = kk.1 ∧ select q' θ = kk.2} *
          (hammingDist (z kk.1) (z' kk.2) : ℝ)
      ≤ ∑ kk : Option (Fin R) × Option (Fin R),
          ((if kk.1 = kk.2 then (hammingDist (z kk.1) (z' kk.2) : ℝ) else 0) +
          (N : ℝ) * (if kk.1 ≠ kk.2 then
            thresholdProb J w {θ | select q θ = kk.1 ∧ select q' θ = kk.2} else 0)) :=
        Finset.sum_le_sum fun kk _ => hterm kk
    _ = ∑ i : Fin R, (hammingDist (z (some i)) (z' (some i)) : ℝ) +
          (N : ℝ) * ∑ kk : Option (Fin R) × Option (Fin R), (if kk.1 ≠ kk.2 then
            thresholdProb J w {θ | select q θ = kk.1 ∧ select q' θ = kk.2} else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, h1]
    _ ≤ _ := by
        have h3 : ((N : ℝ) / w) * ∑ i ∈ crossingSet J q q', |q i - q' i| =
            (N : ℝ) * ((1 / w) * ∑ i ∈ crossingSet J q q', |q i - q' i|) := by ring
        rw [h3]
        have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
        linarith
