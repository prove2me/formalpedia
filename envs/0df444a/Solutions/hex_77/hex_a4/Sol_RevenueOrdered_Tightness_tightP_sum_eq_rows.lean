-- Prove2me | solution 1 for RevenueOrdered.Tightness.tightP_sum_eq_rows
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:02:21.746553+00:00
-- url     : https://prove2.me/submissions/11489682-bbd5-4332-8181-d415da6006a5

import Mathlib
import Definitions.hex_5e.hex_ee.Def_RevenueOrdered_Tightness_ChoiceModel
import Definitions.hex_e4.hex_85.Def_RevenueOrdered_Tightness_RevenueOrdered
import Definitions.hex_95.hex_6d.Def_RevenueOrdered_Tightness_TightInstance
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
noncomputable section

open RevenueOrdered.Tightness in
/-- The set of row-minimal elements of `S`. -/
noncomputable def tbMin_be49 (k : ℕ) (S : Finset (TightProduct k)) : Finset (TightProduct k) :=
  S.filter (fun x => ∀ y ∈ S, y.val.1 = x.val.1 → x.val.2.val ≤ y.val.2.val)

open RevenueOrdered.Tightness in
theorem tbInj_be49 (k : ℕ) (S : Finset (TightProduct k)) :
    Set.InjOn (fun x : TightProduct k => x.val.1.val) (tbMin_be49 k S : Set (TightProduct k)) := by
  intro x hx y hy hxy
  simp only [tbMin_be49, Finset.coe_filter, Set.mem_setOf_eq] at hx hy
  have hxy' : x.val.1 = y.val.1 := Fin.ext hxy
  have a := hx.2 y hy.1 hxy'.symm
  have b := hy.2 x hx.1 hxy'
  apply Subtype.ext
  apply Prod.ext hxy'
  exact Fin.ext (le_antisymm a b)

open RevenueOrdered.Tightness in
theorem tbImgSub_be49 (k : ℕ) (S : Finset (TightProduct k)) :
    (tbMin_be49 k S).image (fun x : TightProduct k => x.val.1.val) ⊆ Finset.Icc 1 k := by
  intro i hi
  rw [Finset.mem_image] at hi
  obtain ⟨x, _, rfl⟩ := hi
  rw [Finset.mem_Icc]
  have h1 := x.property
  have h2 := x.val.1.isLt
  constructor <;> omega

open RevenueOrdered.Tightness in
theorem tbCard_be49 (k : ℕ) (S : Finset (TightProduct k)) : (tbMin_be49 k S).card ≤ k := by
  have h := Finset.card_le_card (tbImgSub_be49 k S)
  rw [Finset.card_image_of_injOn (tbInj_be49 k S)] at h
  simpa using h

open RevenueOrdered.Tightness in
theorem tbSum_be49 (k : ℕ) (ε : ℝ) (S : Finset (TightProduct k)) (f : TightProduct k → ℝ) :
    ∑ x ∈ S, tightP k ε x S * f x = ∑ x ∈ tbMin_be49 k S, ε ^ x.val.1.val * f x := by
  unfold tbMin_be49
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro x hx
  unfold tightP
  by_cases h : ∀ y ∈ S, y.val.1 = x.val.1 → x.val.2.val ≤ y.val.2.val
  · rw [if_pos ⟨hx, h⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.2), if_neg h]; simp

open RevenueOrdered.Tightness in
theorem tbGeom_be49 (ε : ℝ) (k : ℕ) :
    (1 - ε) * ∑ i ∈ Finset.Icc 1 k, ε ^ i = ε - ε ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

open RevenueOrdered.Tightness in
theorem tbSumLe_be49 (k : ℕ) (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (S : Finset (TightProduct k)) :
    ∑ x ∈ S, tightP k ε x S ≤ 1 := by
  have hpos : 0 < 1 - ε := by linarith
  have h0 : ∑ x ∈ S, tightP k ε x S = ∑ x ∈ tbMin_be49 k S, ε ^ x.val.1.val := by
    have := tbSum_be49 k ε S (fun _ => 1)
    simpa using this
  rw [h0]
  have h1 : ∑ x ∈ tbMin_be49 k S, ε ^ x.val.1.val ≤ ∑ i ∈ Finset.Icc 1 k, ε ^ i := by
    rw [← Finset.sum_image (f := fun i => ε ^ i) (g := fun x : TightProduct k => x.val.1.val)
      (fun a ha b hb h => tbInj_be49 k S ha hb h)]
    apply Finset.sum_le_sum_of_subset_of_nonneg (tbImgSub_be49 k S)
    intro i _ _
    positivity
  have h2 : ∑ i ∈ Finset.Icc 1 k, ε ^ i ≤ ε / (1 - ε) := by
    rw [le_div_iff₀ hpos, mul_comm, tbGeom_be49]
    have : 0 < ε ^ (k + 1) := pow_pos hε _
    linarith
  have h3 : ε / (1 - ε) ≤ 1 := by
    rw [div_le_one hpos]; linarith
  linarith

open RevenueOrdered.Tightness in
theorem tbAnti_be49 (k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (S S' : Finset (TightProduct k)) (hSS' : S ⊆ S') (x : TightProduct k) (hx : x ∈ S) :
    tightP k ε x S' ≤ tightP k ε x S := by
  unfold tightP
  by_cases h : x ∈ S' ∧ ∀ y ∈ S', y.val.1 = x.val.1 → x.val.2.val ≤ y.val.2.val
  · have h2 : x ∈ S ∧ ∀ y ∈ S, y.val.1 = x.val.1 → x.val.2.val ≤ y.val.2.val :=
      ⟨hx, fun y hy => h.2 y (hSS' hy)⟩
    rw [if_pos h, if_pos h2]
  · rw [if_neg h]
    split_ifs <;> positivity

open RevenueOrdered.Tightness in
theorem tbSumEq_be49 (k : ℕ) (ε : ℝ) (S : Finset (TightProduct k)) :
    ∑ x ∈ S, tightP k ε x S =
      ∑ i ∈ S.image (fun x => x.val.1), ε ^ i.val := by
  classical
  have h1 : ∑ x ∈ S, tightP k ε x S = ∑ x ∈ tbMin_be49 k S, ε ^ x.val.1.val := by
    have := tbSum_be49 k ε S (fun _ => 1)
    simpa using this
  have himg : (tbMin_be49 k S).image (fun x => x.val.1) = S.image (fun x => x.val.1) := by
    apply Finset.Subset.antisymm
    · apply Finset.image_subset_image
      exact Finset.filter_subset _ _
    · intro i hi
      rw [Finset.mem_image] at hi ⊢
      obtain ⟨x0, hx0, rfl⟩ := hi
      have hne : (S.filter (fun y => y.val.1 = x0.val.1)).Nonempty :=
        ⟨x0, Finset.mem_filter.mpr ⟨hx0, rfl⟩⟩
      obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image _ (fun y : TightProduct k => y.val.2.val) hne
      rw [Finset.mem_filter] at hm
      refine ⟨m, ?_, hm.2⟩
      unfold tbMin_be49
      rw [Finset.mem_filter]
      refine ⟨hm.1, ?_⟩
      intro y hy hyrow
      exact hmin y (Finset.mem_filter.mpr ⟨hy, hyrow.trans hm.2⟩)
  have hinj : Set.InjOn (fun x : TightProduct k => x.val.1) (tbMin_be49 k S : Set _) := by
    intro x hx y hy hxy
    have := tbInj_be49 k S hx hy (congrArg Fin.val hxy)
    exact this
  rw [h1, ← himg, Finset.sum_image hinj]


namespace Round3Rows
open RevenueOrdered.Tightness
lemma row_total (k : ℕ) (ε : ℝ) (S : Finset (TightProduct k)) (i : ℕ) :
    ∑ x ∈ row S i, tightP k ε x (row S i) = if (row S i).Nonempty then ε ^ i else 0 := by
  classical
  by_cases h : (row S i).Nonempty
  · obtain ⟨x, hx⟩ := h
    have hi : x.val.1.val = i := (Finset.mem_filter.mp hx).2
    have himg : (row S i).image (fun x => x.val.1) = {x.val.1} := by
      ext j
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact Fin.ext ((Finset.mem_filter.mp hy).2.trans hi.symm)
      · rintro rfl
        exact ⟨x, hx, rfl⟩
    rw [tbSumEq_be49, himg, Finset.sum_singleton, hi, if_pos ⟨x, hx⟩]
  · rw [if_neg h, Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]

lemma rows_total (k : ℕ) (ε : ℝ) (S : Finset (TightProduct k)) :
    ∑ x ∈ S, tightP k ε x S =
      ∑ i ∈ (Finset.Icc 1 k).filter (fun i => (row S i).Nonempty), ε ^ i := by
  classical
  have himg : (S.image (fun x => x.val.1)).image (fun j => j.val) =
      (Finset.Icc 1 k).filter (fun i => (row S i).Nonempty) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨j, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨?_, ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩⟩
      have hp := x.property
      have hb := x.val.1.isLt
      constructor <;> omega
    · rintro ⟨_, x, hx⟩
      exact ⟨x.val.1, ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩, (Finset.mem_filter.mp hx).2⟩
  rw [tbSumEq_be49, ← himg]
  symm
  exact Finset.sum_image (s := S.image (fun x => x.val.1))
    (f := fun j : ℕ => ε ^ j) (g := fun j : Fin (k + 1) => j.val)
    (fun a _ b _ hab => Fin.ext hab)
end Round3Rows

open RevenueOrdered.Tightness

theorem solution (k : ℕ) (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (S S' : Finset (TightProduct k)) (hSS' : S ⊆ S') :
    ∑ x ∈ S, tightP k ε x S =
        ∑ i ∈ Finset.Icc 1 k, ∑ x ∈ row S i, tightP k ε x (row S i) ∧
      ∑ i ∈ Finset.Icc 1 k, ∑ x ∈ row S i, tightP k ε x (row S i) =
        ∑ i ∈ (Finset.Icc 1 k).filter (fun i => (row S i).Nonempty), ε ^ i ∧
      ∑ i ∈ (Finset.Icc 1 k).filter (fun i => (row S i).Nonempty), ε ^ i ≤
        ∑ i ∈ (Finset.Icc 1 k).filter (fun i => (row S' i).Nonempty), ε ^ i ∧
      ∑ i ∈ (Finset.Icc 1 k).filter (fun i => (row S' i).Nonempty), ε ^ i =
        ∑ x ∈ S', tightP k ε x S' := by
  classical
  have heq (A : Finset (TightProduct k)) :
      ∑ i ∈ Finset.Icc 1 k, ∑ x ∈ row A i, tightP k ε x (row A i) =
        ∑ i ∈ (Finset.Icc 1 k).filter (fun i => (row A i).Nonempty), ε ^ i := by
    simp only [Round3Rows.row_total, Finset.sum_filter]
  refine ⟨(Round3Rows.rows_total k ε S).trans (heq S).symm, heq S, ?_,
    (Round3Rows.rows_total k ε S').symm⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hi, x, hx⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi, x, Finset.mem_filter.mpr
      ⟨hSS' (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩⟩
  · intro i _ _
    exact pow_nonneg hε.le i
