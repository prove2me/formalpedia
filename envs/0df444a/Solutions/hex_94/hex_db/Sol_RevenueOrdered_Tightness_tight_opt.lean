-- Prove2me | solution 1 for RevenueOrdered.Tightness.tight_opt
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:54:19.595077+00:00
-- url     : https://prove2.me/submissions/967c4f2f-88c2-4b28-a304-181ea02926af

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

open RevenueOrdered.Tightness in
theorem tbNoP_be49 (k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (S S' : Finset (TightProduct k)) (hSS' : S ⊆ S') :
    RevenueOrdered.Ratio.noPurchase (tightP k ε) S' ≤ RevenueOrdered.Ratio.noPurchase (tightP k ε) S := by
  unfold RevenueOrdered.Ratio.noPurchase
  rw [tbSumEq_be49, tbSumEq_be49]
  have : ∑ i ∈ S.image (fun x => x.val.1), ε ^ i.val ≤
      ∑ i ∈ S'.image (fun x => x.val.1), ε ^ i.val :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_image hSS')
      (fun i _ _ => by positivity)
  linarith

open RevenueOrdered.Tightness in
theorem tbReg_be49 (k : ℕ) (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    RevenueOrdered.Tightness.IsRegular (tightP k ε) where
  nonneg := by
    intro x S
    unfold tightP
    split_ifs <;> positivity
  noPurchase_nonneg := by
    intro S
    unfold RevenueOrdered.Ratio.noPurchase
    linarith [tbSumLe_be49 k ε hε hε2 S]
  eq_zero_of_not_mem := by
    intro x S hx
    unfold tightP
    rw [if_neg (fun h => hx h.1)]
  sum_le_one := tbSumLe_be49 k ε hε hε2
  antitone := fun S S' h x hx => tbAnti_be49 k ε hε S S' h x hx
  noPurchase_antitone := fun S S' h => tbNoP_be49 k ε hε S S' h

open RevenueOrdered.Tightness in
theorem tbRevLe_be49 (k : ℕ) (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (S : Finset (TightProduct k)) :
    ∑ x ∈ S, tightP k ε x S * tightRevenue k ε x ≤ k := by
  rw [tbSum_be49]
  have hterm : ∀ x ∈ tbMin_be49 k S, ε ^ x.val.1.val * tightRevenue k ε x ≤ 1 := by
    intro x _
    unfold tightRevenue
    have hj : x.val.2.val ≤ x.val.1.val := x.property.2
    have h1 : ε ^ x.val.1.val ≤ ε ^ x.val.2.val := pow_le_pow_of_le_one hε.le (by linarith) hj
    have h2 : 0 < ε ^ x.val.2.val := pow_pos hε _
    calc ε ^ x.val.1.val * (ε ^ x.val.2.val)⁻¹
        ≤ ε ^ x.val.2.val * (ε ^ x.val.2.val)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ h2.ne'
  calc _ ≤ ∑ x ∈ tbMin_be49 k S, (1 : ℝ) := Finset.sum_le_sum hterm
    _ = ((tbMin_be49 k S).card : ℝ) := by simp
    _ ≤ k := by exact_mod_cast tbCard_be49 k S

open RevenueOrdered.Tightness in
theorem tbDiagCard_be49 (k : ℕ) : (diagonalSet k).card = k := by
  have hmin : tbMin_be49 k (diagonalSet k) = diagonalSet k := by
    unfold tbMin_be49
    apply Finset.filter_true_of_mem
    intro x hx y hy hrow
    simp only [diagonalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have h1 : y.val.2 = y.val.1 := hy
    have h2 : x.val.2 = x.val.1 := hx
    rw [h1, hrow, h2]
  have hinj := tbInj_be49 k (diagonalSet k)
  rw [hmin] at hinj
  have himg : (diagonalSet k).image (fun x : TightProduct k => x.val.1.val) = Finset.Icc 1 k := by
    apply Finset.Subset.antisymm
    · have := tbImgSub_be49 k (diagonalSet k)
      rwa [hmin] at this
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_image]
      refine ⟨⟨(⟨i, by omega⟩, ⟨i, by omega⟩), hi.1, le_rfl⟩, ?_, rfl⟩
      simp [diagonalSet]
  rw [← Finset.card_image_of_injOn hinj, himg]
  simp

open RevenueOrdered.Tightness in
theorem tbDiag_be49 (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∑ x ∈ diagonalSet k, tightP k ε x (diagonalSet k) * tightRevenue k ε x = k := by
  rw [tbSum_be49]
  have hmin : tbMin_be49 k (diagonalSet k) = diagonalSet k := by
    unfold tbMin_be49
    apply Finset.filter_true_of_mem
    intro x hx y hy hrow
    simp only [diagonalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have h1 : y.val.2 = y.val.1 := hy
    have h2 : x.val.2 = x.val.1 := hx
    rw [h1, hrow, h2]
  rw [hmin]
  have hterm : ∀ x ∈ diagonalSet k, ε ^ x.val.1.val * tightRevenue k ε x = 1 := by
    intro x hx
    simp only [diagonalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have h2 : x.val.2.val = x.val.1.val := by rw [hx]
    unfold tightRevenue
    rw [h2]
    exact mul_inv_cancel₀ (pow_pos hε _).ne'
  rw [Finset.sum_congr rfl hterm]
  simp [tbDiagCard_be49]

open RevenueOrdered.Tightness

theorem solution (k : ℕ) (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    rev (tightP k ε) (tightRevenue k ε) (diagonalSet k) = k ∧
      RevenueOrdered.Ratio.opt (tightP k ε) (tightRevenue k ε) = k := by
  classical
  constructor
  · exact tbDiag_be49 k ε hε
  · apply le_antisymm
    · exact Finset.sup'_le _ _ (fun S _ => tbRevLe_be49 k ε hε hε2 S)
    · have h := Finset.le_sup' (s := Finset.univ)
        (RevenueOrdered.Ratio.revenue (tightP k ε) (tightRevenue k ε))
        (Finset.mem_univ (diagonalSet k))
      change (∑ x ∈ diagonalSet k, tightP k ε x (diagonalSet k) * tightRevenue k ε x) ≤ _ at h
      rwa [tbDiag_be49 k ε hε] at h
