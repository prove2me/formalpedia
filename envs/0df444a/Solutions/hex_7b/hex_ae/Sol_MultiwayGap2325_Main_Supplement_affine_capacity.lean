-- Prove2me | solution 1 for MultiwayGap2325.Main.Supplement.affine_capacity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T03:04:36.433584+00:00
-- url     : https://prove2.me/submissions/002980ad-ce3e-482f-a3db-584364012a6d

import Definitions.hex_06.hex_ec.Def_MultiwayGap2325_Main_Supplement_AffineData
open MultiwayGap2325.Main.Supplement

theorem solution (q : ℕ) (hq : 2 ≤ q) (T : ℝ)
    (hT0 : 1 / 2 < T) (hT1 : T < 1) :
    Capacity (affineData q T) := by
  classical
  intro S P hP x hx l m hl hm I hI hIS
  have hP' : P = omega T S := by simpa [affineData, affineWeighting] using hP
  subst hP'
  obtain ⟨⟨hout, hsum⟩, hbox⟩ := hx
  have hr : 2 ≤ S.val.card := S.property
  have hrR : (2:ℝ) ≤ (S.val.card : ℝ) := by exact_mod_cast hr
  have hd : 0 < (S.val.card : ℝ) * T - 1 := by nlinarith
  set c := affineScale q T S.val.card with hcdef
  have hc : 0 ≤ c := by
    simp only [hcdef, affineScale]
    apply div_nonneg
    · apply mul_nonneg (mul_nonneg hd.le (by positivity)) (by positivity)
    · positivity
  have hIsub : I ⊆ S.val := hIS.subset
  set s := ∑ i ∈ I, affineMargin T S x i with hsdef
  have hmar : ∀ i ∈ S.val, 0 ≤ affineMargin T S x i := by
    intro i hi
    simp only [affineMargin, if_pos hi]
    exact div_nonneg (by linarith [(hbox i hi).2]) hd.le
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i hi => hmar i (hIsub hi)
  have hS1 : ∑ i ∈ S.val, affineMargin T S x i = 1 := by
    rw [Finset.sum_congr rfl (fun i hi => show affineMargin T S x i =
        (T - x i) / ((S.val.card : ℝ) * T - 1) by simp only [affineMargin, if_pos hi]),
      ← Finset.sum_div, Finset.sum_sub_distrib, hsum]
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hs1 : s ≤ 1 := by
    rw [← hS1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hIsub fun i hi _ => hmar i hi
  -- sums of fields
  have hF : ∀ j : Fin q, ∑ i ∈ I, (affineScale q T S.val.card *
      ((if i = j then 1 else 0) - affineMargin T S x i)) = c * ((if j ∈ I then 1 else 0) - s) := by
    intro j
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  have hbound : |∑ i ∈ I, ((affineData q T).field S (omega T S) l x i -
      (affineData q T).field S (omega T S) m x i)| ≤ c := by
    rw [Finset.sum_sub_distrib]
    rcases l with _ | j <;> rcases m with _ | k
    · simp [affineData, hc]
    · simp only [affineData, Pi.zero_apply, Finset.sum_const_zero, zero_sub, abs_neg]
      rw [hF k, abs_mul, abs_of_nonneg hc]
      apply mul_le_of_le_one_right hc
      rw [abs_le]; split_ifs <;> constructor <;> linarith
    · simp only [affineData, Pi.zero_apply, Finset.sum_const_zero, sub_zero]
      rw [hF j, abs_mul, abs_of_nonneg hc]
      apply mul_le_of_le_one_right hc
      rw [abs_le]; split_ifs <;> constructor <;> linarith
    · simp only [affineData]
      rw [hF j, hF k, ← mul_sub, abs_mul, abs_of_nonneg hc]
      apply mul_le_of_le_one_right hc
      rw [abs_le]; split_ifs <;> constructor <;> linarith
  refine hbound.trans ?_
  simp only [affineData, affineWeighting, Finset.sum_const, nsmul_eq_mul]
  have hk1 : 1 ≤ I.card := Finset.card_pos.mpr hI
  have hk2 : I.card < S.val.card := Finset.card_lt_card hIS
  have hsd : (S.val \ I).card + I.card = S.val.card := Finset.card_sdiff_add_card_eq_card hIsub
  have hsdR : ((S.val \ I).card : ℝ) = S.val.card - I.card := by
    rw [← hsd]; push_cast; ring
  rw [hsdR]
  have hk1R : (1:ℝ) ≤ I.card := by exact_mod_cast hk1
  have hk2R : (I.card : ℝ) + 1 ≤ S.val.card := by exact_mod_cast hk2
  have hr1 : (0:ℝ) < S.val.card - 1 := by linarith
  rw [← hcdef, show (I.card : ℝ) * (((S.val.card : ℝ) - I.card) * (c / ((S.val.card : ℝ) - 1))) =
    I.card * ((S.val.card : ℝ) - I.card) * c / ((S.val.card : ℝ) - 1) by ring, le_div_iff₀ hr1]
  have : (S.val.card : ℝ) - 1 ≤ I.card * (S.val.card - I.card) := by nlinarith
  nlinarith
