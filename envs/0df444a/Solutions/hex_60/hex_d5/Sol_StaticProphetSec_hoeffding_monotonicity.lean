-- Prove2me | solution 1 for StaticProphetSec.hoeffding_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T22:29:16.485055+00:00
-- url     : https://prove2.me/submissions/c2255c87-3ff6-4584-93be-45ce6aff847b

import Mathlib
import Definitions.hex_88.hex_24.Def_CommitteeVoting_SingleVoter_PoissonBinomial

open CommitteeVoting.SingleVoter (pbWeight pbPMF pbCDF)

private lemma pbPMF_nonneg_h {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (S : Finset ι)
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1) (j : ℕ) :
    0 ≤ pbPMF p S j := by
  unfold pbPMF pbWeight
  refine Finset.sum_nonneg fun A hA => mul_nonneg ?_ ?_
  · exact Finset.prod_nonneg fun i hi => (hp i ((Finset.mem_powersetCard.mp hA).1 hi)).1
  · exact Finset.prod_nonneg fun i hi => by linarith [(hp i (Finset.sdiff_subset hi)).2]

private lemma pbPMF_empty_h {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (j : ℕ) :
    pbPMF p ∅ j = if j = 0 then 1 else 0 := by
  unfold pbPMF
  cases j with
  | zero => simp [pbWeight]
  | succ k =>
    have hempty : (∅ : Finset ι).powersetCard (k + 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro A hA
      rw [Finset.mem_powersetCard, Finset.subset_empty] at hA
      rcases hA with ⟨rfl, hc⟩
      simp at hc
    rw [hempty, Finset.sum_empty, if_neg (Nat.succ_ne_zero k)]

private lemma pbPMF_insert_zero_h {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (S : Finset ι)
    (a : ι) (ha : a ∉ S) :
    pbPMF p (insert a S) 0 = (1 - p a) * pbPMF p S 0 := by
  unfold pbPMF pbWeight
  simp [Finset.prod_insert ha]

private lemma pbPMF_insert_succ_h {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (S : Finset ι)
    (a : ι) (ha : a ∉ S) (j : ℕ) :
    pbPMF p (insert a S) (j + 1) =
      (1 - p a) * pbPMF p S (j + 1) + p a * pbPMF p S j := by
  unfold pbPMF
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro A hA
        have hAS : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
        have haA : a ∉ A := fun h => ha (hAS h)
        unfold pbWeight
        have hsdiff : insert a S \ A = insert a (S \ A) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxS, hxA⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxS, hxA⟩
          · rintro (rfl | ⟨hxS, hxA⟩)
            · exact ⟨Or.inl rfl, haA⟩
            · exact ⟨Or.inr hxS, hxA⟩
        rw [hsdiff, Finset.prod_insert (by simp [ha])]; ring
      · apply Finset.sum_congr rfl
        intro A hA
        have hAS : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
        have haA : a ∉ A := fun h => ha (hAS h)
        unfold pbWeight
        have hsdiff : insert a S \ insert a A = S \ A := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxS, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact ⟨hxS, fun hxA => hnot (Or.inr hxA)⟩
          · rintro ⟨hxS, hxA⟩
            exact ⟨Or.inr hxS, by rintro (rfl | h); exact ha hxS; exact hxA h⟩
        rw [hsdiff, Finset.prod_insert haA]; ring
    · intro A hA B hB hAB
      have haA : a ∉ A := fun h => ha ((Finset.mem_powersetCard.mp hA).1 h)
      have haB : a ∉ B := fun h => ha ((Finset.mem_powersetCard.mp hB).1 h)
      have := congrArg (fun s => Finset.erase s a) hAB
      simpa [Finset.erase_insert haA, Finset.erase_insert haB] using this
  · rw [Finset.disjoint_left]
    intro A hA hA'
    rcases Finset.mem_image.mp hA' with ⟨B, _, rfl⟩
    exact ha ((Finset.mem_powersetCard.mp hA).1 (Finset.mem_insert_self a B))

private lemma pbPMF_congr_set_h {ι : Type*} [DecidableEq ι] (p q : ι → ℝ) (S : Finset ι)
    (h : ∀ i ∈ S, p i = q i) (j : ℕ) :
    pbPMF p S j = pbPMF q S j := by
  unfold pbPMF pbWeight
  apply Finset.sum_congr rfl
  intro A hA
  have hAS : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
  congr 1
  · exact Finset.prod_congr rfl fun i hi => h i (hAS hi)
  · exact Finset.prod_congr rfl fun i hi => by rw [h i (Finset.sdiff_subset hi)]

private lemma pbCDF_insert_zero {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (S : Finset ι)
    (a : ι) (ha : a ∉ S) :
    pbCDF p (insert a S) 0 = (1 - p a) * pbCDF p S 0 := by
  simp [pbCDF, pbPMF_insert_zero_h p S a ha]

private lemma pbCDF_insert_succ {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (S : Finset ι)
    (a : ι) (ha : a ∉ S) (j : ℕ) :
    pbCDF p (insert a S) (j + 1) =
      (1 - p a) * pbCDF p S (j + 1) + p a * pbCDF p S j := by
  unfold pbCDF
  have hL := Finset.sum_range_succ' (fun ℓ => pbPMF p (insert a S) ℓ) (j + 1)
  have hR := Finset.sum_range_succ' (fun ℓ => pbPMF p S ℓ) (j + 1)
  have h0 := pbPMF_insert_zero_h p S a ha
  have h1 : ∑ ℓ ∈ Finset.range (j + 1), pbPMF p (insert a S) (ℓ + 1) =
      (1 - p a) * (∑ ℓ ∈ Finset.range (j + 1), pbPMF p S (ℓ + 1)) +
      p a * (∑ ℓ ∈ Finset.range (j + 1), pbPMF p S ℓ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ℓ _
    exact pbPMF_insert_succ_h p S a ha ℓ
  linear_combination hL + h1 + h0 - (1 - p a) * hR

private lemma pbCDF_two_var {n : ℕ} (q : Fin n → ℝ) (i1 i2 : Fin n) (hne : i1 ≠ i2) (j : ℕ) :
    let S : Finset (Fin n) := (Finset.univ.erase i1).erase i2
    let H0 := pbCDF q S j
    let h_cur := pbPMF q S j
    let h_prev := if j = 0 then 0 else pbPMF q S (j - 1)
    ∀ x y : ℝ,
      pbCDF (Function.update (Function.update q i1 x) i2 y) Finset.univ j =
        H0 - (x + y) * h_cur + (x * y) * (h_cur - h_prev) := by
  intro S H0 h_cur h_prev x y
  set r := Function.update (Function.update q i1 x) i2 y
  have hi2S : i2 ∉ S := Finset.notMem_erase i2 _
  have hi1S : i1 ∉ S := fun h => (Finset.notMem_erase i1 _) (Finset.mem_of_mem_erase h)
  have hi1_ins : i1 ∉ insert i2 S := by
    simp only [Finset.mem_insert, not_or]; exact ⟨hne, hi1S⟩
  have huniv : Finset.univ = insert i1 (insert i2 S) := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert, S, Finset.mem_erase, true_iff]
    by_cases h1 : a = i1
    · exact Or.inl h1
    · by_cases h2 : a = i2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h2, h1, trivial⟩)
  have hr1 : r i1 = x := by dsimp [r]; rw [Function.update_of_ne hne, Function.update_self]
  have hr2 : r i2 = y := by dsimp [r]; rw [Function.update_self]
  have hrS_pmf : ∀ m, pbPMF r S m = pbPMF q S m := fun m => by
    apply pbPMF_congr_set_h
    intro a ha
    have ha2 : a ≠ i2 := (Finset.mem_erase.mp ha).1
    have ha1 : a ≠ i1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha)).1
    dsimp [r]; rw [Function.update_of_ne ha2, Function.update_of_ne ha1]
  have hrS_cdf : ∀ m, pbCDF r S m = pbCDF q S m := fun m => by
    unfold pbCDF; exact Finset.sum_congr rfl fun ℓ _ => hrS_pmf ℓ
  rw [huniv]
  cases j with
  | zero =>
    rw [pbCDF_insert_zero r _ i1 hi1_ins, pbCDF_insert_zero r S i2 hi2S, hr1, hr2, hrS_cdf 0]
    dsimp [H0, h_cur, h_prev, pbCDF]
    simp; ring
  | succ j =>
    cases j with
    | zero =>
      rw [pbCDF_insert_succ r _ i1 hi1_ins 0, pbCDF_insert_succ r S i2 hi2S 0,
        pbCDF_insert_zero r S i2 hi2S, hr1, hr2, hrS_cdf 0, hrS_cdf 1]
      dsimp [H0, h_cur, h_prev, pbCDF]
      simp [Finset.sum_range_succ]; ring
    | succ j =>
      rw [pbCDF_insert_succ r _ i1 hi1_ins (j + 1), pbCDF_insert_succ r S i2 hi2S (j + 1),
        pbCDF_insert_succ r S i2 hi2S j, hr1, hr2, hrS_cdf (j + 2), hrS_cdf (j + 1), hrS_cdf j]
      dsimp [H0, h_cur, h_prev]
      have hH2 : pbCDF q S (j + 2) = pbCDF q S (j + 1) + pbPMF q S (j + 2) := by
        unfold pbCDF; exact Finset.sum_range_succ _ (j + 2)
      have hH1 : pbCDF q S (j + 1) = pbCDF q S j + pbPMF q S (j + 1) := by
        unfold pbCDF; exact Finset.sum_range_succ _ (j + 1)
      rw [show j + 1 + 1 = j + 2 from rfl, hH2, hH1]; ring

private lemma pbPMF_three_valued_h {ι : Type*} [DecidableEq ι] (q : ι → ℝ) (S : Finset ι)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hq : ∀ i ∈ S, q i = 0 ∨ q i = r ∨ q i = 1) :
    ∀ k : ℕ, pbPMF q S k =
      let d := (S.filter (fun i => q i = 1)).card
      let m := (S.filter (fun i => q i = r)).card
      if k < d then 0
      else (Nat.choose m (k - d) : ℝ) * r ^ (k - d) * (1 - r) ^ (m - (k - d)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k
    rw [pbPMF_empty_h]
    cases k <;> simp
  | @insert a S ha ih =>
    have hqS : ∀ i ∈ S, q i = 0 ∨ q i = r ∨ q i = 1 :=
      fun i hi => hq i (Finset.mem_insert_of_mem hi)
    have hih := ih hqS
    set d := (S.filter (fun i => q i = 1)).card
    set m := (S.filter (fun i => q i = r)).card
    rcases hq a (Finset.mem_insert_self a S) with h0 | hr | h1
    · have hd : ((insert a S).filter (fun i => q i = 1)).card = d := by
        rw [Finset.filter_insert, if_neg (by linarith)]
      have hm : ((insert a S).filter (fun i => q i = r)).card = m := by
        rw [Finset.filter_insert, if_neg (by linarith)]
      intro k
      simp only [hd, hm]
      cases k with
      | zero => rw [pbPMF_insert_zero_h q S a ha, h0]; simpa using hih 0
      | succ k => rw [pbPMF_insert_succ_h q S a ha, h0]; simpa using hih (k + 1)
    · have hd : ((insert a S).filter (fun i => q i = 1)).card = d := by
        rw [Finset.filter_insert, if_neg (by linarith)]
      have hm : ((insert a S).filter (fun i => q i = r)).card = m + 1 := by
        rw [Finset.filter_insert, if_pos hr, Finset.card_insert_of_notMem (by simp [ha])]
      intro k
      simp only [hd, hm]
      cases k with
      | zero =>
        rw [pbPMF_insert_zero_h q S a ha, hr, hih 0]
        dsimp only
        by_cases hlt : 0 < d
        · simp only [if_pos hlt, mul_zero]
        · simp only [if_neg hlt, Nat.zero_sub, pow_zero, Nat.choose_zero_right, Nat.cast_one,
            mul_one, one_mul, Nat.sub_zero, pow_succ]
          ring
      | succ k =>
        rw [pbPMF_insert_succ_h q S a ha, hr, hih (k + 1), hih k]
        dsimp only
        by_cases hlt1 : k + 1 < d
        · have hlt0 : k < d := by omega
          simp only [if_pos hlt1, if_pos hlt0, mul_zero, add_zero]
        · simp only [if_neg hlt1]
          by_cases hlt0 : k < d
          · have hkd : k + 1 = d := by omega
            simp only [if_pos hlt0, hkd, Nat.sub_self, pow_zero, Nat.choose_zero_right,
              Nat.cast_one, mul_one, one_mul, Nat.sub_zero, mul_zero, add_zero, pow_succ]
            ring
          · simp only [if_neg hlt0]
            set t := k - d
            have ht : k + 1 - d = t + 1 := by omega
            rw [ht]
            by_cases htm : m < t + 1
            · have h2 : Nat.choose m (t + 1) = 0 := Nat.choose_eq_zero_of_lt htm
              rw [h2]
              by_cases heq : m = t
              · rw [heq, Nat.choose_self, Nat.choose_self, Nat.sub_self, Nat.sub_self]
                simp [pow_succ]; ring
              · have h1 : Nat.choose (m + 1) (t + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
                have h3 : Nat.choose m t = 0 := Nat.choose_eq_zero_of_lt (by omega)
                rw [h1, h3]; ring
            · have hle : t + 1 ≤ m := not_lt.mp htm
              have hsub1 : m + 1 - (t + 1) = m - t := by omega
              have hsub2 : m - t = (m - (t + 1)) + 1 := by omega
              rw [hsub1, Nat.choose_succ_succ, Nat.cast_add, hsub2, pow_succ, pow_succ]
              ring
    · have hd : ((insert a S).filter (fun i => q i = 1)).card = d + 1 := by
        rw [Finset.filter_insert, if_pos h1, Finset.card_insert_of_notMem (by simp [ha])]
      have hm : ((insert a S).filter (fun i => q i = r)).card = m := by
        rw [Finset.filter_insert, if_neg (by linarith)]
      intro k
      simp only [hd, hm]
      cases k with
      | zero => rw [pbPMF_insert_zero_h q S a ha, h1]; simp
      | succ k =>
        rw [pbPMF_insert_succ_h q S a ha, h1, hih k]
        simp [Nat.succ_sub_succ_eq_sub]

private lemma sum_three_valued_h {ι : Type*} [DecidableEq ι] (q : ι → ℝ) (S : Finset ι)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hq : ∀ i ∈ S, q i = 0 ∨ q i = r ∨ q i = 1) :
    ∑ i ∈ S, q i =
      ((S.filter (fun i => q i = 1)).card : ℝ) +
      ((S.filter (fun i => q i = r)).card : ℝ) * r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hqS : ∀ i ∈ S, q i = 0 ∨ q i = r ∨ q i = 1 :=
      fun i hi => hq i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, ih hqS]
    rcases hq a (Finset.mem_insert_self a S) with h0 | hr | h1
    · rw [Finset.filter_insert, if_neg (by linarith), Finset.filter_insert, if_neg (by linarith), h0]
      ring
    · rw [Finset.filter_insert, if_neg (by linarith), Finset.filter_insert, if_pos hr,
        Finset.card_insert_of_notMem (by simp [ha]), hr]
      push_cast; ring
    · rw [Finset.filter_insert, if_pos h1, Finset.card_insert_of_notMem (by simp [ha]),
        Finset.filter_insert, if_neg (by linarith), h1]
      push_cast; ring

private lemma continuous_pbCDF {n : ℕ} (j : ℕ) :
    Continuous (fun q : Fin n → ℝ => pbCDF q Finset.univ j) := by
  unfold pbCDF pbPMF pbWeight
  refine continuous_finsetSum _ fun ℓ _ => continuous_finsetSum _ fun A _ => Continuous.mul ?_ ?_
  · exact continuous_finsetProd _ fun i _ => continuous_apply i
  · exact continuous_finsetProd _ fun i _ => continuous_const.sub (continuous_apply i)

private lemma binom_term_lt_of_lt (m s t : ℕ) (hs : 1 ≤ s) (hsm : s < m) (ht : 1 ≤ t) (hts : t < s) :
    let r : ℝ := (s : ℝ) / (m : ℝ)
    (Nat.choose (m - 1) (t - 1) : ℝ) * r ^ (t - 1) * (1 - r) ^ ((m - 1) - (t - 1)) <
      (Nat.choose (m - 1) t : ℝ) * r ^ t * (1 - r) ^ ((m - 1) - t) := by
  intro r
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    positivity
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have h1r_pos : 0 < 1 - r := by
    dsimp [r]; rw [sub_pos, div_lt_one hm_pos]; exact_mod_cast hsm
  have hch_nat : t * Nat.choose (m - 1) t = (m - t) * Nat.choose (m - 1) (t - 1) := by
    have h1 := Nat.choose_succ_right_eq (m - 1) (t - 1)
    rw [show t - 1 + 1 = t by omega, show m - 1 - (t - 1) = m - t by omega] at h1
    linarith
  have hch : (t : ℝ) * (Nat.choose (m - 1) t : ℝ) =
      ((m - t : ℕ) : ℝ) * (Nat.choose (m - 1) (t - 1) : ℝ) := by exact_mod_cast hch_nat
  have hch_pos : (0 : ℝ) < (Nat.choose (m - 1) (t - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : t - 1 ≤ m - 1)
  have h1r_pow : (1 - r) ^ ((m - 1) - (t - 1)) = (1 - r) ^ ((m - 1) - t) * (1 - r) := by
    rw [show (m - 1) - (t - 1) = ((m - 1) - t) + 1 by omega, pow_succ]
  have hr_pow : r ^ t = r ^ (t - 1) * r := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
  have hcoef : (t : ℝ) * (1 - r) < ((m - t : ℕ) : ℝ) * r := by
    dsimp [r]
    rw [Nat.cast_sub (by omega : t ≤ m)]
    have hdiff : ((m : ℝ) - (t : ℝ)) * ((s : ℝ) / (m : ℝ)) -
        (t : ℝ) * (1 - (s : ℝ) / (m : ℝ)) = ((s : ℝ) - (t : ℝ)) := by
      field_simp [ne_of_gt hm_pos]; ring
    have hst : (t : ℝ) < (s : ℝ) := by exact_mod_cast hts
    linarith
  have hfac_pos : 0 < (Nat.choose (m - 1) (t - 1) : ℝ) * r ^ (t - 1) * (1 - r) ^ ((m - 1) - t) := by
    positivity
  have hmul : (t : ℝ) *
      ((Nat.choose (m - 1) (t - 1) : ℝ) * r ^ (t - 1) * (1 - r) ^ ((m - 1) - (t - 1))) <
      (t : ℝ) *
      ((Nat.choose (m - 1) t : ℝ) * r ^ t * (1 - r) ^ ((m - 1) - t)) := by
    rw [h1r_pow, hr_pow]
    have hL : (t : ℝ) *
        ((Nat.choose (m - 1) (t - 1) : ℝ) * r ^ (t - 1) * ((1 - r) ^ ((m - 1) - t) * (1 - r))) =
        ((t : ℝ) * (1 - r)) *
          ((Nat.choose (m - 1) (t - 1) : ℝ) * r ^ (t - 1) * (1 - r) ^ ((m - 1) - t)) := by ring
    have hR : (t : ℝ) *
        ((Nat.choose (m - 1) t : ℝ) * (r ^ (t - 1) * r) * (1 - r) ^ ((m - 1) - t)) =
        (((t : ℝ) * (Nat.choose (m - 1) t : ℝ)) * r) * (r ^ (t - 1) * (1 - r) ^ ((m - 1) - t)) := by
      ring
    rw [hL, hR, hch]
    have hR2 : (((m - t : ℕ) : ℝ) * (Nat.choose (m - 1) (t - 1) : ℝ) * r) *
        (r ^ (t - 1) * (1 - r) ^ ((m - 1) - t)) =
        (((m - t : ℕ) : ℝ) * r) *
          ((Nat.choose (m - 1) (t - 1) : ℝ) * r ^ (t - 1) * (1 - r) ^ ((m - 1) - t)) := by ring
    rw [hR2]
    exact mul_lt_mul_of_pos_right hcoef hfac_pos
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  exact lt_of_mul_lt_mul_left hmul (le_of_lt ht_pos)

private lemma binom_term_eq_at_s (m s : ℕ) (hs : 1 ≤ s) (hsm : s < m) :
    let r : ℝ := (s : ℝ) / (m : ℝ)
    (Nat.choose (m - 1) (s - 1) : ℝ) * r ^ (s - 1) * (1 - r) ^ ((m - 1) - (s - 1)) =
      (Nat.choose (m - 1) s : ℝ) * r ^ s * (1 - r) ^ ((m - 1) - s) := by
  intro r
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hch_nat : s * Nat.choose (m - 1) s = (m - s) * Nat.choose (m - 1) (s - 1) := by
    have h1 := Nat.choose_succ_right_eq (m - 1) (s - 1)
    rw [show s - 1 + 1 = s by omega, show m - 1 - (s - 1) = m - s by omega] at h1
    linarith
  have hch : (s : ℝ) * (Nat.choose (m - 1) s : ℝ) =
      ((m - s : ℕ) : ℝ) * (Nat.choose (m - 1) (s - 1) : ℝ) := by exact_mod_cast hch_nat
  have h1r_pow : (1 - r) ^ ((m - 1) - (s - 1)) = (1 - r) ^ ((m - 1) - s) * (1 - r) := by
    rw [show (m - 1) - (s - 1) = ((m - 1) - s) + 1 by omega, pow_succ]
  have hr_pow : r ^ s = r ^ (s - 1) * r := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
  have hcoef : (s : ℝ) * (1 - r) = ((m - s : ℕ) : ℝ) * r := by
    dsimp [r]; rw [Nat.cast_sub (le_of_lt hsm)]; field_simp [ne_of_gt hm_pos]
  apply mul_left_cancel₀ (ne_of_gt hs_pos)
  rw [h1r_pow, hr_pow]
  have hL : (s : ℝ) *
      ((Nat.choose (m - 1) (s - 1) : ℝ) * r ^ (s - 1) * ((1 - r) ^ ((m - 1) - s) * (1 - r))) =
      ((s : ℝ) * (1 - r)) *
        ((Nat.choose (m - 1) (s - 1) : ℝ) * r ^ (s - 1) * (1 - r) ^ ((m - 1) - s)) := by ring
  have hR : (s : ℝ) *
      ((Nat.choose (m - 1) s : ℝ) * (r ^ (s - 1) * r) * (1 - r) ^ ((m - 1) - s)) =
      (((s : ℝ) * (Nat.choose (m - 1) s : ℝ)) * r) * (r ^ (s - 1) * (1 - r) ^ ((m - 1) - s)) := by
    ring
  rw [hL, hR, hch, hcoef]; ring

private lemma binom_m2_peak (m s : ℕ) (hm : 2 ≤ m) (hs : 1 ≤ s) (hsm : s < m) :
    let r : ℝ := (s : ℝ) / (m : ℝ)
    let g : ℕ → ℝ := fun t => (Nat.choose (m - 2) t : ℝ) * r ^ t * (1 - r) ^ ((m - 2) - t)
    g s < g (s - 1) ∧ (1 < s → g (s - 2) < g (s - 1)) := by
  intro r g
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have h1r_pos : 0 < 1 - r := by
    dsimp [r]; rw [sub_pos, div_lt_one hm_pos]; exact_mod_cast hsm
  have hg_pos : 0 < g (s - 1) := by
    dsimp [g]
    have : (0 : ℝ) < (Nat.choose (m - 2) (s - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : s - 1 ≤ m - 2)
    positivity
  constructor
  · by_cases htop : s = m - 1
    · have h0 : g s = 0 := by
        dsimp [g]; rw [Nat.choose_eq_zero_of_lt (by omega : m - 2 < s)]; simp
      linarith
    · have hs_le : s ≤ m - 2 := by omega
      have hch_nat : s * Nat.choose (m - 2) s = (m - 1 - s) * Nat.choose (m - 2) (s - 1) := by
        have h1 := Nat.choose_succ_right_eq (m - 2) (s - 1)
        rw [show s - 1 + 1 = s by omega, show m - 2 - (s - 1) = m - 1 - s by omega] at h1
        linarith
      have hch : (s : ℝ) * (Nat.choose (m - 2) s : ℝ) =
          ((m - 1 - s : ℕ) : ℝ) * (Nat.choose (m - 2) (s - 1) : ℝ) := by exact_mod_cast hch_nat
      have hcoef : ((m - 1 - s : ℕ) : ℝ) * r < (s : ℝ) * (1 - r) := by
        dsimp [r]; rw [Nat.cast_sub (by omega : s ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m)]
        push_cast
        have hdiff : (s : ℝ) * (1 - (s : ℝ) / (m : ℝ)) -
            ((m : ℝ) - 1 - (s : ℝ)) * ((s : ℝ) / (m : ℝ)) = (s : ℝ) / (m : ℝ) := by
          field_simp [ne_of_gt hm_pos]; ring
        linarith
      have h1r_pow : (1 - r) ^ ((m - 2) - (s - 1)) = (1 - r) ^ ((m - 2) - s) * (1 - r) := by
        rw [show (m - 2) - (s - 1) = ((m - 2) - s) + 1 by omega, pow_succ]
      have hr_pow : r ^ s = r ^ (s - 1) * r := by
        conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
      have hfac_pos : 0 < (Nat.choose (m - 2) (s - 1) : ℝ) * r ^ (s - 1) * (1 - r) ^ ((m - 2) - s) := by
        have : (0 : ℝ) < (Nat.choose (m - 2) (s - 1) : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega : s - 1 ≤ m - 2)
        positivity
      have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
      apply lt_of_mul_lt_mul_left _ (le_of_lt hs_pos)
      dsimp [g]
      rw [h1r_pow, hr_pow]
      have hL : (s : ℝ) *
          ((Nat.choose (m - 2) s : ℝ) * (r ^ (s - 1) * r) * (1 - r) ^ ((m - 2) - s)) =
          (((s : ℝ) * (Nat.choose (m - 2) s : ℝ)) * r) * (r ^ (s - 1) * (1 - r) ^ ((m - 2) - s)) := by
        ring
      have hR : (s : ℝ) *
          ((Nat.choose (m - 2) (s - 1) : ℝ) * r ^ (s - 1) * ((1 - r) ^ ((m - 2) - s) * (1 - r))) =
          ((s : ℝ) * (1 - r)) *
            ((Nat.choose (m - 2) (s - 1) : ℝ) * r ^ (s - 1) * (1 - r) ^ ((m - 2) - s)) := by ring
      rw [hL, hR, hch]
      have hL2 : (((m - 1 - s : ℕ) : ℝ) * (Nat.choose (m - 2) (s - 1) : ℝ) * r) *
          (r ^ (s - 1) * (1 - r) ^ ((m - 2) - s)) =
          (((m - 1 - s : ℕ) : ℝ) * r) *
            ((Nat.choose (m - 2) (s - 1) : ℝ) * r ^ (s - 1) * (1 - r) ^ ((m - 2) - s)) := by ring
      rw [hL2]
      exact mul_lt_mul_of_pos_right hcoef hfac_pos
  · intro hs2
    have hch_nat : (s - 1) * Nat.choose (m - 2) (s - 1) =
        (m - s) * Nat.choose (m - 2) (s - 2) := by
      have h1 := Nat.choose_succ_right_eq (m - 2) (s - 2)
      rw [show s - 2 + 1 = s - 1 by omega, show m - 2 - (s - 2) = m - s by omega] at h1
      linarith
    have hch : ((s - 1 : ℕ) : ℝ) * (Nat.choose (m - 2) (s - 1) : ℝ) =
        ((m - s : ℕ) : ℝ) * (Nat.choose (m - 2) (s - 2) : ℝ) := by exact_mod_cast hch_nat
    have hcoef : ((s - 1 : ℕ) : ℝ) * (1 - r) < ((m - s : ℕ) : ℝ) * r := by
      dsimp [r]; rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (le_of_lt hsm)]
      push_cast
      have hdiff : ((m : ℝ) - (s : ℝ)) * ((s : ℝ) / (m : ℝ)) -
          ((s : ℝ) - 1) * (1 - (s : ℝ) / (m : ℝ)) = 1 - (s : ℝ) / (m : ℝ) := by
        field_simp [ne_of_gt hm_pos]; ring
      linarith
    have h1r_pow : (1 - r) ^ ((m - 2) - (s - 2)) = (1 - r) ^ ((m - 2) - (s - 1)) * (1 - r) := by
      rw [show (m - 2) - (s - 2) = ((m - 2) - (s - 1)) + 1 by omega, pow_succ]
    have hr_pow : r ^ (s - 1) = r ^ (s - 2) * r := by
      rw [show s - 1 = (s - 2) + 1 by omega, pow_succ]
    have hfac_pos : 0 < (Nat.choose (m - 2) (s - 2) : ℝ) * r ^ (s - 2) * (1 - r) ^ ((m - 2) - (s - 1)) := by
      have : (0 : ℝ) < (Nat.choose (m - 2) (s - 2) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : s - 2 ≤ m - 2)
      positivity
    have hs1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by
      have : 1 ≤ s - 1 := by omega
      positivity
    apply lt_of_mul_lt_mul_left _ (le_of_lt hs1_pos)
    dsimp [g]
    rw [h1r_pow, hr_pow]
    have hL : ((s - 1 : ℕ) : ℝ) *
        ((Nat.choose (m - 2) (s - 2) : ℝ) * r ^ (s - 2) * ((1 - r) ^ ((m - 2) - (s - 1)) * (1 - r))) =
        (((s - 1 : ℕ) : ℝ) * (1 - r)) *
          ((Nat.choose (m - 2) (s - 2) : ℝ) * r ^ (s - 2) * (1 - r) ^ ((m - 2) - (s - 1))) := by
      ring
    have hR : ((s - 1 : ℕ) : ℝ) *
        ((Nat.choose (m - 2) (s - 1) : ℝ) * (r ^ (s - 2) * r) * (1 - r) ^ ((m - 2) - (s - 1))) =
        ((((s - 1 : ℕ) : ℝ) * (Nat.choose (m - 2) (s - 1) : ℝ)) * r) *
          (r ^ (s - 2) * (1 - r) ^ ((m - 2) - (s - 1))) := by
      ring
    rw [hL, hR, hch]
    have hR2 : (((m - s : ℕ) : ℝ) * (Nat.choose (m - 2) (s - 2) : ℝ) * r) *
        (r ^ (s - 2) * (1 - r) ^ ((m - 2) - (s - 1))) =
        (((m - s : ℕ) : ℝ) * r) *
          ((Nat.choose (m - 2) (s - 2) : ℝ) * r ^ (s - 2) * (1 - r) ^ ((m - 2) - (s - 1))) := by ring
    rw [hR2]
    exact mul_lt_mul_of_pos_right hcoef hfac_pos

private lemma hoeffding_pad_cdf (n j : ℕ) (c : ℝ) :
    pbCDF (fun i : Fin (n + 1) => if i.1 < n then c else 0) Finset.univ j =
      pbCDF (fun _ : Fin n => c) Finset.univ j := by
  let qPad : Fin (n + 1) → ℝ := fun i => if i.1 < n then c else 0
  have hlast_zero : qPad (Fin.last n) = 0 := by simp [qPad]
  set Slast : Finset (Fin (n + 1)) := Finset.univ.erase (Fin.last n)
  have huniv : (Finset.univ : Finset (Fin (n + 1))) = insert (Fin.last n) Slast :=
    (Finset.insert_erase (Finset.mem_univ (Fin.last n))).symm
  have hnot : Fin.last n ∉ Slast := Finset.notMem_erase _ _
  have hdrop : pbCDF qPad Finset.univ j = pbCDF qPad Slast j := by
    rw [huniv]
    cases j with
    | zero => rw [pbCDF_insert_zero qPad Slast _ hnot, hlast_zero]; ring
    | succ j => rw [pbCDF_insert_succ qPad Slast _ hnot j, hlast_zero]; ring
  change pbCDF qPad Finset.univ j = _
  rw [hdrop]
  symm
  unfold pbCDF
  apply Finset.sum_congr rfl
  intro ℓ _
  unfold pbPMF
  refine Finset.sum_bij (fun B _ => B.image Fin.castSucc) ?_ ?_ ?_ ?_
  · intro B hB
    rw [Finset.mem_powersetCard] at hB ⊢
    refine ⟨?_, by rw [Finset.card_image_of_injective _ (Fin.castSucc_injective n), hB.2]⟩
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last y, Finset.mem_univ _⟩
  · intro B1 _ B2 _ hEq
    ext y
    have hiff : Fin.castSucc y ∈ B1.image Fin.castSucc ↔ Fin.castSucc y ∈ B2.image Fin.castSucc := by
      rw [hEq]
    simpa [Finset.mem_image, (Fin.castSucc_injective n).eq_iff] using hiff
  · intro A hA
    rw [Finset.mem_powersetCard] at hA
    let B : Finset (Fin n) := Finset.univ.filter fun y => Fin.castSucc y ∈ A
    have himg : B.image Fin.castSucc = A := by
      ext x
      simp only [Finset.mem_image, B, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hxA
        have hxne : x ≠ Fin.last n := (Finset.mem_erase.mp (hA.1 hxA)).1
        have hxlt : x.1 < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp x.2) (fun h => hxne (Fin.ext h))
        have hxeq : (⟨x.1, hxlt⟩ : Fin n).castSucc = x := Fin.ext rfl
        exact ⟨⟨x.1, hxlt⟩, by rwa [hxeq], hxeq⟩
    refine ⟨B, ?_, himg⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [← hA.2, ← himg, Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
  · intro B _
    have hsdiff : Slast \ B.image Fin.castSucc = (Finset.univ \ B).image Fin.castSucc := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and, Slast,
        Finset.mem_erase, and_true]
      constructor
      · rintro ⟨hxne, hnot⟩
        have hxlt : x.1 < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp x.2) (fun h => hxne (Fin.ext h))
        refine ⟨⟨x.1, hxlt⟩, ?_, by ext; rfl⟩
        intro hyB
        exact hnot ⟨⟨x.1, hxlt⟩, hyB, by ext; rfl⟩
      · rintro ⟨y, hyB, rfl⟩
        refine ⟨Fin.castSucc_ne_last y, ?_⟩
        rintro ⟨y', hy'B, heq⟩
        exact hyB ((Fin.castSucc_injective n heq) ▸ hy'B)
    unfold pbWeight
    rw [hsdiff, Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective n h),
      Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective n h)]
    congr 1
    · exact Finset.prod_congr rfl fun y _ => by simp [qPad, y.isLt]
    · exact Finset.prod_congr rfl fun y _ => by simp [qPad, y.isLt]

private lemma hoeffding_no_one {N k j d m s : ℕ} {r : ℝ} (qs : Fin N → ℝ) (i0 i1 : Fin N)
    (hj : j < k) (hd_le_j : d ≤ j) (hs_def : s = k - d) (hs_pos : 1 ≤ s) (hsm : s < m) (hm2 : 2 ≤ m)
    (hr0 : 0 < r) (hr1 : r < 1) (hr_eq : r = (s : ℝ) / (m : ℝ))
    (hi0_r : qs i0 = r) (hi1_one : qs i1 = 1)
    (h3 : ∀ i ∈ (Finset.univ : Finset (Fin N)), qs i = 0 ∨ qs i = r ∨ qs i = 1)
    (hd_eq : (Finset.univ.filter (fun i : Fin N => qs i = 1)).card = d)
    (hm_eq : (Finset.univ.filter (fun i : Fin N => qs i = r)).card = m)
    (hqs_in : (∀ i, 0 ≤ qs i ∧ qs i ≤ 1) ∧ ∑ i, qs i = (k : ℝ))
    (hqs_max : ∀ q : Fin N → ℝ, ((∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧ ∑ i, q i = (k : ℝ)) →
      pbCDF q Finset.univ j ≤ pbCDF qs Finset.univ j)
    (hupd_K : ∀ (q : Fin N → ℝ), ((∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧ ∑ i, q i = (k : ℝ)) →
      ∀ (a b : Fin N), a ≠ b → ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → x + y = q a + q b →
        (∀ i, 0 ≤ Function.update (Function.update q a x) b y i ∧
          Function.update (Function.update q a x) b y i ≤ 1) ∧
        ∑ i, Function.update (Function.update q a x) b y i = (k : ℝ)) :
    False := by
  classical
  have hne : i1 ≠ i0 := by intro h; rw [h, hi0_r] at hi1_one; linarith
  have hi0_mem_r : i0 ∈ Finset.univ.filter (fun a : Fin N => qs a = r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0_r⟩
  have hd1 : 1 ≤ d := by
    rw [← hd_eq]; exact Finset.card_pos.mpr ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ i1, hi1_one⟩⟩
  have hj_pos : 1 ≤ j := by omega
  set S : Finset (Fin N) := (Finset.univ.erase i1).erase i0
  have h3S : ∀ a ∈ S, qs a = 0 ∨ qs a = r ∨ qs a = 1 := fun a _ => h3 a (Finset.mem_univ a)
  have hdS : (S.filter (fun a => qs a = 1)).card = d - 1 := by
    have heq : S.filter (fun a => qs a = 1) =
        (Finset.univ.filter (fun a => qs a = 1)).erase i1 := by
      ext a; simp only [Finset.mem_filter, S, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      constructor
      · rintro ⟨⟨_, ha1⟩, ha_eq⟩; exact ⟨ha1, ha_eq⟩
      · rintro ⟨ha1, ha_eq⟩
        refine ⟨⟨?_, ha1⟩, ha_eq⟩
        rintro rfl; linarith
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i1, hi1_one⟩), hd_eq]
  have hmS : (S.filter (fun a => qs a = r)).card = m - 1 := by
    have heq : S.filter (fun a => qs a = r) =
        (Finset.univ.filter (fun a => qs a = r)).erase i0 := by
      ext a; simp only [Finset.mem_filter, S, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      constructor
      · rintro ⟨⟨ha0, _⟩, har⟩; exact ⟨ha0, har⟩
      · rintro ⟨ha0, har⟩
        refine ⟨⟨ha0, ?_⟩, har⟩
        rintro rfl; linarith
    rw [heq, Finset.card_erase_of_mem hi0_mem_r, hm_eq]
  have hpmfS := pbPMF_three_valued_h qs S r hr0 hr1 h3S
  set t := j - (d - 1)
  have ht_pos : 1 ≤ t := by omega
  have ht_le_s : t ≤ s := by omega
  by_cases hts : t < s
  · have hB2_pos : 0 < pbPMF qs S j - (if j = 0 then 0 else pbPMF qs S (j - 1)) := by
      rw [if_neg (by omega : j ≠ 0), hpmfS j, hpmfS (j - 1)]
      dsimp only
      rw [hdS, hmS, if_neg (by omega : ¬ j < d - 1), if_neg (by omega : ¬ j - 1 < d - 1),
        show j - 1 - (d - 1) = t - 1 by omega, hr_eq]
      have := binom_term_lt_of_lt m s t hs_pos hsm ht_pos hts
      linarith
    set r' : ℝ := (1 + r) / 2
    have hmem := hupd_K qs hqs_in i1 i0 hne r' r'
      (by dsimp [r']; linarith) (by dsimp [r']; linarith)
      (by dsimp [r']; linarith) (by dsimp [r']; linarith) (by rw [hi1_one, hi0_r]; dsimp [r']; ring)
    have h1 := pbCDF_two_var qs i1 i0 hne j r' r'
    have h2 := pbCDF_two_var qs i1 i0 hne j (qs i1) (qs i0)
    have hself : Function.update (Function.update qs i1 (qs i1)) i0 (qs i0) = qs := by simp
    rw [hself] at h2
    have hprod_gt : qs i1 * qs i0 < r' * r' := by
      rw [hi1_one, hi0_r]; dsimp [r']
      have : 0 < (1 - r) ^ 2 := sq_pos_of_ne_zero (by linarith)
      nlinarith
    have hgt : pbCDF qs Finset.univ j <
        pbCDF (Function.update (Function.update qs i1 r') i0 r') Finset.univ j := by
      rw [h1, h2]
      have hsum_eq : r' + r' = qs i1 + qs i0 := by rw [hi1_one, hi0_r]; dsimp [r']; ring
      rw [hsum_eq]
      have hdiff : (r' * r' - qs i1 * qs i0) *
          (pbPMF qs S j - (if j = 0 then 0 else pbPMF qs S (j - 1))) > 0 :=
        mul_pos (sub_pos.mpr hprod_gt) hB2_pos
      dsimp [S] at hdiff
      linarith
    linarith [hqs_max _ hmem]
  · have hts_eq : t = s := by omega
    have hB2_zero : pbPMF qs S j - (if j = 0 then 0 else pbPMF qs S (j - 1)) = 0 := by
      rw [if_neg (by omega : j ≠ 0), hpmfS j, hpmfS (j - 1)]
      dsimp only
      rw [hdS, hmS, if_neg (by omega : ¬ j < d - 1), if_neg (by omega : ¬ j - 1 < d - 1),
        show j - 1 - (d - 1) = s - 1 by omega, show j - (d - 1) = s by omega, hr_eq]
      have := binom_term_eq_at_s m s hs_pos hsm
      linarith
    set r' : ℝ := (1 + r) / 2
    set q1 := Function.update (Function.update qs i1 r') i0 r'
    have hq1_K := hupd_K qs hqs_in i1 i0 hne r' r'
      (by dsimp [r']; linarith) (by dsimp [r']; linarith)
      (by dsimp [r']; linarith) (by dsimp [r']; linarith) (by rw [hi1_one, hi0_r]; dsimp [r']; ring)
    have hFq1 : pbCDF q1 Finset.univ j = pbCDF qs Finset.univ j := by
      have h1 := pbCDF_two_var qs i1 i0 hne j r' r'
      have h2 := pbCDF_two_var qs i1 i0 hne j (qs i1) (qs i0)
      have hself : Function.update (Function.update qs i1 (qs i1)) i0 (qs i0) = qs := by simp
      rw [hself] at h2
      dsimp [q1]
      rw [h1, h2]
      have hsum_eq : r' + r' = qs i1 + qs i0 := by rw [hi1_one, hi0_r]; dsimp [r']; ring
      rw [hsum_eq]
      dsimp [S] at hB2_zero
      rw [hB2_zero]; ring
    have hex_i2 : ∃ i2 : Fin N, i2 ≠ i0 ∧ qs i2 = r := by
      have hcard : 1 < (Finset.univ.filter (fun a : Fin N => qs a = r)).card := by omega
      rcases Finset.exists_mem_ne hcard i0 with ⟨i2, hi2m, hi2ne⟩
      exact ⟨i2, hi2ne, (Finset.mem_filter.mp hi2m).2⟩
    rcases hex_i2 with ⟨i2, hi2_ne_i0, hi2_r⟩
    have hi2_ne_i1 : i2 ≠ i1 := by intro h; rw [h, hi1_one] at hi2_r; linarith
    have hq1_i1 : q1 i1 = r' := by
      dsimp [q1]; rw [Function.update_of_ne hne, Function.update_self]
    have hq1_i0 : q1 i0 = r' := by dsimp [q1]; rw [Function.update_self]
    have hq1_i2 : q1 i2 = r := by
      dsimp [q1]; rw [Function.update_of_ne hi2_ne_i0, Function.update_of_ne hi2_ne_i1]; exact hi2_r
    set S1 : Finset (Fin N) := (Finset.univ.erase i1).erase i2
    set S2 : Finset (Fin N) := S1.erase i0
    have hi0_S1 : i0 ∈ S1 :=
      Finset.mem_erase.mpr ⟨hi2_ne_i0.symm, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i0⟩⟩
    have hi0_not_S2 : i0 ∉ S2 := Finset.notMem_erase i0 S1
    have hS1_eq : S1 = insert i0 S2 := (Finset.insert_erase hi0_S1).symm
    have hq1_S2 : ∀ a ∈ S2, q1 a = qs a := by
      intro a ha
      have ha0 : a ≠ i0 := (Finset.mem_erase.mp ha).1
      have ha1 : a ≠ i1 :=
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha))).1
      dsimp [q1]; rw [Function.update_of_ne ha0, Function.update_of_ne ha1]
    have h3S2 : ∀ a ∈ S2, qs a = 0 ∨ qs a = r ∨ qs a = 1 := fun a _ => h3 a (Finset.mem_univ a)
    have hdS2 : (S2.filter (fun a => qs a = 1)).card = d - 1 := by
      have heq : S2.filter (fun a => qs a = 1) =
          (Finset.univ.filter (fun a => qs a = 1)).erase i1 := by
        ext a; simp only [Finset.mem_filter, S2, S1, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        constructor
        · rintro ⟨⟨_, _, ha1⟩, ha_eq⟩; exact ⟨ha1, ha_eq⟩
        · rintro ⟨ha1, ha_eq⟩
          refine ⟨⟨?_, ?_, ha1⟩, ha_eq⟩
          · rintro rfl; linarith
          · rintro rfl; linarith
      rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i1, hi1_one⟩), hd_eq]
    have hmS2 : (S2.filter (fun a => qs a = r)).card = m - 2 := by
      have heq : S2.filter (fun a => qs a = r) =
          ((Finset.univ.filter (fun a => qs a = r)).erase i0).erase i2 := by
        ext a; simp only [Finset.mem_filter, S2, S1, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        constructor
        · rintro ⟨⟨ha0, ha2, _⟩, har⟩; exact ⟨ha2, ha0, har⟩
        · rintro ⟨ha2, ha0, har⟩
          refine ⟨⟨ha0, ha2, ?_⟩, har⟩
          rintro rfl; linarith
      rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi2_ne_i0,
            Finset.mem_filter.mpr ⟨Finset.mem_univ i2, hi2_r⟩⟩),
        Finset.card_erase_of_mem hi0_mem_r, hm_eq]
      omega
    have hpmfS2 := pbPMF_three_valued_h qs S2 r hr0 hr1 h3S2
    have hS_eq : S = insert i2 S2 := by
      ext a
      simp only [S, S2, S1, Finset.mem_erase, Finset.mem_insert, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨ha0, ha1⟩
        by_cases ha2 : a = i2
        · exact Or.inl ha2
        · exact Or.inr ⟨ha0, ha2, ha1⟩
      · rintro (rfl | ⟨ha0, _, ha1⟩)
        · exact ⟨hi2_ne_i0, hi2_ne_i1⟩
        · exact ⟨ha0, ha1⟩
    have hi2_not_S2 : i2 ∉ S2 := fun h =>
      (Finset.notMem_erase i2 (Finset.univ.erase i1)) (Finset.mem_of_mem_erase h)
    have hpmfS_ins : ∀ u, pbPMF qs S (u + 1) = (1 - r) * pbPMF qs S2 (u + 1) + r * pbPMF qs S2 u := by
      intro u; rw [hS_eq, pbPMF_insert_succ_h qs S2 i2 hi2_not_S2 u, hi2_r]
    have hpmfS1_ins : ∀ u, pbPMF q1 S1 (u + 1) = (1 - r') * pbPMF qs S2 (u + 1) + r' * pbPMF qs S2 u := by
      intro u
      rw [hS1_eq, pbPMF_insert_succ_h q1 S2 i0 hi0_not_S2 u, hq1_i0,
        pbPMF_congr_set_h q1 qs S2 hq1_S2 (u + 1), pbPMF_congr_set_h q1 qs S2 hq1_S2 u]
    have hpmfS_zero : pbPMF qs S 0 = (1 - r) * pbPMF qs S2 0 := by
      rw [hS_eq, pbPMF_insert_zero_h qs S2 i2 hi2_not_S2, hi2_r]
    have hpmfS1_zero : pbPMF q1 S1 0 = (1 - r') * pbPMF qs S2 0 := by
      rw [hS1_eq, pbPMF_insert_zero_h q1 S2 i0 hi0_not_S2, hq1_i0,
        pbPMF_congr_set_h q1 qs S2 hq1_S2 0]
    set g2 : ℕ → ℝ := fun u =>
      (Nat.choose (m - 2) u : ℝ) * r ^ u * (1 - r) ^ ((m - 2) - u)
    have hpeak := binom_m2_peak m s hm2 hs_pos hsm
    have hB2_q1_pos : 0 < pbPMF q1 S1 j - (if j = 0 then 0 else pbPMF q1 S1 (j - 1)) := by
      rw [if_neg (by omega : j ≠ 0)]
      have hr'_gt : r < r' := by dsimp [r']; linarith
      by_cases hj1 : j = 1
      · have hd_is1 : d = 1 := by omega
        have hs_is1 : s = 1 := by omega
        have h1 := hpmfS1_ins 0
        have h2 := hpmfS_ins 0
        rw [hj1, h1, hpmfS1_zero]
        rw [hj1, if_neg (by omega : 1 ≠ 0), h2, hpmfS_zero] at hB2_zero
        have hS2_1 : pbPMF qs S2 1 = g2 s := by
          rw [hpmfS2 1]; dsimp only; rw [hdS2, hmS2, hd_is1, hs_is1]
          simp only [Nat.sub_self, not_lt_zero, ↓reduceIte, Nat.sub_zero]; rfl
        have hS2_0 : pbPMF qs S2 0 = g2 (s - 1) := by
          rw [hpmfS2 0]; dsimp only; rw [hdS2, hmS2, hd_is1, hs_is1]
          simp only [Nat.sub_self, not_lt_zero, ↓reduceIte, Nat.sub_zero]; rfl
        have hdiff : ((1 - r') * pbPMF qs S2 1 + r' * pbPMF qs S2 0 - (1 - r') * pbPMF qs S2 0) -
            ((1 - r) * pbPMF qs S2 1 + r * pbPMF qs S2 0 - (1 - r) * pbPMF qs S2 0) =
            (r' - r) * (2 * pbPMF qs S2 0 - pbPMF qs S2 1) := by ring
        have hpeak1 : g2 s < g2 (s - 1) := by
          have := hpeak.1; dsimp only at this; rwa [← hr_eq] at this
        have hg0_pos : 0 < g2 (s - 1) := by
          dsimp [g2]; rw [hs_is1]
          simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
            one_mul, Nat.sub_zero]
          have : 0 < 1 - r := by linarith
          positivity
        rw [show (0 : ℕ) + 1 = 1 from rfl] at hB2_zero ⊢
        rw [hS2_1, hS2_0] at hdiff hB2_zero ⊢
        have hmul_pos : 0 < (r' - r) * (2 * g2 (s - 1) - g2 s) :=
          mul_pos (sub_pos.mpr hr'_gt) (by linarith)
        linarith
      · have hj2 : 2 ≤ j := by omega
        have h1a := hpmfS1_ins (j - 1)
        have h1b := hpmfS1_ins (j - 2)
        have h2a := hpmfS_ins (j - 1)
        have h2b := hpmfS_ins (j - 2)
        rw [show j - 1 + 1 = j by omega] at h1a h2a
        rw [show j - 2 + 1 = j - 1 by omega] at h1b h2b
        rw [if_neg (by omega : j ≠ 0), h2a, h2b] at hB2_zero
        rw [h1a, h1b]
        have hdiff :
            ((1 - r') * pbPMF qs S2 j + r' * pbPMF qs S2 (j - 1) -
              ((1 - r') * pbPMF qs S2 (j - 1) + r' * pbPMF qs S2 (j - 2))) -
            ((1 - r) * pbPMF qs S2 j + r * pbPMF qs S2 (j - 1) -
              ((1 - r) * pbPMF qs S2 (j - 1) + r * pbPMF qs S2 (j - 2))) =
            (r' - r) * (2 * pbPMF qs S2 (j - 1) - pbPMF qs S2 j - pbPMF qs S2 (j - 2)) := by
          ring
        have hS2_j : pbPMF qs S2 j = g2 s := by
          rw [hpmfS2 j]; dsimp only; rw [hdS2, hmS2, if_neg (by omega : ¬ j < d - 1),
            show j - (d - 1) = s by omega]
        have hS2_jm1 : pbPMF qs S2 (j - 1) = g2 (s - 1) := by
          rw [hpmfS2 (j - 1)]; dsimp only; rw [hdS2, hmS2, if_neg (by omega : ¬ j - 1 < d - 1),
            show j - 1 - (d - 1) = s - 1 by omega]
        have hpeak1 : g2 s < g2 (s - 1) := by
          have := hpeak.1; dsimp only at this; rwa [← hr_eq] at this
        have hlt2 : pbPMF qs S2 (j - 2) < g2 (s - 1) := by
          rw [hpmfS2 (j - 2)]; dsimp only; rw [hdS2, hmS2]
          by_cases hlt : j - 2 < d - 1
          · rw [if_pos hlt]
            dsimp [g2]
            have : (0 : ℝ) < (Nat.choose (m - 2) (s - 1) : ℝ) := by
              exact_mod_cast Nat.choose_pos (by omega : s - 1 ≤ m - 2)
            have : 0 < 1 - r := by linarith
            positivity
          · rw [if_neg hlt, show j - 2 - (d - 1) = s - 2 by omega]
            have hs2 : 1 < s := by omega
            have := hpeak.2 hs2; dsimp only at this; rwa [← hr_eq] at this
        rw [hS2_j, hS2_jm1] at hdiff hB2_zero ⊢
        have hmul_pos : 0 < (r' - r) * (2 * g2 (s - 1) - g2 s - pbPMF qs S2 (j - 2)) :=
          mul_pos (sub_pos.mpr hr'_gt) (by linarith)
        linarith
    set avg : ℝ := (r' + r) / 2
    have hmem := hupd_K q1 hq1_K i1 i2 hi2_ne_i1.symm avg avg
      (by dsimp [avg, r']; linarith) (by dsimp [avg, r']; linarith)
      (by dsimp [avg, r']; linarith) (by dsimp [avg, r']; linarith)
      (by rw [hq1_i1, hq1_i2]; dsimp [avg]; ring)
    have h1 := pbCDF_two_var q1 i1 i2 hi2_ne_i1.symm j avg avg
    have h2 := pbCDF_two_var q1 i1 i2 hi2_ne_i1.symm j (q1 i1) (q1 i2)
    have hself : Function.update (Function.update q1 i1 (q1 i1)) i2 (q1 i2) = q1 := by simp
    rw [hself] at h2
    have hprod_gt : q1 i1 * q1 i2 < avg * avg := by
      rw [hq1_i1, hq1_i2]; dsimp [avg, r']
      have : 0 < (1 - r) ^ 2 := sq_pos_of_ne_zero (by linarith)
      nlinarith
    have hgt : pbCDF q1 Finset.univ j <
        pbCDF (Function.update (Function.update q1 i1 avg) i2 avg) Finset.univ j := by
      rw [h1, h2]
      have hsum_eq : avg + avg = q1 i1 + q1 i2 := by rw [hq1_i1, hq1_i2]; dsimp [avg]; ring
      rw [hsum_eq]
      have hdiff : (avg * avg - q1 i1 * q1 i2) *
          (pbPMF q1 S1 j - (if j = 0 then 0 else pbPMF q1 S1 (j - 1))) > 0 :=
        mul_pos (sub_pos.mpr hprod_gt) hB2_q1_pos
      dsimp [S1] at hdiff
      linarith
    linarith [hqs_max _ hmem, hFq1]

theorem solution (k n j : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (hj : j < k) :
    pbCDF (fun _ : Fin n => (k : ℝ) / (n : ℝ)) Finset.univ j ≤
      pbCDF (fun _ : Fin (n + 1) => (k : ℝ) / ((n + 1 : ℕ) : ℝ)) Finset.univ j := by
  classical
  set N : ℕ := n + 1
  have hkN : k < N := by omega
  set K : Set (Fin N → ℝ) := {q | (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧ ∑ i, q i = (k : ℝ)}
  set qConst : Fin N → ℝ := fun _ => (k : ℝ) / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hqConst_K : qConst ∈ K := by
    refine ⟨fun _ => ⟨by dsimp [qConst]; positivity, ?_⟩, ?_⟩
    · dsimp [qConst]; rw [div_le_one hN_pos]; exact_mod_cast le_of_lt hkN
    · simp [qConst, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      field_simp [ne_of_gt hN_pos]
  have hqConst_pos : 0 < pbCDF qConst Finset.univ j := by
    have h0_pos : 0 < pbPMF qConst Finset.univ 0 := by
      unfold pbPMF pbWeight
      simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty,
        Finset.sdiff_empty, one_mul, qConst]
      have h1 : 0 < 1 - (k : ℝ) / (N : ℝ) := by
        rw [sub_pos, div_lt_one hN_pos]; exact_mod_cast hkN
      exact Finset.prod_pos fun _ _ => h1
    have hle : pbPMF qConst Finset.univ 0 ≤ pbCDF qConst Finset.univ j := by
      unfold pbCDF
      exact Finset.single_le_sum (fun ℓ _ => pbPMF_nonneg_h qConst Finset.univ
        (fun i _ => hqConst_K.1 i) ℓ) (Finset.mem_range.mpr (Nat.succ_pos j))
    linarith
  have hK_compact : IsCompact K := by
    have hcube : IsCompact (Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hclosed : IsClosed {q : Fin N → ℝ | ∑ i, q i = (k : ℝ)} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    have hEq : K = (Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) 1) ∩
        {q : Fin N → ℝ | ∑ i, q i = (k : ℝ)} := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
        Set.mem_ofPred_eq, K]
    rw [hEq]
    exact hcube.inter_right hclosed
  set F : (Fin N → ℝ) → ℝ := fun q => pbCDF q Finset.univ j
  rcases hK_compact.exists_isMaxOn ⟨qConst, hqConst_K⟩ (continuous_pbCDF j).continuousOn with
    ⟨q0, hq0K, hq0max⟩
  -- Maximize bdCount among maximizers of F on K
  set bdCount : (Fin N → ℝ) → ℕ := fun q =>
    (Finset.univ.filter (fun i : Fin N => q i = 0 ∨ q i = 1)).card
  set P : ℕ → Prop := fun m => ∃ q ∈ K, F q = F q0 ∧ bdCount q = m
  have hP_ub : ∀ m, P m → m ≤ N := by
    rintro m ⟨q, _, _, rfl⟩; exact (Finset.card_le_univ _).trans (by simp)
  set M := Nat.findGreatest P N
  have hPM : P M := Nat.findGreatest_spec (m := bdCount q0)
    (hP_ub _ ⟨q0, hq0K, rfl, rfl⟩) ⟨q0, hq0K, rfl, rfl⟩
  rcases hPM with ⟨qs, hqsK, hqs_eq, hqs_cnt⟩
  have hqs_max : ∀ q ∈ K, F q ≤ F qs := fun q hq => by rw [hqs_eq]; exact hq0max hq
  have hFqs_pos : 0 < F qs := lt_of_lt_of_le hqConst_pos (hqs_max qConst hqConst_K)
  -- Helper: updating two coordinates preserving their sum stays in K
  have hupd_K : ∀ (q : Fin N → ℝ), q ∈ K → ∀ (i1 i2 : Fin N), i1 ≠ i2 →
      ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → x + y = q i1 + q i2 →
      Function.update (Function.update q i1 x) i2 y ∈ K := by
    intro q hqK i1 i2 hne x y hx0 hx1 hy0 hy1 hxy
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi2 : i = i2
      · subst hi2; simp [hy0, hy1]
      · rw [Function.update_of_ne hi2]
        by_cases hi1 : i = i1
        · subst hi1; simp [hx0, hx1]
        · rw [Function.update_of_ne hi1]; exact hqK.1 i
    · have hsum_diff :
          (∑ i : Fin N, Function.update (Function.update q i1 x) i2 y i) - (∑ i : Fin N, q i) =
          (x + y) - (q i1 + q i2) := by
        have h1 := Finset.add_sum_erase Finset.univ
          (Function.update (Function.update q i1 x) i2 y) (Finset.mem_univ i2)
        have h2 := Finset.add_sum_erase (Finset.univ.erase i2)
          (Function.update (Function.update q i1 x) i2 y)
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩)
        have h3 := Finset.add_sum_erase Finset.univ q (Finset.mem_univ i2)
        have h4 := Finset.add_sum_erase (Finset.univ.erase i2) q
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩)
        have hrest :
            ∑ i ∈ (Finset.univ.erase i2).erase i1,
              Function.update (Function.update q i1 x) i2 y i =
            ∑ i ∈ (Finset.univ.erase i2).erase i1, q i := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
          have hi2 : i ≠ i2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
          rw [Function.update_of_ne hi2, Function.update_of_ne hi1]
        have hr1 : Function.update (Function.update q i1 x) i2 y i1 = x := by
          rw [Function.update_of_ne hne, Function.update_self]
        have hr2 : Function.update (Function.update q i1 x) i2 y i2 = y := by
          rw [Function.update_self]
        linarith
      linarith [hqK.2]
  -- Step 1: All interior coordinates of qs are equal
  have hinter_eq : ∀ i1 i2 : Fin N,
      0 < qs i1 → qs i1 < 1 → 0 < qs i2 → qs i2 < 1 → qs i1 = qs i2 := by
    intro i1 i2 h10 h11 h20 h21
    by_contra hne_val
    have hne : i1 ≠ i2 := fun h => hne_val (congrArg qs h)
    set S := (Finset.univ.erase i1).erase i2
    set B2 : ℝ := pbPMF qs S j - (if j = 0 then 0 else pbPMF qs S (j - 1))
    set c : ℝ := qs i1 + qs i2
    have hF_upd : ∀ x y : ℝ, x + y = c →
        F (Function.update (Function.update qs i1 x) i2 y) - F qs =
        B2 * (x * y - qs i1 * qs i2) := by
      intro x y hxy
      have h1 := pbCDF_two_var qs i1 i2 hne j x y
      have h2 := pbCDF_two_var qs i1 i2 hne j (qs i1) (qs i2)
      have hself : Function.update (Function.update qs i1 (qs i1)) i2 (qs i2) = qs := by simp
      rw [hself] at h2
      dsimp [F, B2, S] at h1 h2 ⊢
      rw [hxy] at h1
      dsimp [c] at h1
      linarith
    rcases lt_trichotomy B2 0 with hB2 | hB2 | hB2
    · -- B2 < 0: move one to boundary {0, 1}, strictly decreasing x * y so increasing F
      set x : ℝ := max 0 (c - 1)
      set y : ℝ := min 1 c
      have hxy : x + y = c := by
        dsimp [x, y]; by_cases hc : c ≤ 1
        · rw [max_eq_left (by linarith), min_eq_right hc]; ring
        · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
      have hmem := hupd_K qs hqsK i1 i2 hne x y (le_max_left _ _) (max_le (by norm_num) (by linarith))
        (le_min (by norm_num) (by linarith)) (min_le_left _ _) hxy
      have hprod_lt : x * y < qs i1 * qs i2 := by
        dsimp [x, y]; by_cases hc : c ≤ 1
        · rw [max_eq_left (by linarith), zero_mul]; exact mul_pos h10 h20
        · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; dsimp [c]; nlinarith
      have hdiff := hF_upd x y hxy
      have hgt : F qs < F (Function.update (Function.update qs i1 x) i2 y) := by nlinarith
      linarith [hqs_max _ hmem]
    · -- B2 = 0: move one to boundary {0, 1}, preserving F and strictly increasing bdCount
      set x : ℝ := max 0 (c - 1)
      set y : ℝ := min 1 c
      have hxy : x + y = c := by
        dsimp [x, y]; by_cases hc : c ≤ 1
        · rw [max_eq_left (by linarith), min_eq_right hc]; ring
        · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
      have hmem := hupd_K qs hqsK i1 i2 hne x y (le_max_left _ _) (max_le (by norm_num) (by linarith))
        (le_min (by norm_num) (by linarith)) (min_le_left _ _) hxy
      set q' := Function.update (Function.update qs i1 x) i2 y
      have hFeq : F q' = F q0 := by
        have := hF_upd x y hxy
        rw [hB2, zero_mul] at this
        linarith
      have hsub : Finset.univ.filter (fun i : Fin N => qs i = 0 ∨ qs i = 1) ⊂
          Finset.univ.filter (fun i : Fin N => q' i = 0 ∨ q' i = 1) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hi1 : i ≠ i1 := by rintro rfl; rcases hi with h | h <;> linarith
          have hi2 : i ≠ i2 := by rintro rfl; rcases hi with h | h <;> linarith
          dsimp [q']; rw [Function.update_of_ne hi2, Function.update_of_ne hi1]; exact hi
        · intro heq
          have hor : q' i1 = 0 ∨ q' i2 = 1 := by
            have hq1 : q' i1 = x := by dsimp [q']; rw [Function.update_of_ne hne, Function.update_self]
            have hq2 : q' i2 = y := by dsimp [q']; rw [Function.update_self]
            rw [hq1, hq2]; dsimp [x, y]
            by_cases hc : c ≤ 1
            · exact Or.inl (max_eq_left (by linarith))
            · exact Or.inr (min_eq_left (by linarith))
          rcases hor with h0 | h1
          · have hmem' : i1 ∈ Finset.univ.filter (fun i : Fin N => q' i = 0 ∨ q' i = 1) := by simp [h0]
            rw [← heq] at hmem'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem'
            rcases hmem' with h | h <;> linarith
          · have hmem' : i2 ∈ Finset.univ.filter (fun i : Fin N => q' i = 0 ∨ q' i = 1) := by simp [h1]
            rw [← heq] at hmem'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem'
            rcases hmem' with h | h <;> linarith
      have hgt : M < bdCount q' := by rw [← hqs_cnt]; exact Finset.card_lt_card hsub
      have hle : bdCount q' ≤ M := Nat.le_findGreatest (hP_ub _ ⟨q', hmem, hFeq, rfl⟩) ⟨q', hmem, hFeq, rfl⟩
      omega
    · -- B2 > 0: equalize (c/2, c/2), strictly increasing F
      have hmem := hupd_K qs hqsK i1 i2 hne (c / 2) (c / 2)
        (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
      have hdiff := hF_upd (c / 2) (c / 2) (by ring)
      have hsq : 0 < (qs i1 - qs i2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne_val)
      have hgt : F qs < F (Function.update (Function.update qs i1 (c / 2)) i2 (c / 2)) := by
        dsimp [c] at hdiff; nlinarith
      linarith [hqs_max _ hmem]
  -- Step 2: There must be at least one interior coordinate
  have hex_inter : ∃ i0 : Fin N, 0 < qs i0 ∧ qs i0 < 1 := by
    by_contra hno; push Not at hno
    have h01 : ∀ i ∈ (Finset.univ : Finset (Fin N)), qs i = 0 ∨ qs i = (1 / 2 : ℝ) ∨ qs i = 1 := by
      intro i _
      rcases eq_or_lt_of_le (hqsK.1 i).1 with h0 | hpos
      · exact Or.inl h0.symm
      · exact Or.inr (Or.inr (le_antisymm (hqsK.1 i).2 (hno i hpos)))
    have hpmf := pbPMF_three_valued_h qs Finset.univ (1 / 2) (by norm_num) (by norm_num) h01
    have hsum := sum_three_valued_h qs Finset.univ (1 / 2) (by norm_num) (by norm_num) h01
    set d := (Finset.univ.filter (fun i : Fin N => qs i = 1)).card
    have hm0 : (Finset.univ.filter (fun i : Fin N => qs i = (1 / 2 : ℝ))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      rcases eq_or_lt_of_le (hqsK.1 i).1 with h0 | hpos
      · linarith
      · linarith [hno i hpos]
    have hdk : d = k := by
      rw [hm0] at hsum; simp at hsum
      have : (d : ℝ) = (k : ℝ) := by linarith [hqsK.2]
      exact_mod_cast this
    have hF0 : F qs = 0 := by
      dsimp [F, pbCDF]
      apply Finset.sum_eq_zero
      intro ℓ hℓ
      rw [hpmf ℓ, if_pos (by have := Finset.mem_range.mp hℓ; omega)]
    linarith
  rcases hex_inter with ⟨i0, hr0, hr1⟩
  set r := qs i0
  have h3 : ∀ i ∈ (Finset.univ : Finset (Fin N)), qs i = 0 ∨ qs i = r ∨ qs i = 1 := by
    intro i _
    rcases eq_or_lt_of_le (hqsK.1 i).1 with h0 | hpos
    · exact Or.inl h0.symm
    · rcases eq_or_lt_of_le (hqsK.1 i).2 with h1 | hlt
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl (hinter_eq i i0 hpos hlt hr0 hr1))
  set d := (Finset.univ.filter (fun i : Fin N => qs i = 1)).card
  set m := (Finset.univ.filter (fun i : Fin N => qs i = r)).card
  have hsum_dm : (d : ℝ) + (m : ℝ) * r = (k : ℝ) := by
    have := sum_three_valued_h qs Finset.univ r hr0 hr1 h3
    linarith [hqsK.2]
  have hd_le_j : d ≤ j := by
    by_contra hgt
    have hj_lt_d : j < d := not_le.mp hgt
    have hpmf := pbPMF_three_valued_h qs Finset.univ r hr0 hr1 h3
    have hF0 : F qs = 0 := by
      dsimp [F, pbCDF]
      apply Finset.sum_eq_zero
      intro ℓ hℓ
      rw [hpmf ℓ, if_pos (by have := Finset.mem_range.mp hℓ; omega)]
    linarith
  have hd_lt_k : d < k := by omega
  set s : ℕ := k - d
  have hs_pos : 1 ≤ s := by omega
  have hm_pos : 1 ≤ m := by
    have : i0 ∈ Finset.univ.filter (fun i : Fin N => qs i = r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i0, rfl⟩
    exact Finset.card_pos.mpr ⟨i0, this⟩
  have hi0_mem_r : i0 ∈ Finset.univ.filter (fun a : Fin N => qs a = r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i0, rfl⟩
  have hr_eq : r = (s : ℝ) / (m : ℝ) := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hs_cast : (s : ℝ) = (k : ℝ) - (d : ℝ) := Nat.cast_sub (le_of_lt hd_lt_k)
    field_simp [hm_ne]; linarith
  have hsm : s < m := by
    have : (s : ℝ) < (m : ℝ) := by
      have hm_pos' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      rw [hr_eq, div_lt_one hm_pos'] at hr1
      exact hr1
    exact_mod_cast this
  have hm2 : 2 ≤ m := by omega
  -- Step 3: No coordinate of qs can be 0
  have hno_zero : ∀ i : Fin N, qs i ≠ 0 := by
    intro i1 hi1_zero
    have hne : i1 ≠ i0 := by intro h; rw [h] at hi1_zero; linarith
    set S := (Finset.univ.erase i1).erase i0
    have h3S : ∀ a ∈ S, qs a = 0 ∨ qs a = r ∨ qs a = 1 := fun a _ => h3 a (Finset.mem_univ a)
    have hdS : (S.filter (fun a => qs a = 1)).card = d := by
      have heq : S.filter (fun a => qs a = 1) = Finset.univ.filter (fun a => qs a = 1) := by
        ext a; simp only [Finset.mem_filter, S, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        constructor
        · intro h; exact h.2
        · intro ha1
          refine ⟨⟨?_, ?_⟩, ha1⟩
          · rintro rfl; linarith
          · rintro rfl; linarith
      rw [heq]
    have hmS : (S.filter (fun a => qs a = r)).card = m - 1 := by
      have heq : S.filter (fun a => qs a = r) =
          (Finset.univ.filter (fun a => qs a = r)).erase i0 := by
        ext a; simp only [Finset.mem_filter, S, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        constructor
        · rintro ⟨⟨ha0, _⟩, har⟩; exact ⟨ha0, har⟩
        · rintro ⟨ha0, har⟩
          refine ⟨⟨ha0, ?_⟩, har⟩
          rintro rfl; linarith
      rw [heq, Finset.card_erase_of_mem hi0_mem_r]
    have hpmfS := pbPMF_three_valued_h qs S r hr0 hr1 h3S
    have hB2_pos : 0 < pbPMF qs S j - (if j = 0 then 0 else pbPMF qs S (j - 1)) := by
      by_cases hjd : j = d
      · rw [hjd, hpmfS d]; simp only [hdS, hmS, lt_self_iff_false, ↓reduceIte, Nat.sub_self,
          Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
        by_cases hd0 : d = 0
        · rw [if_pos hd0, sub_zero]
          have : 0 < 1 - r := by linarith
          positivity
        · rw [if_neg hd0, hpmfS (d - 1)]
          simp only [hdS]
          rw [if_pos (by omega : d - 1 < d), sub_zero]
          have : 0 < 1 - r := by linarith
          positivity
      · have hj_gt_d : d < j := by omega
        have hj0 : j ≠ 0 := by omega
        rw [if_neg hj0, hpmfS j, hpmfS (j - 1)]
        simp only [hdS, hmS, if_neg (by omega : ¬ j < d), if_neg (by omega : ¬ j - 1 < d)]
        set t := j - d
        have ht1 : 1 ≤ t := by omega
        have hts : t < s := by omega
        have htm1 : j - 1 - d = t - 1 := by omega
        rw [htm1, hr_eq]
        have := binom_term_lt_of_lt m s t hs_pos hsm ht1 hts
        linarith
    -- Move (0, r) → (r/2, r/2)
    have hmem := hupd_K qs hqsK i1 i0 hne (r / 2) (r / 2)
      (by linarith) (by linarith) (by linarith) (by linarith) (by rw [hi1_zero]; dsimp [r]; ring)
    have h1 := pbCDF_two_var qs i1 i0 hne j (r / 2) (r / 2)
    have h2 := pbCDF_two_var qs i1 i0 hne j (qs i1) (qs i0)
    have hself : Function.update (Function.update qs i1 (qs i1)) i0 (qs i0) = qs := by simp
    rw [hself] at h2
    have hgt : F qs < F (Function.update (Function.update qs i1 (r / 2)) i0 (r / 2)) := by
      dsimp [F]
      rw [h1, h2, hi1_zero]
      have hsum_eq : r / 2 + r / 2 = 0 + qs i0 := by dsimp [r]; ring
      rw [hsum_eq]
      have hprod_pos : 0 < (r / 2) * (r / 2) := by positivity
      have hdiff : (r / 2) * (r / 2) * (pbPMF qs S j - (if j = 0 then 0 else pbPMF qs S (j - 1))) > 0 :=
        mul_pos hprod_pos hB2_pos
      dsimp [S] at hdiff
      linarith
    linarith [hqs_max _ hmem]
  -- Step 4: No coordinate of qs can be 1
  have hno_one : ∀ i : Fin N, qs i ≠ 1 := fun i1 hi1_one =>
    hoeffding_no_one qs i0 i1 hj hd_le_j rfl hs_pos hsm hm2 hr0 hr1 hr_eq rfl hi1_one h3 rfl rfl
      hqsK hqs_max hupd_K
  -- Step 5: Therefore qs = qConst!
  have hqs_eq_const : qs = qConst := by
    have hall_r : ∀ i : Fin N, qs i = r := fun i => by
      rcases h3 i (Finset.mem_univ i) with h0 | hr | h1
      · exact absurd h0 (hno_zero i)
      · exact hr
      · exact absurd h1 (hno_one i)
    have hr_val : r = (k : ℝ) / (N : ℝ) := by
      have hsum : ∑ i : Fin N, qs i = (N : ℝ) * r := by
        simp [hall_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [hqsK.2] at hsum
      field_simp [ne_of_gt hN_pos]; linarith
    funext i
    rw [hall_r i, hr_val]
  -- Step 6: Embed Bin(n, k/n) into K by padding a trailing 0
  let qPad : Fin N → ℝ := fun i => if i.1 < n then (k : ℝ) / (n : ℝ) else 0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans hk hkn
    positivity
  have hqPad_K : qPad ∈ K := by
    refine ⟨fun i => ?_, ?_⟩
    · dsimp [qPad]; split_ifs
      · exact ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hkn)⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · rw [Fin.sum_univ_castSucc]
      have hlast : qPad (Fin.last n) = 0 := by simp [qPad]
      have hinit : ∀ i : Fin n, qPad i.castSucc = (k : ℝ) / (n : ℝ) := fun i => by
        simp [qPad, i.isLt]
      simp only [hlast, hinit, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [ne_of_gt hn_pos]
  have hpad_cdf : pbCDF qPad Finset.univ j =
      pbCDF (fun _ : Fin n => (k : ℝ) / (n : ℝ)) Finset.univ j :=
    hoeffding_pad_cdf n j ((k : ℝ) / (n : ℝ))
  have hle := hqs_max qPad hqPad_K
  dsimp [F] at hle
  rw [hpad_cdf, hqs_eq_const] at hle
  exact hle
