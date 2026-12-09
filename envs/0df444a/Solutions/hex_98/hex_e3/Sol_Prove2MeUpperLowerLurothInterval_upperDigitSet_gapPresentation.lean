-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.upperDigitSet_gapPresentation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T12:26:04.741344+00:00
-- url     : https://prove2.me/submissions/64ea91ec-87a9-4ac0-bae0-553ce3acaf6f

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Definitions.hex_fb.hex_f2.Def_Prove2MeUpperLowerLurothInterval_GapPresentation
import Theorems.hex_ca.hex_a4.Thm_Prove2MeUpperLowerLurothInterval_upperDigitSet_subset_Icc

open Prove2MeUpperLowerLurothInterval
open scoped BigOperators

private noncomputable def lurothBranch' (d : ℕ) (t : ℝ) : ℝ :=
  1 / (d : ℝ) + ((d : ℝ) * ((d : ℝ) - 1))⁻¹ * t

private noncomputable def lurothWord' (w : List ℕ) (t : ℝ) : ℝ :=
  w.foldr lurothBranch' t

private noncomputable def wordScale (w : List ℕ) : ℝ :=
  (w.map (fun d => ((d : ℝ) * ((d : ℝ) - 1))⁻¹)).prod

private lemma wordScale_nil : wordScale [] = 1 := rfl

private lemma wordScale_cons (d : ℕ) (w : List ℕ) :
    wordScale (d :: w) = ((d : ℝ) * ((d : ℝ) - 1))⁻¹ * wordScale w := by
  simp [wordScale]

private lemma wordScale_append_singleton (w : List ℕ) (d : ℕ) :
    wordScale (w ++ [d]) = wordScale w * ((d : ℝ) * ((d : ℝ) - 1))⁻¹ := by
  simp [wordScale, List.map_append, List.prod_append]

private lemma lurothWord'_affine (w : List ℕ) (t : ℝ) :
    lurothWord' w t = lurothWord' w 0 + wordScale w * t := by
  induction w with
  | nil => simp [lurothWord', wordScale_nil]
  | cons d w' ih =>
    change lurothBranch' d (lurothWord' w' t) =
      lurothBranch' d (lurothWord' w' 0) + wordScale (d :: w') * t
    rw [ih, wordScale_cons]
    unfold lurothBranch'
    ring

private lemma lurothWord'_append_singleton (w : List ℕ) (d : ℕ) (t : ℝ) :
    lurothWord' (w ++ [d]) t = lurothWord' w (lurothBranch' d t) := by
  simp [lurothWord', List.foldr_append]

private lemma wordScale_pos_and_le (w : List ℕ) (hw : ∀ d ∈ w, 2 ≤ d) :
    0 < wordScale w ∧ wordScale w ≤ ((2 : ℝ)⁻¹) ^ w.length := by
  induction w with
  | nil => simp [wordScale_nil]
  | cons d w' ih =>
    have hdw : 2 ≤ d := hw d List.mem_cons_self
    have ih' := ih (fun x hx => hw x (List.mem_cons_of_mem d hx))
    have hd : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdw
    have hr_pos : 0 < ((d : ℝ) * ((d : ℝ) - 1))⁻¹ := inv_pos.mpr (by nlinarith)
    have hr_le : ((d : ℝ) * ((d : ℝ) - 1))⁻¹ ≤ (2 : ℝ)⁻¹ := by
      rw [inv_le_inv₀ (by nlinarith) (by norm_num)]
      nlinarith
    rw [wordScale_cons, List.length_cons, pow_succ']
    exact ⟨mul_pos hr_pos ih'.1, mul_le_mul hr_le ih'.2 ih'.1.le (by norm_num)⟩

private lemma lurothValue_succ (seq : ℕ → ℕ) (hseq : ∀ i, 2 ≤ seq i) :
    lurothValue seq = lurothBranch' (seq 0) (lurothValue (fun i => seq (i + 1))) := by
  have h2_le : ∀ i, (2 : ℝ) ≤ (seq i : ℝ) := fun i => by exact_mod_cast hseq i
  let term : ℕ → ℝ := fun i =>
    ((seq i : ℝ) * ∏ j ∈ Finset.range i, (seq j : ℝ) * ((seq j : ℝ) - 1))⁻¹
  have hprod_ge : ∀ i, (2 : ℝ) ^ i ≤ ∏ j ∈ Finset.range i, (seq j : ℝ) * ((seq j : ℝ) - 1) := by
    intro i
    induction i with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Finset.prod_range_succ]
      have hn : (2 : ℝ) ≤ (seq n : ℝ) * ((seq n : ℝ) - 1) := by nlinarith [h2_le n]
      exact mul_le_mul ih hn (by norm_num) (le_trans (by positivity) ih)
  have hsum : Summable term := by
    have hg : Summable (fun i : ℕ => (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ i) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 : ℝ)⁻¹
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hg
    · have hp := lt_of_lt_of_le (by positivity) (hprod_ge i)
      exact inv_nonneg.mpr (mul_pos (by linarith [h2_le i]) hp).le
    · have hpow_eq : (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ i = ((2 : ℝ) * (2 : ℝ) ^ i)⁻¹ := by
        rw [mul_inv, inv_pow]
      rw [hpow_eq]
      exact inv_anti₀ (by positivity) (mul_le_mul (h2_le i) (hprod_ge i) (by positivity) (by linarith [h2_le i]))
  have hsplit := hsum.tsum_eq_zero_add
  have ht0 : term 0 = 1 / (seq 0 : ℝ) := by simp [term]
  have hts : (fun i => term (i + 1)) = fun i =>
      ((seq 0 : ℝ) * ((seq 0 : ℝ) - 1))⁻¹ *
        ((seq (i + 1) : ℝ) * ∏ j ∈ Finset.range i, (seq (j + 1) : ℝ) * ((seq (j + 1) : ℝ) - 1))⁻¹ := by
    ext i
    dsimp [term]
    rw [Finset.prod_range_succ']
    have hseq0_ne : (seq 0 : ℝ) ≠ 0 := by linarith [h2_le 0]
    have hseq01_ne : (seq 0 : ℝ) - 1 ≠ 0 := by linarith [h2_le 0]
    have hseqi_ne : (seq (i + 1) : ℝ) ≠ 0 := by linarith [h2_le (i + 1)]
    have hprod_ne : (∏ j ∈ Finset.range i, (seq (j + 1) : ℝ) * ((seq (j + 1) : ℝ) - 1)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _
      have hj := h2_le (j + 1)
      exact mul_ne_zero (by linarith) (by linarith)
    field_simp
  change ∑' i, term i = lurothBranch' (seq 0) (lurothValue (fun i => seq (i + 1)))
  rw [hsplit, ht0, hts, tsum_mul_left]
  rfl

private lemma const_two_lurothValue : lurothValue (fun _ => 2) = 1 := by
  let term : ℕ → ℝ := fun i =>
    ((2 : ℝ) * ∏ j ∈ Finset.range i, (2 : ℝ) * ((2 : ℝ) - 1))⁻¹
  have hterm : ∀ i, term i = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ i := by
    intro i
    induction i with
    | zero => simp [term]
    | succ n ih =>
      dsimp [term] at ih ⊢
      rw [Finset.prod_range_succ]
      simp [pow_succ']
      ring
  have hsum : ∑' i, term i = 1 := by
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  exact hsum

private lemma const_k_lurothValue (k : ℕ) (hk : 2 ≤ k) :
    lurothValue (fun _ => k) = diameter k := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hdenom_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) - 1 := by nlinarith
  let r : ℝ := ((k : ℝ) * ((k : ℝ) - 1))⁻¹
  have hr_nonneg : 0 ≤ r := inv_nonneg.mpr (mul_pos hk_pos hk1_pos).le
  have hr_lt : r < 1 := by
    rw [inv_lt_one_iff₀]
    right
    nlinarith
  let term : ℕ → ℝ := fun i =>
    ((k : ℝ) * ∏ j ∈ Finset.range i, (k : ℝ) * ((k : ℝ) - 1))⁻¹
  have hterm : ∀ i, term i = (k : ℝ)⁻¹ * r ^ i := by
    intro i
    dsimp [term, r]
    rw [Finset.prod_const, Finset.card_range, mul_inv, inv_pow]
  change ∑' i, term i = diameter k
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt]
  unfold diameter
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
  have hdenom_ne : (k : ℝ) * ((k : ℝ) - 1) - 1 ≠ 0 := hdenom_pos.ne'
  dsimp [r]
  field_simp

private lemma lurothBranch'_one {d : ℕ} (hd : 2 ≤ d) :
    lurothBranch' d 1 = 1 / ((d : ℝ) - 1) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
  unfold lurothBranch'
  field_simp
  ring

private lemma lurothBranch'_k_diam (k : ℕ) (hk : 2 ≤ k) :
    lurothBranch' k (diameter k) = diameter k := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  have hdenom_ne : (k : ℝ) * ((k : ℝ) - 1) - 1 ≠ 0 := by nlinarith
  unfold lurothBranch' diameter
  field_simp
  ring

private lemma lurothBranch'_maps_Icc (k : ℕ) (hk : 3 ≤ k) (d : ℕ) (hd1 : 2 ≤ d) (hd2 : d ≤ k)
    {t : ℝ} (ht : t ∈ Set.Icc (diameter k) 1) :
    lurothBranch' d t ∈ Set.Icc (diameter k) 1 := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hd_le : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast hd2
  have hdiam_pos : 0 < diameter k := by unfold diameter; exact div_pos (by linarith) (by nlinarith)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have h1 : diameter k ≤ lurothBranch' d (diameter k) := by
    nth_rw 1 [← lurothBranch'_k_diam k (by omega)]
    unfold lurothBranch'
    have hinv1 : 1 / (k : ℝ) ≤ 1 / (d : ℝ) := one_div_le_one_div_of_le hd_pos hd_le
    have hinv2 : ((k : ℝ) * ((k : ℝ) - 1))⁻¹ ≤ ((d : ℝ) * ((d : ℝ) - 1))⁻¹ :=
      inv_anti₀ (mul_pos hd_pos hd1_pos) (mul_le_mul hd_le (by linarith) hd1_pos.le hk_pos.le)
    have hmul := mul_le_mul_of_nonneg_right hinv2 hdiam_pos.le
    linarith
  have h2 : lurothBranch' d (diameter k) ≤ lurothBranch' d t := by
    unfold lurothBranch'
    linarith [mul_le_mul_of_nonneg_left ht.1 (inv_nonneg.mpr (mul_pos hd_pos hd1_pos).le)]
  have h3 : lurothBranch' d t ≤ lurothBranch' d 1 := by
    unfold lurothBranch'
    linarith [mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.mpr (mul_pos hd_pos hd1_pos).le)]
  have h4 : lurothBranch' d 1 ≤ 1 := by
    rw [lurothBranch'_one hd1, div_le_one hd1_pos]
    linarith
  exact ⟨le_trans h1 h2, le_trans h3 h4⟩

private lemma lurothWord'_maps_Icc (k : ℕ) (hk : 3 ≤ k) (w : List ℕ) (hw : ∀ c ∈ w, 2 ≤ c ∧ c ≤ k)
    {t : ℝ} (ht : t ∈ Set.Icc (diameter k) 1) :
    lurothWord' w t ∈ Set.Icc (diameter k) 1 := by
  induction w with
  | nil => simpa [lurothWord'] using ht
  | cons c w' ih =>
    have hc := hw c List.mem_cons_self
    exact lurothBranch'_maps_Icc k hk c hc.1 hc.2 (ih (fun x hx => hw x (List.mem_cons_of_mem c hx)))

private lemma lurothWord'_mem_upper (k : ℕ) (w : List ℕ) (hw : ∀ d ∈ w, 2 ≤ d ∧ d ≤ k)
    {z : ℝ} (hz : z ∈ upperDigitSet k) : lurothWord' w z ∈ upperDigitSet k := by
  induction w with
  | nil => simpa [lurothWord'] using hz
  | cons d w' ih =>
    have hdw := hw d List.mem_cons_self
    have hz' := ih (fun x hx => hw x (List.mem_cons_of_mem d hx))
    rcases hz' with ⟨seq, hseq, hval⟩
    refine ⟨fun i => match i with | 0 => d | i + 1 => seq i, fun i => ?_, ?_⟩
    · cases i with
      | zero => exact hdw
      | succ i => exact hseq i
    · change lurothWord' (d :: w') z = lurothValue _
      change lurothBranch' d (lurothWord' w' z) = _
      rw [hval]
      symm
      exact lurothValue_succ _ (fun i => by cases i with | zero => exact hdw.1 | succ i => exact (hseq i).1)

private def allDigits (k : ℕ) : List ℕ :=
  (List.range (k - 1)).map (fun i => i + 2)

private lemma mem_allDigits (k : ℕ) (d : ℕ) : d ∈ allDigits k ↔ 2 ≤ d ∧ d ≤ k := by
  simp only [allDigits, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨d - 2, by omega, by omega⟩

private def wordsOfLen (k : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | L + 1 => (wordsOfLen k L).flatMap (fun w => (allDigits k).map (fun d => d :: w))

private lemma wordsOfLen_nonempty (k : ℕ) (hk : 2 ≤ k) (L : ℕ) : (wordsOfLen k L).length ≥ 1 := by
  induction L with
  | zero => simp [wordsOfLen]
  | succ L ih =>
    simp only [wordsOfLen, List.length_flatMap]
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by omega : 0 < (wordsOfLen k L).length))
    have hd_pos : 0 < ((allDigits k).map (fun d => d :: w)).length := by simp [allDigits]; omega
    have : 0 < ((wordsOfLen k L).map (fun w => ((allDigits k).map (fun d => d :: w)).length)).sum :=
      lt_of_lt_of_le hd_pos (List.le_sum_of_mem (List.mem_map.mpr ⟨w, hw, rfl⟩))
    omega

private lemma mem_wordsOfLen (k : ℕ) (L : ℕ) (w : List ℕ) :
    w ∈ wordsOfLen k L ↔ w.length = L ∧ ∀ d ∈ w, 2 ≤ d ∧ d ≤ k := by
  induction L generalizing w with
  | zero =>
    simp only [wordsOfLen, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ L ih =>
    simp only [wordsOfLen, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨w', hw', d, hd, rfl⟩
      obtain ⟨hlen, hmem⟩ := (ih w').mp hw'
      have hd' := (mem_allDigits k d).mp hd
      refine ⟨by simp [hlen], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hd'
      · exact hmem x hx
    · rintro ⟨hlen, hmem⟩
      cases w with
      | nil => simp at hlen
      | cons d w' =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        refine ⟨w', (ih w').mpr ⟨hlen, fun x hx => hmem x (List.mem_cons_of_mem d hx)⟩,
          d, (mem_allDigits k d).mpr (hmem d List.mem_cons_self), rfl⟩

private def levelList (k L : ℕ) : List (List ℕ × ℕ) :=
  (wordsOfLen k L).flatMap (fun w => ((List.range (k - 2)).map (· + 2)).map (fun d => (w, d)))

private lemma levelList_nonempty (k : ℕ) (hk : 3 ≤ k) (L : ℕ) : 0 < (levelList k L).length := by
  simp only [levelList, List.length_flatMap]
  have hwn := wordsOfLen_nonempty k (by omega : 2 ≤ k) L
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by omega : 0 < (wordsOfLen k L).length))
  have hd_pos : 0 < (((List.range (k - 2)).map (· + 2)).map (fun d => (w, d))).length := by simp; omega
  exact lt_of_lt_of_le hd_pos (List.le_sum_of_mem (List.mem_map.mpr ⟨w, hw, rfl⟩))

private def nthInLevels (k : ℕ) (hk : 3 ≤ k) (L idx : ℕ) : List ℕ × ℕ :=
  let cur := levelList k L
  if h : idx < cur.length then cur[idx]
  else
    have hcur := levelList_nonempty k hk L
    have hidx_pos : 0 < idx := lt_of_lt_of_le hcur (Nat.not_lt.mp h)
    have : idx - cur.length < idx := Nat.sub_lt hidx_pos hcur
    nthInLevels k hk (L + 1) (idx - cur.length)
termination_by idx

private lemma nthInLevels_prop (k : ℕ) (hk : 3 ≤ k) (L idx : ℕ) :
    let p := nthInLevels k hk L idx
    L ≤ p.1.length ∧ (∀ c ∈ p.1, 2 ≤ c ∧ c ≤ k) ∧ 2 ≤ p.2 ∧ p.2 ≤ k - 1 := by
  induction idx using Nat.strong_induction_on generalizing L with
  | h idx ih =>
    unfold nthInLevels
    dsimp only
    split_ifs with hlt
    · have hmem : (levelList k L)[idx] ∈ levelList k L := List.getElem_mem hlt
      simp only [levelList, List.mem_flatMap, List.mem_map] at hmem
      rcases hmem with ⟨w, hw, d, ⟨i, hi, rfl⟩, heq⟩
      rw [List.mem_range] at hi
      change (w, i + 2) = (levelList k L)[idx] at heq
      obtain ⟨hlen, hdigits⟩ := (mem_wordsOfLen k L w).mp hw
      rw [← heq]
      exact ⟨hlen.ge, hdigits, by omega, by omega⟩
    · have hlen := levelList_nonempty k hk L
      have hidx_pos : 0 < idx := lt_of_lt_of_le hlen (Nat.not_lt.mp hlt)
      have hsub : idx - (levelList k L).length < idx := Nat.sub_lt hidx_pos hlen
      have res := ih (idx - (levelList k L).length) hsub (L + 1)
      exact ⟨by omega, res.2.1, res.2.2⟩

private lemma nthInLevels_mem (k : ℕ) (hk : 3 ≤ k) (w : List ℕ) (hw : ∀ c ∈ w, 2 ≤ c ∧ c ≤ k)
    (d : ℕ) (hd1 : 2 ≤ d) (hd2 : d ≤ k - 1) :
    ∃ n : ℕ, nthInLevels k hk 0 n = (w, d) := by
  have hmem : (w, d) ∈ levelList k w.length := by
    simp only [levelList, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨w, (mem_wordsOfLen k w.length w).mpr ⟨rfl, hw⟩, d, ⟨d - 2, by omega, by omega⟩, rfl⟩
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
  have hfind : ∀ (diff L idx : ℕ) (hidx : idx < (levelList k (L + diff)).length),
      ∃ n : ℕ, nthInLevels k hk L n = (levelList k (L + diff))[idx] := by
    intro diff
    induction diff with
    | zero =>
      intro L idx hidx
      refine ⟨idx, ?_⟩
      unfold nthInLevels
      have hidx' : idx < (levelList k L).length := by simpa using hidx
      simp [hidx']
    | succ diff ih =>
      intro L idx hidx
      have hidx' : idx < (levelList k ((L + 1) + diff)).length := by
        simpa [Nat.add_assoc, Nat.add_comm 1 diff] using hidx
      obtain ⟨n', hn'⟩ := ih (L + 1) idx hidx'
      refine ⟨(levelList k L).length + n', ?_⟩
      unfold nthInLevels
      have hnot : ¬ ((levelList k L).length + n' < (levelList k L).length) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      simpa [Nat.add_assoc, Nat.add_comm 1 diff] using hn'
  obtain ⟨n, hn⟩ := hfind w.length 0 idx (by simpa using hidx_lt)
  exact ⟨n, by simpa using hn.trans (by simpa using hidx_eq)⟩

private lemma levelList_order (k : ℕ) (hk : 3 ≤ k) (L i j : ℕ) (hi : i < (levelList k L).length)
    (hj : j < (levelList k L).length) (hij : i ≤ j)
    (heq : ((levelList k L)[i]).1 = ((levelList k L)[j]).1) :
    ((levelList k L)[i]).2 ≤ ((levelList k L)[j]).2 := by
  have hnodup : (wordsOfLen k L).Nodup := by
    clear hi hj hij heq
    induction L with
    | zero => simp [wordsOfLen]
    | succ L ih =>
      simp only [wordsOfLen]
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro w _
        refine List.Nodup.map (fun d₁ d₂ h => (List.cons.inj h).1) ?_
        simp only [allDigits]
        exact List.Nodup.map (fun a b h => by omega) List.nodup_range
      · exact ih.imp (fun {w₁ w₂} hne a ha₁ ha₂ => by
          simp only [List.mem_map] at ha₁ ha₂
          rcases ha₁ with ⟨d₁, _, rfl⟩
          rcases ha₂ with ⟨d₂, _, heq'⟩
          exact hne (List.cons.inj heq').2.symm)
  let ds : List ℕ := (List.range (k - 2)).map (· + 2)
  have hds_sorted : ds.Pairwise (· < ·) := by
    dsimp [ds]
    exact List.Pairwise.map (· + 2) (fun a b hab => by omega) List.pairwise_lt_range
  let f : List ℕ → List (List ℕ × ℕ) := fun w => ds.map (fun d => (w, d))
  have hlen_f : ∀ w, (f w).length = ds.length := fun w => List.length_map _
  have hget : ∀ (idx : ℕ) (hidx : idx < (levelList k L).length),
      ∃ (q r : ℕ) (hq : q < (wordsOfLen k L).length) (hr : r < ds.length),
        idx = q * ds.length + r ∧ (levelList k L)[idx] = ((wordsOfLen k L)[q], ds[r]) := by
    intro idx hidx
    have hflat : levelList k L = (wordsOfLen k L).flatMap f := rfl
    have hlen_tot : (levelList k L).length = (wordsOfLen k L).length * ds.length := by
      rw [hflat, List.length_flatMap]; simp [hlen_f]
    have hds_pos : 0 < ds.length := by dsimp [ds]; simp; omega
    let q := idx / ds.length
    let r := idx % ds.length
    have hq : q < (wordsOfLen k L).length := by
      rw [hlen_tot, Nat.mul_comm] at hidx
      exact Nat.div_lt_of_lt_mul hidx
    have hr : r < ds.length := Nat.mod_lt idx hds_pos
    refine ⟨q, r, hq, hr, (Nat.div_add_mod idx ds.length).symm.trans (by ring), ?_⟩
    clear heq hij hi hj
    have hidx' : q * ds.length + r = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx ds.length
    have hgen : ∀ (ws : List (List ℕ)) (q r : ℕ) (hq : q < ws.length) (hr : r < ds.length),
        (ws.flatMap f)[q * ds.length + r]'(by
          rw [List.length_flatMap]
          have : ((ws.map (fun w => (f w).length)).sum) = ws.length * ds.length := by simp [hlen_f]
          rw [this]; nlinarith) = (ws[q], ds[r]) := by
      intro ws
      induction ws with
      | nil => intro q _ hq; simp at hq
      | cons w ws ih =>
        intro q r hq hr
        cases q with
        | zero =>
          simp only [List.flatMap_cons, List.getElem_cons_zero, Nat.zero_mul, Nat.zero_add]
          rw [List.getElem_append_left (by simp [f]; exact hr)]
          simp [f]
        | succ q =>
          simp only [List.flatMap_cons, List.getElem_cons_succ]
          rw [List.getElem_append_right (by simp [f]; nlinarith)]
          have hsub : (q + 1) * ds.length + r - (f w).length = q * ds.length + r := by rw [hlen_f w, Nat.add_mul, Nat.one_mul]; omega
          simp_rw [hsub]
          exact ih q r (by simpa using hq) hr
    change ((wordsOfLen k L).flatMap f)[idx] = ((wordsOfLen k L)[q], ds[r])
    simpa [← hidx'] using hgen (wordsOfLen k L) q r hq hr
  obtain ⟨qi, ri, hqi, hri, _, hgeti⟩ := hget i hi
  obtain ⟨qj, rj, hqj, hrj, _, hgetj⟩ := hget j hj
  rw [hgeti, hgetj] at heq ⊢
  dsimp at heq ⊢
  have hq_eq : qi = qj := (List.Nodup.getElem_inj_iff hnodup).mp heq
  subst hq_eq
  have hr_le : ri ≤ rj := by omega
  rcases eq_or_lt_of_le hr_le with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hds_sorted ri rj hri hrj hlt).le

private lemma nthInLevels_mono (k : ℕ) (hk : 3 ≤ k) (L i j : ℕ) (hij : i ≤ j) :
    (nthInLevels k hk L i).1.length ≤ (nthInLevels k hk L j).1.length ∧
      ((nthInLevels k hk L i).1 = (nthInLevels k hk L j).1 →
        (nthInLevels k hk L i).2 ≤ (nthInLevels k hk L j).2) := by
  induction i using Nat.strong_induction_on generalizing L j with
  | h i ih =>
    unfold nthInLevels
    dsimp only
    split_ifs with hi hj
    · have hi_mem : (levelList k L)[i] ∈ levelList k L := List.getElem_mem hi
      have hj_mem : (levelList k L)[j] ∈ levelList k L := List.getElem_mem hj
      simp only [levelList, List.mem_flatMap, List.mem_map] at hi_mem hj_mem
      rcases hi_mem with ⟨wi, hwi, di, _, heqi⟩
      rcases hj_mem with ⟨wj, hwj, dj, _, heqj⟩
      change (wi, di) = (levelList k L)[i] at heqi
      change (wj, dj) = (levelList k L)[j] at heqj
      have hli := ((mem_wordsOfLen k L wi).mp hwi).1
      have hlj := ((mem_wordsOfLen k L wj).mp hwj).1
      refine ⟨by rw [← heqi, ← heqj]; simp [hli, hlj], fun heq => ?_⟩
      exact levelList_order k hk L i j hi hj hij heq
    · have hi_mem : (levelList k L)[i] ∈ levelList k L := List.getElem_mem hi
      simp only [levelList, List.mem_flatMap, List.mem_map] at hi_mem
      rcases hi_mem with ⟨wi, hwi, di, _, heqi⟩
      change (wi, di) = (levelList k L)[i] at heqi
      have hli := ((mem_wordsOfLen k L wi).mp hwi).1
      have hj_prop := nthInLevels_prop k hk (L + 1) (j - (levelList k L).length)
      have hlen_i : ((levelList k L)[i]).1.length = L := by rw [← heqi]; exact hli
      refine ⟨by omega, fun heq => by have hlen_eq := congrArg List.length heq; omega⟩
    · exfalso; omega
    · have hlen := levelList_nonempty k hk L
      have hsub : i - (levelList k L).length < i := Nat.sub_lt (by omega) hlen
      exact ih (i - (levelList k L).length) hsub (L + 1) (j - (levelList k L).length) (Nat.sub_le_sub_right hij _)

private lemma branch_gap_disjoint (k : ℕ) (hk : 3 ≤ k) (d₁ c : ℕ)
    (hd₁ : 2 ≤ d₁ ∧ d₁ ≤ k - 1) (hc : 2 ≤ c ∧ c ≤ k) :
    Disjoint (Set.Ioo (1 / (d₁ : ℝ)) (lurothBranch' d₁ (diameter k)))
             (Set.Icc (lurothBranch' c (diameter k)) (lurothBranch' c 1)) := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdiam_pos : 0 < diameter k := by unfold diameter; exact div_pos (by linarith) (by nlinarith)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  by_cases hle : c ≤ d₁
  · have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    have hc_le : (c : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hle
    have hc1_pos : (0 : ℝ) < (c : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c : ℝ) by exact_mod_cast (by omega : 2 ≤ c)]
    have hd1_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
    have hd11_pos : (0 : ℝ) < (d₁ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (d₁ : ℝ) by exact_mod_cast (by omega : 2 ≤ d₁)]
    have hinv1 : 1 / (d₁ : ℝ) ≤ 1 / (c : ℝ) := one_div_le_one_div_of_le hc_pos hc_le
    have hinv2 : ((d₁ : ℝ) * ((d₁ : ℝ) - 1))⁻¹ ≤ ((c : ℝ) * ((c : ℝ) - 1))⁻¹ :=
      inv_anti₀ (mul_pos hc_pos hc1_pos) (mul_le_mul hc_le (by linarith) hc1_pos.le hd1_pos.le)
    have hbr_le : lurothBranch' d₁ (diameter k) ≤ lurothBranch' c (diameter k) := by
      unfold lurothBranch'
      linarith [mul_le_mul_of_nonneg_right hinv2 hdiam_pos.le]
    linarith [hx₁.2, hx₂.1]
  · have hge : d₁ + 1 ≤ c := by omega
    have hd1_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
    have hc_sub_ge : (d₁ : ℝ) ≤ (c : ℝ) - 1 := by
      have : (d₁ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hge
      linarith
    have hbr_le : lurothBranch' c 1 ≤ 1 / (d₁ : ℝ) := by
      rw [lurothBranch'_one hc.1]
      exact one_div_le_one_div_of_le hd1_pos hc_sub_ge
    linarith [hx₁.1, hx₂.2]

private lemma branch_Ioo_disjoint_of_ne (k : ℕ) (hk : 3 ≤ k) (c₁ c₂ : ℕ)
    (hc₁ : 2 ≤ c₁ ∧ c₁ ≤ k) (hc₂ : 2 ≤ c₂ ∧ c₂ ≤ k) (hne : c₁ ≠ c₂) :
    Disjoint (Set.Ioo (lurothBranch' c₁ (diameter k)) (lurothBranch' c₁ 1))
             (Set.Icc (lurothBranch' c₂ (diameter k)) (lurothBranch' c₂ 1)) := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdiam_pos : 0 < diameter k := by unfold diameter; exact div_pos (by linarith) (by nlinarith)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc2_sub : (c₁ : ℝ) ≤ (c₂ : ℝ) - 1 := by
      have : (c₁ : ℝ) + 1 ≤ (c₂ : ℝ) := by exact_mod_cast hlt
      linarith
    have hc1_pos : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast (by omega : 0 < c₁)
    have hc11_pos : (0 : ℝ) < (c₁ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c₁ : ℝ) by exact_mod_cast (by omega : 2 ≤ c₁)]
    have h1 : lurothBranch' c₂ 1 ≤ 1 / (c₁ : ℝ) := by
      rw [lurothBranch'_one hc₂.1]
      exact one_div_le_one_div_of_le hc1_pos hc2_sub
    have h2 : 1 / (c₁ : ℝ) < lurothBranch' c₁ (diameter k) := by
      unfold lurothBranch'
      linarith [mul_pos (inv_pos.mpr (mul_pos hc1_pos hc11_pos)) hdiam_pos]
    linarith [hx₁.1, hx₂.2]
  · have hc1_sub : (c₂ : ℝ) ≤ (c₁ : ℝ) - 1 := by
      have : (c₂ : ℝ) + 1 ≤ (c₁ : ℝ) := by exact_mod_cast hgt
      linarith
    have hc2_pos : (0 : ℝ) < (c₂ : ℝ) := by exact_mod_cast (by omega : 0 < c₂)
    have hc21_pos : (0 : ℝ) < (c₂ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c₂ : ℝ) by exact_mod_cast (by omega : 2 ≤ c₂)]
    have h1 : lurothBranch' c₁ 1 ≤ 1 / (c₂ : ℝ) := by
      rw [lurothBranch'_one hc₁.1]
      exact one_div_le_one_div_of_le hc2_pos hc1_sub
    have h2 : 1 / (c₂ : ℝ) < lurothBranch' c₂ (diameter k) := by
      unfold lurothBranch'
      linarith [mul_pos (inv_pos.mpr (mul_pos hc2_pos hc21_pos)) hdiam_pos]
    linarith [hx₁.2, hx₂.1]

private lemma avoid_earlier_aux (k : ℕ) (hk : 3 ≤ k) (w₁ w₂ : List ℕ)
    (hw₁ : ∀ c ∈ w₁, 2 ≤ c ∧ c ≤ k) (hw₂ : ∀ c ∈ w₂, 2 ≤ c ∧ c ≤ k)
    (d₁ d₂ : ℕ) (hd₁ : 2 ≤ d₁ ∧ d₁ ≤ k - 1) (hd₂ : 2 ≤ d₂ ∧ d₂ ≤ k - 1)
    (hlen : w₁.length ≤ w₂.length) (hord : w₁ = w₂ → d₁ ≤ d₂)
    (S : Set ℝ) (hS : S ⊆ Set.Icc (diameter k) (1 / (d₂ : ℝ)) ∨ S ⊆ Set.Icc (lurothBranch' d₂ (diameter k)) (lurothBranch' d₂ 1)) :
    Disjoint (Set.Ioo (lurothWord' w₁ (1 / (d₁ : ℝ))) (lurothWord' w₁ (lurothBranch' d₁ (diameter k))))
             (lurothWord' w₂ '' S) := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdiam_pos : 0 < diameter k := by unfold diameter; exact div_pos (by linarith) (by nlinarith)
  have hdiam_lt_one : diameter k < 1 := by
    unfold diameter; rw [div_lt_one (by nlinarith : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) - 1)]; nlinarith
  have hS_icc : S ⊆ Set.Icc (diameter k) 1 := by
    rcases hS with hS | hS
    · intro t ht
      have h := hS ht
      have hd2_ge : (2 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd₂.1
      exact ⟨h.1, le_trans h.2 (by rw [div_le_one (by linarith)]; linarith)⟩
    · intro t ht
      have h := hS ht
      have hd2_ge : (2 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd₂.1
      have hlo := (lurothBranch'_maps_Icc k hk d₂ hd₂.1 (by omega) ⟨le_rfl, hdiam_lt_one.le⟩).1
      have hhi := (lurothBranch'_maps_Icc k hk d₂ hd₂.1 (by omega) ⟨hdiam_lt_one.le, le_rfl⟩).2
      exact ⟨le_trans hlo h.1, le_trans h.2 hhi⟩
  induction w₁ generalizing w₂ with
  | nil =>
    simp only [lurothWord', List.foldr_nil]
    cases w₂ with
    | nil =>
      have hS_eq : lurothWord' [] '' S = S := by ext; simp [lurothWord']
      rw [hS_eq]
      have hd_le : d₁ ≤ d₂ := hord rfl
      rcases eq_or_lt_of_le hd_le with rfl | hlt
      · rcases hS with hS | hS
        · rw [Set.disjoint_left]; intro x hx₁ hx₂; linarith [hx₁.1, (hS hx₂).2]
        · rw [Set.disjoint_left]; intro x hx₁ hx₂; linarith [hx₁.2, (hS hx₂).1]
      · have hd1_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
        have hd1_le : (d₁ : ℝ) + 1 ≤ (d₂ : ℝ) := by exact_mod_cast hlt
        have hsub : S ⊆ Set.Iic (1 / (d₁ : ℝ)) := by
          rcases hS with hS | hS
          · intro t ht; exact le_trans (hS ht).2 (one_div_le_one_div_of_le hd1_pos (by linarith))
          · intro t ht; have := hS ht; rw [lurothBranch'_one hd₂.1] at this
            exact le_trans this.2 (one_div_le_one_div_of_le hd1_pos (by linarith))
        rw [Set.disjoint_left]; intro x hx₁ hx₂; have hle : x ≤ 1 / (d₁ : ℝ) := hsub hx₂; linarith [hx₁.1]
    | cons c w₂' =>
      have hc := hw₂ c List.mem_cons_self
      have hw₂' : ∀ x ∈ w₂', 2 ≤ x ∧ x ≤ k := fun x hx => hw₂ x (List.mem_cons_of_mem c hx)
      have himg : lurothWord' (c :: w₂') '' S ⊆ Set.Icc (lurothBranch' c (diameter k)) (lurothBranch' c 1) := by
        rintro x ⟨z, hz, rfl⟩
        have hz' := lurothWord'_maps_Icc k hk w₂' hw₂' (hS_icc hz)
        change lurothBranch' c (lurothWord' w₂' z) ∈ _
        have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
        have hc1_pos : (0 : ℝ) < (c : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c : ℝ) by exact_mod_cast (by omega : 2 ≤ c)]
        have hsc_pos : (0 : ℝ) ≤ ((c : ℝ) * ((c : ℝ) - 1))⁻¹ := inv_nonneg.mpr (mul_pos hc_pos hc1_pos).le
        unfold lurothBranch'
        exact ⟨by linarith [mul_le_mul_of_nonneg_left hz'.1 hsc_pos],
               by linarith [mul_le_mul_of_nonneg_left hz'.2 hsc_pos]⟩
      exact (branch_gap_disjoint k hk d₁ c hd₁ hc).mono_right himg
  | cons c₁ w₁' ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons c₂ w₂' =>
      have hc₁ := hw₁ c₁ List.mem_cons_self
      have hc₂ := hw₂ c₂ List.mem_cons_self
      have hw₁' : ∀ x ∈ w₁', 2 ≤ x ∧ x ≤ k := fun x hx => hw₁ x (List.mem_cons_of_mem c₁ hx)
      have hw₂' : ∀ x ∈ w₂', 2 ≤ x ∧ x ≤ k := fun x hx => hw₂ x (List.mem_cons_of_mem c₂ hx)
      by_cases heq : c₁ = c₂
      · subst heq
        have hih := ih w₂' hw₁' hw₂' (by simpa using hlen) (fun h => hord (by rw [h]))
        have hc1_pos : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast (by omega : 0 < c₁)
        have hc11_pos : (0 : ℝ) < (c₁ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c₁ : ℝ) by exact_mod_cast (by omega : 2 ≤ c₁)]
        have hbr_strict : StrictMono (lurothBranch' c₁) := by
          intro a b hab
          unfold lurothBranch'
          have : 0 < ((c₁ : ℝ) * ((c₁ : ℝ) - 1))⁻¹ := inv_pos.mpr (mul_pos hc1_pos hc11_pos)
          nlinarith
        rw [Set.disjoint_left]
        rintro x hx ⟨z, hz, hzx⟩
        change lurothBranch' c₁ (lurothWord' w₂' z) = x at hzx
        rw [← hzx] at hx
        change lurothBranch' c₁ (lurothWord' w₁' (1 / (d₁ : ℝ))) < lurothBranch' c₁ (lurothWord' w₂' z) ∧
          lurothBranch' c₁ (lurothWord' w₂' z) < lurothBranch' c₁ (lurothWord' w₁' (lurothBranch' d₁ (diameter k))) at hx
        exact Set.disjoint_left.mp hih ⟨hbr_strict.lt_iff_lt.mp hx.1, hbr_strict.lt_iff_lt.mp hx.2⟩ ⟨z, hz, rfl⟩
      · have hdisj := branch_Ioo_disjoint_of_ne k hk c₁ c₂ hc₁ hc₂ heq
        have hleft : Set.Ioo (lurothWord' (c₁ :: w₁') (1 / (d₁ : ℝ))) (lurothWord' (c₁ :: w₁') (lurothBranch' d₁ (diameter k))) ⊆
            Set.Ioo (lurothBranch' c₁ (diameter k)) (lurothBranch' c₁ 1) := by
          intro x hx
          have hd1_ge : (2 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁.1
          have h1d : 1 / (d₁ : ℝ) ∈ Set.Icc (diameter k) 1 := by
            have hle : diameter k ≤ 1 / (d₁ : ℝ) := by
              have h1 : (1 / (d₁ : ℝ)) = lurothBranch' (d₁ + 1) 1 := by
                rw [lurothBranch'_one (by omega : 2 ≤ d₁ + 1)]; push_cast; ring
              rw [h1]
              exact (lurothBranch'_maps_Icc k hk (d₁ + 1) (by omega) (by omega) ⟨hdiam_lt_one.le, le_rfl⟩).1
            exact ⟨hle, by rw [div_le_one (by linarith)]; linarith⟩
          have h2d : lurothBranch' d₁ (diameter k) ∈ Set.Icc (diameter k) 1 :=
            lurothBranch'_maps_Icc k hk d₁ hd₁.1 (by omega) ⟨le_rfl, hdiam_lt_one.le⟩
          have hw1a := lurothWord'_maps_Icc k hk w₁' hw₁' h1d
          have hw1b := lurothWord'_maps_Icc k hk w₁' hw₁' h2d
          have hc1_pos : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast (by omega : 0 < c₁)
          have hc11_pos : (0 : ℝ) < (c₁ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c₁ : ℝ) by exact_mod_cast (by omega : 2 ≤ c₁)]
          have hsc_pos : (0 : ℝ) ≤ ((c₁ : ℝ) * ((c₁ : ℝ) - 1))⁻¹ := inv_nonneg.mpr (mul_pos hc1_pos hc11_pos).le
          change lurothBranch' c₁ (lurothWord' w₁' (1 / (d₁ : ℝ))) < x ∧
            x < lurothBranch' c₁ (lurothWord' w₁' (lurothBranch' d₁ (diameter k))) at hx
          have hl : lurothBranch' c₁ (diameter k) ≤ lurothBranch' c₁ (lurothWord' w₁' (1 / (d₁ : ℝ))) := by
            have hmul := mul_le_mul_of_nonneg_left hw1a.1 hsc_pos
            unfold lurothBranch'; linarith
          have hr : lurothBranch' c₁ (lurothWord' w₁' (lurothBranch' d₁ (diameter k))) ≤ lurothBranch' c₁ 1 := by
            set b := lurothWord' w₁' (lurothBranch' d₁ (diameter k))
            have hmul : ((c₁ : ℝ) * ((c₁ : ℝ) - 1))⁻¹ * b ≤ ((c₁ : ℝ) * ((c₁ : ℝ) - 1))⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hw1b.2 hsc_pos
            unfold lurothBranch'; linarith
          exact ⟨lt_of_le_of_lt hl hx.1, lt_of_lt_of_le hx.2 hr⟩
        have hright : lurothWord' (c₂ :: w₂') '' S ⊆
            Set.Icc (lurothBranch' c₂ (diameter k)) (lurothBranch' c₂ 1) := by
          rintro x ⟨z, hz, rfl⟩
          have hz' := lurothWord'_maps_Icc k hk w₂' hw₂' (hS_icc hz)
          change lurothBranch' c₂ (lurothWord' w₂' z) ∈ _
          have hc2_pos : (0 : ℝ) < (c₂ : ℝ) := by exact_mod_cast (by omega : 0 < c₂)
          have hc21_pos : (0 : ℝ) < (c₂ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c₂ : ℝ) by exact_mod_cast (by omega : 2 ≤ c₂)]
          have hsc_pos : (0 : ℝ) ≤ ((c₂ : ℝ) * ((c₂ : ℝ) - 1))⁻¹ := inv_nonneg.mpr (mul_pos hc2_pos hc21_pos).le
          unfold lurothBranch'
          exact ⟨by linarith [mul_le_mul_of_nonneg_left hz'.1 hsc_pos],
                 by linarith [mul_le_mul_of_nonneg_left hz'.2 hsc_pos]⟩
        exact (hdisj.mono_left hleft).mono_right hright

private lemma gap_disjoint_upper (k : ℕ) (hk : 3 ≤ k) (w : List ℕ) (hw : ∀ c ∈ w, 2 ≤ c ∧ c ≤ k)
    (d : ℕ) (hd : 2 ≤ d ∧ d ≤ k - 1) :
    Disjoint (Set.Ioo (lurothWord' w (1 / (d : ℝ))) (lurothWord' w (lurothBranch' d (diameter k))))
             (upperDigitSet k) := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdiam_pos : 0 < diameter k := by unfold diameter; exact div_pos (by linarith) (by nlinarith)
  have hdiam_lt_one : diameter k < 1 := by
    unfold diameter; rw [div_lt_one (by nlinarith : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) - 1)]; nlinarith
  induction w with
  | nil =>
    simp only [lurothWord', List.foldr_nil]
    rw [Set.disjoint_left]
    rintro x hx ⟨seq, hseq, rfl⟩
    have hsucc := lurothValue_succ seq (fun i => (hseq i).1)
    have htail_mem : lurothValue (fun i => seq (i + 1)) ∈ upperDigitSet k :=
      ⟨fun i => seq (i + 1), fun i => hseq (i + 1), rfl⟩
    have htail_icc := upperDigitSet_subset_Icc k (by omega) htail_mem
    rw [hsucc] at hx
    by_cases hle : seq 0 ≤ d
    · have hs0_ge2 : 2 ≤ seq 0 := (hseq 0).1
      have hs0_ge2 : 2 ≤ seq 0 := (hseq 0).1
      have hs0_pos : (0 : ℝ) < (seq 0 : ℝ) := by exact_mod_cast (by omega : 0 < seq 0)
      have hs01_pos : (0 : ℝ) < (seq 0 : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (seq 0 : ℝ) by exact_mod_cast (by omega : 2 ≤ seq 0)]
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hs0_le : (seq 0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hle
      have h1 : 1 / (d : ℝ) ≤ 1 / (seq 0 : ℝ) := one_div_le_one_div_of_le hs0_pos hs0_le
      have h2 : ((d : ℝ) * ((d : ℝ) - 1))⁻¹ ≤ ((seq 0 : ℝ) * ((seq 0 : ℝ) - 1))⁻¹ :=
        inv_anti₀ (mul_pos hs0_pos hs01_pos) (mul_le_mul hs0_le (by linarith) hs01_pos.le hd_pos.le)
      have h3 : lurothBranch' d (diameter k) ≤ lurothBranch' (seq 0) (lurothValue (fun i => seq (i + 1))) := by
        unfold lurothBranch'
        have hmul1 : ((d : ℝ) * ((d : ℝ) - 1))⁻¹ * diameter k ≤ ((seq 0 : ℝ) * ((seq 0 : ℝ) - 1))⁻¹ * diameter k :=
          mul_le_mul_of_nonneg_right h2 hdiam_pos.le
        have hmul2 : ((seq 0 : ℝ) * ((seq 0 : ℝ) - 1))⁻¹ * diameter k ≤
            ((seq 0 : ℝ) * ((seq 0 : ℝ) - 1))⁻¹ * lurothValue (fun i => seq (i + 1)) :=
          mul_le_mul_of_nonneg_left htail_icc.1 (inv_nonneg.mpr (mul_pos hs0_pos hs01_pos).le)
        linarith
      linarith [hx.2]
    · have hge : d + 1 ≤ seq 0 := by omega
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hs0_ge2 : 2 ≤ seq 0 := (hseq 0).1
      have hs0_pos : (0 : ℝ) < (seq 0 : ℝ) := by exact_mod_cast (by omega : 0 < seq 0)
      have hs01_pos : (0 : ℝ) < (seq 0 : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (seq 0 : ℝ) by exact_mod_cast (by omega : 2 ≤ seq 0)]
      have hs0_sub : (d : ℝ) ≤ (seq 0 : ℝ) - 1 := by
        have : (d : ℝ) + 1 ≤ (seq 0 : ℝ) := by exact_mod_cast hge
        linarith
      have h1 : lurothBranch' (seq 0) (lurothValue (fun i => seq (i + 1))) ≤ lurothBranch' (seq 0) 1 := by
        unfold lurothBranch'
        linarith [mul_le_mul_of_nonneg_left htail_icc.2 (inv_nonneg.mpr (mul_pos hs0_pos hs01_pos).le)]
      have h2 : lurothBranch' (seq 0) 1 ≤ 1 / (d : ℝ) := by
        rw [lurothBranch'_one (hseq 0).1]
        exact one_div_le_one_div_of_le hd_pos hs0_sub
      linarith [hx.1]
  | cons c w' ih =>
    have hc := hw c List.mem_cons_self
    have hw' : ∀ x ∈ w', 2 ≤ x ∧ x ≤ k := fun x hx => hw x (List.mem_cons_of_mem c hx)
    rw [Set.disjoint_left]
    rintro x hx ⟨seq, hseq, rfl⟩
    have hsucc := lurothValue_succ seq (fun i => (hseq i).1)
    have htail_mem : lurothValue (fun i => seq (i + 1)) ∈ upperDigitSet k :=
      ⟨fun i => seq (i + 1), fun i => hseq (i + 1), rfl⟩
    have htail_icc := upperDigitSet_subset_Icc k (by omega) htail_mem
    by_cases heq : seq 0 = c
    · have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
      have hc1_pos : (0 : ℝ) < (c : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c : ℝ) by exact_mod_cast (by omega : 2 ≤ c)]
      have hbr_strict : StrictMono (lurothBranch' c) := by
        intro a b hab
        unfold lurothBranch'
        have : 0 < ((c : ℝ) * ((c : ℝ) - 1))⁻¹ := inv_pos.mpr (mul_pos hc_pos hc1_pos)
        nlinarith
      rw [hsucc, heq] at hx
      change lurothBranch' c (lurothWord' w' (1 / (d : ℝ))) < lurothBranch' c (lurothValue (fun i => seq (i + 1))) ∧
        lurothBranch' c (lurothValue (fun i => seq (i + 1))) < lurothBranch' c (lurothWord' w' (lurothBranch' d (diameter k))) at hx
      exact Set.disjoint_left.mp (ih hw') ⟨hbr_strict.lt_iff_lt.mp hx.1, hbr_strict.lt_iff_lt.mp hx.2⟩ htail_mem
    · have hdisj := branch_Ioo_disjoint_of_ne k hk c (seq 0) hc (hseq 0) (Ne.symm heq)
      have hleft : lurothValue seq ∈ Set.Ioo (lurothBranch' c (diameter k)) (lurothBranch' c 1) := by
        have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.1
        have h1d : 1 / (d : ℝ) ∈ Set.Icc (diameter k) 1 := by
          have hd1_le : d + 1 ≤ k := by have := hd.2; omega
          have h1 : (1 / (d : ℝ)) = lurothBranch' (d + 1) 1 := by
            rw [lurothBranch'_one (by omega : 2 ≤ d + 1)]; push_cast; ring
          rw [h1]
          exact ⟨(lurothBranch'_maps_Icc k hk (d + 1) (by omega) (by omega) ⟨hdiam_lt_one.le, le_rfl⟩).1,
                 by rw [← h1, div_le_one (by linarith)]; linarith⟩
        have h2d : lurothBranch' d (diameter k) ∈ Set.Icc (diameter k) 1 :=
          lurothBranch'_maps_Icc k hk d hd.1 (by omega) ⟨le_rfl, hdiam_lt_one.le⟩
        have hw1a := lurothWord'_maps_Icc k hk w' hw' h1d
        have hw1b := lurothWord'_maps_Icc k hk w' hw' h2d
        have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
        have hc1_pos : (0 : ℝ) < (c : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c : ℝ) by exact_mod_cast (by omega : 2 ≤ c)]
        have hsc_pos : (0 : ℝ) ≤ ((c : ℝ) * ((c : ℝ) - 1))⁻¹ := inv_nonneg.mpr (mul_pos hc_pos hc1_pos).le
        change lurothBranch' c (lurothWord' w' (1 / (d : ℝ))) < lurothValue seq ∧
          lurothValue seq < lurothBranch' c (lurothWord' w' (lurothBranch' d (diameter k))) at hx
        have hl : lurothBranch' c (diameter k) ≤ lurothBranch' c (lurothWord' w' (1 / (d : ℝ))) := by
          have hmul := mul_le_mul_of_nonneg_left hw1a.1 hsc_pos
          unfold lurothBranch'; linarith
        have hr : lurothBranch' c (lurothWord' w' (lurothBranch' d (diameter k))) ≤ lurothBranch' c 1 := by
          set b := lurothWord' w' (lurothBranch' d (diameter k))
          have hmul : ((c : ℝ) * ((c : ℝ) - 1))⁻¹ * b ≤ ((c : ℝ) * ((c : ℝ) - 1))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hw1b.2 hsc_pos
          unfold lurothBranch'; linarith
        exact ⟨lt_of_le_of_lt hl hx.1, lt_of_lt_of_le hx.2 hr⟩
      have hright : lurothValue seq ∈ Set.Icc (lurothBranch' (seq 0) (diameter k)) (lurothBranch' (seq 0) 1) := by
        rw [hsucc]
        have hs0_ge2 : 2 ≤ seq 0 := (hseq 0).1
        have hs0_pos : (0 : ℝ) < (seq 0 : ℝ) := by exact_mod_cast (by omega : 0 < seq 0)
        have hs01_pos : (0 : ℝ) < (seq 0 : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (seq 0 : ℝ) by exact_mod_cast (by omega : 2 ≤ seq 0)]
        have hsc_pos : (0 : ℝ) ≤ ((seq 0 : ℝ) * ((seq 0 : ℝ) - 1))⁻¹ := inv_nonneg.mpr (mul_pos hs0_pos hs01_pos).le
        unfold lurothBranch'
        exact ⟨by linarith [mul_le_mul_of_nonneg_left htail_icc.1 hsc_pos],
               by linarith [mul_le_mul_of_nonneg_left htail_icc.2 hsc_pos]⟩
      exact Set.disjoint_left.mp hdisj hleft hright

private lemma lurothWord'_image_Icc (w : List ℕ) (hw : ∀ c ∈ w, 2 ≤ c) (a b : ℝ) :
    Set.Icc (lurothWord' w a) (lurothWord' w b) = lurothWord' w '' Set.Icc a b := by
  have hsc := (wordScale_pos_and_le w hw).1
  ext y
  simp only [Set.mem_Icc, Set.mem_image]
  constructor
  · rintro ⟨hy1, hy2⟩
    refine ⟨(y - lurothWord' w 0) / wordScale w, ⟨?_, ?_⟩, ?_⟩
    · rw [lurothWord'_affine w a] at hy1
      rw [le_div_iff₀ hsc]
      linarith
    · rw [lurothWord'_affine w b] at hy2
      rw [div_le_iff₀ hsc]
      linarith
    · rw [lurothWord'_affine w _]
      have hne : wordScale w ≠ 0 := hsc.ne'
      field_simp
      ring
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    rw [lurothWord'_affine w a, lurothWord'_affine w t, lurothWord'_affine w b]
    exact ⟨by nlinarith, by nlinarith⟩

private lemma Icc_partition_upper' (k : ℕ) (hk : 3 ≤ k) {z : ℝ} (hz : z ∈ Set.Icc (diameter k) 1) :
    (∃ d, 2 ≤ d ∧ d ≤ k ∧ z ∈ Set.Icc (lurothBranch' d (diameter k)) (lurothBranch' d 1)) ∨
    (∃ d, 2 ≤ d ∧ d ≤ k - 1 ∧ z ∈ Set.Ioo (1 / (d : ℝ)) (lurothBranch' d (diameter k))) := by
  by_contra hnot
  push_neg at hnot
  have hle : ∀ m : ℕ, m ≤ k - 2 → z ≤ lurothBranch' (m + 2) 1 := by
    intro m hm
    induction m with
    | zero =>
      rw [zero_add, lurothBranch'_one (le_refl 2)]
      norm_num
      exact hz.2
    | succ m ih =>
      have hm_le : m ≤ k - 2 := by omega
      have hprev := ih hm_le
      have hd_mem := hnot.1 (m + 2) (by omega) (by omega)
      rw [Set.mem_Icc, not_and] at hd_mem
      have hlt : z < lurothBranch' (m + 2) (diameter k) := by
        by_contra hge
        push_neg at hge
        exact hd_mem hge hprev
      have hgap := hnot.2 (m + 2) (by omega) (by omega)
      rw [Set.mem_Ioo, not_and] at hgap
      have hle_inv : z ≤ 1 / ((m + 2 : ℕ) : ℝ) := by
        by_contra hgt
        push_neg at hgt
        exact hgap hgt hlt
      rw [lurothBranch'_one (by omega : 2 ≤ m + 1 + 2)]
      push_cast
      rw [show (m : ℝ) + 1 + 2 - 1 = (m : ℝ) + 2 by ring]
      simpa [Nat.cast_add] using hle_inv
  have hlast := hle (k - 2) le_rfl
  have hk_eq : k - 2 + 2 = k := by omega
  rw [hk_eq] at hlast
  have hlast_mem := hnot.1 k (by omega) le_rfl
  rw [Set.mem_Icc, not_and] at hlast_mem
  have hlt : z < lurothBranch' k (diameter k) := by
    by_contra hge
    push_neg at hge
    exact hlast_mem hge hlast
  rw [lurothBranch'_k_diam k (by omega)] at hlt
  linarith [hz.1]

theorem solution (k : ℕ) (hk : 3 ≤ k) :
    ∃ g : GapPresentation (upperDigitSet k)
      (((1 - diameter k) / diameter k) * (((k : ℝ) - 2) / (k : ℝ)))
      ((1 - diameter k) / diameter k),
      g.lo = diameter k ∧ g.hi = 1 ∧ ∀ n, (g.gaps n).2 - (g.gaps n).1 ≤ diameter k / 2 := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdenom_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) - 1 := by nlinarith
  have hdiam_pos : 0 < diameter k := by unfold diameter; exact div_pos (by linarith) hdenom_pos
  have hdiam_lt_one : diameter k < 1 := by
    unfold diameter; rw [div_lt_one hdenom_pos]; nlinarith
  let gapPair : ℕ → List ℕ × ℕ := fun n => nthInLevels k hk 0 n
  let gfn : ℕ → ℝ × ℝ := fun n =>
    let p := gapPair n
    (lurothWord' p.1 (1 / (p.2 : ℝ)), lurothWord' p.1 (lurothBranch' p.2 (diameter k)))
  let lB : ℕ → ℝ := fun n =>
    let p := gapPair n
    wordScale p.1 * (1 / (p.2 : ℝ) - diameter k)
  let rB : ℕ → ℝ := fun n =>
    let p := gapPair n
    wordScale p.1 * (lurothBranch' p.2 1 - lurothBranch' p.2 (diameter k))
  refine ⟨{
    lo := diameter k
    hi := 1
    hull_le := hdiam_lt_one.le
    subset_hull := upperDigitSet_subset_Icc k (by omega)
    lo_mem := ⟨fun _ => k, fun _ => ⟨by dsimp; omega, le_rfl⟩, (const_k_lurothValue k (by omega)).symm⟩
    hi_mem := ⟨fun _ => 2, fun _ => ⟨le_rfl, by dsimp; omega⟩, const_two_lurothValue.symm⟩
    gaps := gfn
    gap_lt := fun n => by
      have hp := nthInLevels_prop k hk 0 n
      have hd_ge2 : 2 ≤ (gapPair n).2 := hp.2.2.1
      have hsc := wordScale_pos_and_le (gapPair n).1 (fun c hc => (hp.2.1 c hc).1)
      have hd_pos : (0 : ℝ) < ((gapPair n).2 : ℝ) := by exact_mod_cast (by omega : 0 < (gapPair n).2)
      have hd1_pos : (0 : ℝ) < ((gapPair n).2 : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ ((gapPair n).2 : ℝ) by exact_mod_cast hd_ge2]
      dsimp [gfn]
      rw [lurothWord'_affine _ (1 / ((gapPair n).2 : ℝ)), lurothWord'_affine _ (lurothBranch' (gapPair n).2 (diameter k))]
      have hlt : 1 / ((gapPair n).2 : ℝ) < lurothBranch' (gapPair n).2 (diameter k) := by
        unfold lurothBranch'
        linarith [mul_pos (inv_pos.mpr (mul_pos hd_pos hd1_pos)) hdiam_pos]
      linarith [mul_lt_mul_of_pos_left hlt hsc.1]
    gap_disjoint := fun n => by
      have hp := nthInLevels_prop k hk 0 n
      exact gap_disjoint_upper k hk (gapPair n).1 hp.2.1 (gapPair n).2 hp.2.2
    gap_endpoints := fun n => by
      have hp := nthInLevels_prop k hk 0 n
      have hd_ge2 : 2 ≤ (gapPair n).2 := hp.2.2.1
      have hd_le_k1 : (gapPair n).2 ≤ k - 1 := hp.2.2.2
      dsimp [gfn]
      constructor
      · have h1 : (1 / ((gapPair n).2 : ℝ)) = lurothBranch' ((gapPair n).2 + 1) 1 := by
          rw [lurothBranch'_one (by omega : 2 ≤ (gapPair n).2 + 1)]; push_cast; ring
        rw [h1, ← lurothWord'_append_singleton]
        apply lurothWord'_mem_upper k _ (fun c hc => ?_) ⟨fun _ => 2, fun _ => ⟨le_rfl, by dsimp; omega⟩, const_two_lurothValue.symm⟩
        rcases List.mem_append.mp hc with hc | hc
        · exact hp.2.1 c hc
        · simp at hc; subst hc; exact ⟨by omega, by omega⟩
      · rw [← lurothWord'_append_singleton]
        apply lurothWord'_mem_upper k _ (fun c hc => ?_) ⟨fun _ => k, fun _ => ⟨by dsimp; omega, le_rfl⟩, (const_k_lurothValue k (by omega)).symm⟩
        rcases List.mem_append.mp hc with hc | hc
        · exact hp.2.1 c hc
        · simp at hc; subst hc; exact ⟨by omega, by omega⟩
    cover_compl := fun x hx hnot_mem => by
      by_contra hnot_gap
      push_neg at hnot_gap
      have hnogap : ∀ w : List ℕ, (∀ c ∈ w, 2 ≤ c ∧ c ≤ k) →
          ∀ d : ℕ, 2 ≤ d → d ≤ k - 1 →
          x ∉ Set.Ioo (lurothWord' w (1 / (d : ℝ))) (lurothWord' w (lurothBranch' d (diameter k))) := by
        intro w hw d hd1 hd2
        obtain ⟨n, hn⟩ := nthInLevels_mem k hk w hw d hd1 hd2
        have h := hnot_gap n
        dsimp [gfn, gapPair] at h
        rw [hn] at h
        exact h
      let P : List ℕ → Prop := fun w =>
        (∀ c ∈ w, 2 ≤ c ∧ c ≤ k) ∧ x ∈ lurothWord' w '' Set.Icc (diameter k) 1
      have hP0 : P [] := ⟨by simp, ⟨x, hx, by simp [lurothWord']⟩⟩
      have hstep : ∀ w, P w → ∃ c : ℕ, P (w ++ [c]) := by
        intro w ⟨hw, z, hz, hzx⟩
        have hpart := Icc_partition_upper' k hk hz
        rcases hpart with ⟨c, hc1, hc2, hzc⟩ | ⟨d, hd1, hd2, hzd⟩
        · refine ⟨c, fun u hu => ?_, ?_⟩
          · rcases List.mem_append.mp hu with hu | hu
            · exact hw u hu
            · simp at hu; subst hu; exact ⟨hc1, hc2⟩
          · have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
            have hc1_pos : (0 : ℝ) < (c : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (c : ℝ) by exact_mod_cast (by omega : 2 ≤ c)]
            have hc_ne : (c : ℝ) ≠ 0 := hc_pos.ne'
            have hc1_ne : (c : ℝ) - 1 ≠ 0 := hc1_pos.ne'
            let u : ℝ := (z - 1 / (c : ℝ)) * ((c : ℝ) * ((c : ℝ) - 1))
            have hbu : lurothBranch' c u = z := by
              unfold lurothBranch'; dsimp [u]; field_simp; ring
            have hu_icc : u ∈ Set.Icc (diameter k) 1 := by
              have h1 := hzc.1; have h2 := hzc.2
              unfold lurothBranch' at h1 h2
              have hmul_pos : 0 < (c : ℝ) * ((c : ℝ) - 1) := mul_pos hc_pos hc1_pos
              have ha : diameter k ≤ u := by
                have hsub : ((c : ℝ) * ((c : ℝ) - 1))⁻¹ * diameter k ≤ z - 1 / (c : ℝ) := by linarith
                calc diameter k = ((c : ℝ) * ((c : ℝ) - 1))⁻¹ * diameter k * ((c : ℝ) * ((c : ℝ) - 1)) := by
                      field_simp
                  _ ≤ (z - 1 / (c : ℝ)) * ((c : ℝ) * ((c : ℝ) - 1)) :=
                      mul_le_mul_of_nonneg_right hsub hmul_pos.le
              have hb : u ≤ 1 := by
                have hsub : z - 1 / (c : ℝ) ≤ ((c : ℝ) * ((c : ℝ) - 1))⁻¹ * 1 := by linarith
                calc (z - 1 / (c : ℝ)) * ((c : ℝ) * ((c : ℝ) - 1))
                    ≤ ((c : ℝ) * ((c : ℝ) - 1))⁻¹ * 1 * ((c : ℝ) * ((c : ℝ) - 1)) :=
                      mul_le_mul_of_nonneg_right hsub hmul_pos.le
                  _ = 1 := by field_simp
              exact ⟨ha, hb⟩
            exact ⟨u, hu_icc, by rw [lurothWord'_append_singleton, hbu, hzx]⟩
        · exfalso
          have hsc := wordScale_pos_and_le w (fun c hc => (hw c hc).1)
          apply hnogap w hw d hd1 hd2
          rw [← hzx, lurothWord'_affine w (1 / (d : ℝ)), lurothWord'_affine w z,
              lurothWord'_affine w (lurothBranch' d (diameter k))]
          exact ⟨by linarith [mul_lt_mul_of_pos_left hzd.1 hsc.1],
                 by linarith [mul_lt_mul_of_pos_left hzd.2 hsc.1]⟩
      let pref : ∀ n : ℕ, { w : List ℕ // w.length = n ∧ P w } :=
        Nat.rec ⟨[], rfl, hP0⟩ (fun n prev =>
          let c := Classical.choose (hstep prev.val prev.2.2)
          let hc := Classical.choose_spec (hstep prev.val prev.2.2)
          ⟨prev.val ++ [c], by simp [prev.2.1], hc⟩)
      let seq : ℕ → ℕ := fun n => Classical.choose (hstep (pref n).val (pref n).2.2)
      have hpref_succ : ∀ n, (pref (n + 1)).val = (pref n).val ++ [seq n] := fun _ => rfl
      have hseq_prop : ∀ n, 2 ≤ seq n ∧ seq n ≤ k := by
        intro n
        have hmem : seq n ∈ (pref (n + 1)).val := by
          rw [hpref_succ]; exact List.mem_append_right _ List.mem_cons_self
        exact (pref (n + 1)).2.2.1 (seq n) hmem
      have hscale_eq : ∀ n, wordScale (pref n).val =
          (∏ j ∈ Finset.range n, (seq j : ℝ) * ((seq j : ℝ) - 1))⁻¹ := by
        intro n
        induction n with
        | zero => simp [pref, wordScale_nil]
        | succ n ih => rw [hpref_succ, wordScale_append_singleton, ih, Finset.prod_range_succ, ← mul_inv]
      let term : ℕ → ℝ := fun i =>
        ((seq i : ℝ) * ∏ j ∈ Finset.range i, (seq j : ℝ) * ((seq j : ℝ) - 1))⁻¹
      have hword_eq : ∀ n, lurothWord' (pref n).val 0 = ∑ i ∈ Finset.range n, term i := by
        intro n
        induction n with
        | zero => simp [pref, lurothWord']
        | succ n ih =>
          rw [hpref_succ, lurothWord'_append_singleton, lurothWord'_affine, ih, Finset.sum_range_succ]
          unfold lurothBranch'
          rw [hscale_eq n]
          simp [term]
      have h2_le : ∀ i, (2 : ℝ) ≤ (seq i : ℝ) := fun i => by exact_mod_cast (hseq_prop i).1
      have hprod_ge : ∀ i, (2 : ℝ) ^ i ≤ ∏ j ∈ Finset.range i, (seq j : ℝ) * ((seq j : ℝ) - 1) := by
        intro i
        induction i with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, Finset.prod_range_succ]
          have hn : (2 : ℝ) ≤ (seq n : ℝ) * ((seq n : ℝ) - 1) := by nlinarith [h2_le n]
          exact mul_le_mul ih hn (by norm_num) (le_trans (by positivity) ih)
      have hsum : Summable term := by
        have hg : Summable (fun i : ℕ => (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ i) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 : ℝ)⁻¹
        refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hg
        · have hp := lt_of_lt_of_le (by positivity) (hprod_ge i)
          exact inv_nonneg.mpr (mul_pos (by linarith [h2_le i]) hp).le
        · have hpow_eq : (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ i = ((2 : ℝ) * (2 : ℝ) ^ i)⁻¹ := by rw [mul_inv, inv_pow]
          rw [hpow_eq]
          exact inv_anti₀ (by positivity) (mul_le_mul (h2_le i) (hprod_ge i) (by positivity) (by linarith [h2_le i]))
      have htend_val : Filter.Tendsto (fun n => lurothWord' (pref n).val 0) Filter.atTop (nhds (lurothValue seq)) := by
        change Filter.Tendsto (fun n => lurothWord' (pref n).val 0) Filter.atTop (nhds (∑' i, term i))
        simpa [hword_eq] using hsum.hasSum.tendsto_sum_nat
      have htend_x : Filter.Tendsto (fun n => lurothWord' (pref n).val 0) Filter.atTop (nhds x) := by
        have hdist_le : ∀ n, dist (lurothWord' (pref n).val 0) x ≤ ((2 : ℝ)⁻¹) ^ n := by
          intro n
          have hP := (pref n).2.2
          have hsc := wordScale_pos_and_le (pref n).val (fun c hc => (hP.1 c hc).1)
          obtain ⟨z, hz, hzx⟩ := hP.2
          rw [← hzx, lurothWord'_affine _ z, Real.dist_eq, abs_of_nonpos (by nlinarith [hz.1, hsc.1])]
          calc -(lurothWord' (pref n).val 0 - (lurothWord' (pref n).val 0 + wordScale (pref n).val * z))
              = wordScale (pref n).val * z := by ring
            _ ≤ wordScale (pref n).val * 1 := mul_le_mul_of_nonneg_left hz.2 hsc.1.le
            _ = wordScale (pref n).val := mul_one _
            _ ≤ ((2 : ℝ)⁻¹) ^ (pref n).val.length := hsc.2
            _ = ((2 : ℝ)⁻¹) ^ n := by rw [(pref n).2.1]
        have hzero : Filter.Tendsto (fun n => ((2 : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hzero (Iio_mem_nhds hε))
        exact ⟨N, fun n hn => lt_of_le_of_lt (hdist_le n) (hN n hn)⟩
      have hx_eq : x = lurothValue seq := tendsto_nhds_unique htend_x htend_val
      exact hnot_mem ⟨seq, hseq_prop, hx_eq⟩
    lBridge := lB
    rBridge := rB
    lBridge_ge := fun n => by
      have hp := nthInLevels_prop k hk 0 n
      have hsc := wordScale_pos_and_le (gapPair n).1 (fun c hc => (hp.2.1 c hc).1)
      dsimp [gfn, lB]
      rw [lurothWord'_affine _ (lurothBranch' (gapPair n).2 (diameter k)), lurothWord'_affine _ (1 / ((gapPair n).2 : ℝ))]
      have hdiff : lurothWord' (gapPair n).1 0 + wordScale (gapPair n).1 * lurothBranch' (gapPair n).2 (diameter k) -
          (lurothWord' (gapPair n).1 0 + wordScale (gapPair n).1 * (1 / ((gapPair n).2 : ℝ))) =
          wordScale (gapPair n).1 * (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) - 1))⁻¹ * diameter k := by
        unfold lurothBranch'; ring
      rw [hdiff]
      have hd_ge : (2 : ℝ) ≤ ((gapPair n).2 : ℝ) := by exact_mod_cast hp.2.2.1
      have hd_le : ((gapPair n).2 : ℝ) ≤ (k : ℝ) - 1 := by
        have h2 : (gapPair n).2 ≤ k - 1 := hp.2.2.2
        have : (gapPair n).2 + 1 ≤ k := by omega
        have : ((gapPair n).2 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      have hd_pos : (0 : ℝ) < ((gapPair n).2 : ℝ) := by linarith
      have hd1_pos : (0 : ℝ) < ((gapPair n).2 : ℝ) - 1 := by linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      have hdiam_eq : diameter k * ((k : ℝ) * ((k : ℝ) - 1) - 1) = (k : ℝ) - 1 := by
        unfold diameter
        have hne : (k : ℝ) * ((k : ℝ) - 1) - 1 ≠ 0 := hdenom_pos.ne'
        field_simp
      have hmain : (1 - diameter k) * ((k : ℝ) - 2) ≤
          (k : ℝ) * ((((gapPair n).2 : ℝ) - 1) * (1 - ((gapPair n).2 : ℝ) * diameter k)) := by
        let d : ℝ := ((gapPair n).2 : ℝ)
        let a : ℝ := diameter k
        have hk3_or : k = 3 ∨ 4 ≤ k := by omega
        rcases hk3_or with rfl | hk4
        · have h1 : 2 ≤ (gapPair n).2 := hp.2.2.1
          have h2 : (gapPair n).2 ≤ 3 - 1 := hp.2.2.2
          have hd2_nat : (gapPair n).2 = 2 := by omega
          have hd2_real : ((gapPair n).2 : ℝ) = 2 := by exact_mod_cast hd2_nat
          rw [hd2_real]; unfold diameter; norm_num
        · have hk4_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
          have hf_right : (k : ℝ) * (((k : ℝ) - 2) * (1 - ((k : ℝ) - 1) * a)) = (1 - a) * ((k : ℝ) - 2) := by
            dsimp [a]
            have hne : (k : ℝ) * ((k : ℝ) - 1) - 1 ≠ 0 := hdenom_pos.ne'
            unfold diameter; field_simp; ring
          have hf_left : (1 - a) * ((k : ℝ) - 2) ≤ (k : ℝ) * (1 - 2 * a) := by
            have ha_le : a * ((k : ℝ) + 2) ≤ 2 := by
              dsimp [a]; unfold diameter
              rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
              nlinarith
            linarith
          have hconc : ((k : ℝ) - 3) * (((d - 1) * (1 - d * a))) =
              (d - 2) * (((k : ℝ) - 2) * (1 - ((k : ℝ) - 1) * a)) +
              (((k : ℝ) - 1) - d) * (1 - 2 * a) +
              a * ((k : ℝ) - 3) * (d - 2) * (((k : ℝ) - 1) - d) := by ring
          have hnonneg : 0 ≤ a * ((k : ℝ) - 3) * (d - 2) * (((k : ℝ) - 1) - d) := by
            have h1 : 0 ≤ d - 2 := by dsimp [d]; linarith
            have h2 : 0 ≤ ((k : ℝ) - 1) - d := by dsimp [d]; linarith
            positivity
          have hmul_k : ((k : ℝ) - 3) * ((1 - a) * ((k : ℝ) - 2)) ≤
              ((k : ℝ) - 3) * ((k : ℝ) * ((d - 1) * (1 - d * a))) := by
            nlinarith [hf_right, hf_left, hconc, hnonneg]
          exact le_of_mul_le_mul_left hmul_k (by linarith)
      have hdiv : ((1 - diameter k) / diameter k) * (((k : ℝ) - 2) / (k : ℝ)) *
          ((((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) - 1))⁻¹ * diameter k) ≤
          1 / ((gapPair n).2 : ℝ) - diameter k := by
        have hda : (1 - diameter k) * ((k : ℝ) - 2) / ((k : ℝ) * ((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) - 1)) ≤
            (1 - ((gapPair n).2 : ℝ) * diameter k) / ((gapPair n).2 : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hd_pos]
          nlinarith [mul_le_mul_of_nonneg_right hmain hd_pos.le]
        have h1 : ((1 - diameter k) / diameter k) * (((k : ℝ) - 2) / (k : ℝ)) *
            ((((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) - 1))⁻¹ * diameter k) =
            (1 - diameter k) * ((k : ℝ) - 2) / ((k : ℝ) * ((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) - 1)) := by
          have hne1 : diameter k ≠ 0 := hdiam_pos.ne'
          have hne2 : (k : ℝ) ≠ 0 := hk_pos.ne'
          have hne3 : ((gapPair n).2 : ℝ) ≠ 0 := hd_pos.ne'
          have hne4 : ((gapPair n).2 : ℝ) - 1 ≠ 0 := hd1_pos.ne'
          field_simp
        have h2 : (1 - ((gapPair n).2 : ℝ) * diameter k) / ((gapPair n).2 : ℝ) = 1 / ((gapPair n).2 : ℝ) - diameter k := by
          have hne3 : ((gapPair n).2 : ℝ) ≠ 0 := hd_pos.ne'
          field_simp
        linarith
      calc ((1 - diameter k) / diameter k) * (((k : ℝ) - 2) / (k : ℝ)) *
            (wordScale (gapPair n).1 * (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) - 1))⁻¹ * diameter k)
          = wordScale (gapPair n).1 * (((1 - diameter k) / diameter k) * (((k : ℝ) - 2) / (k : ℝ)) *
            ((((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) - 1))⁻¹ * diameter k)) := by ring
        _ ≤ wordScale (gapPair n).1 * (1 / ((gapPair n).2 : ℝ) - diameter k) :=
            mul_le_mul_of_nonneg_left hdiv hsc.1.le
    rBridge_ge := fun n => by
      have hp := nthInLevels_prop k hk 0 n
      have hd_ge2 : 2 ≤ (gapPair n).2 := hp.2.2.1
      have hsc := wordScale_pos_and_le (gapPair n).1 (fun c hc => (hp.2.1 c hc).1)
      have hd_pos : (0 : ℝ) < ((gapPair n).2 : ℝ) := by exact_mod_cast (by omega : 0 < (gapPair n).2)
      have hd1_pos : (0 : ℝ) < ((gapPair n).2 : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ ((gapPair n).2 : ℝ) by exact_mod_cast hd_ge2]
      dsimp [gfn, rB]
      rw [lurothWord'_affine _ (lurothBranch' (gapPair n).2 (diameter k)), lurothWord'_affine _ (1 / ((gapPair n).2 : ℝ))]
      unfold lurothBranch'
      have hne : diameter k ≠ 0 := hdiam_pos.ne'
      field_simp
      ring_nf
      exact le_rfl
    lBridge_in_hull := fun n => by
      have hp := nthInLevels_prop k hk 0 n
      have hsc := wordScale_pos_and_le (gapPair n).1 (fun c hc => (hp.2.1 c hc).1)
      dsimp [gfn, lB]
      rw [lurothWord'_affine]
      have heq : lurothWord' (gapPair n).1 0 + wordScale (gapPair n).1 * (1 / ((gapPair n).2 : ℝ)) -
          wordScale (gapPair n).1 * (1 / ((gapPair n).2 : ℝ) - diameter k) =
          lurothWord' (gapPair n).1 (diameter k) := by
        rw [lurothWord'_affine (gapPair n).1 (diameter k)]; ring
      rw [heq]
      exact (lurothWord'_maps_Icc k hk (gapPair n).1 hp.2.1 ⟨le_rfl, hdiam_lt_one.le⟩).1
    rBridge_in_hull := fun n => by
      have hp := nthInLevels_prop k hk 0 n
      dsimp [gfn, rB]
      rw [lurothWord'_affine]
      have heq : lurothWord' (gapPair n).1 0 + wordScale (gapPair n).1 * lurothBranch' (gapPair n).2 (diameter k) +
          wordScale (gapPair n).1 * (lurothBranch' (gapPair n).2 1 - lurothBranch' (gapPair n).2 (diameter k)) =
          lurothWord' (gapPair n).1 (lurothBranch' (gapPair n).2 1) := by
        rw [lurothWord'_affine (gapPair n).1 (lurothBranch' (gapPair n).2 1)]; ring
      rw [heq]
      exact (lurothWord'_maps_Icc k hk (gapPair n).1 hp.2.1
        (lurothBranch'_maps_Icc k hk (gapPair n).2 hp.2.2.1 (by have h2 : (gapPair n).2 ≤ k - 1 := hp.2.2.2; omega) ⟨hdiam_lt_one.le, le_rfl⟩)).2
    lBridge_avoid_earlier := fun n m hmn => by
      have hpn := nthInLevels_prop k hk 0 n
      have hpm := nthInLevels_prop k hk 0 m
      have hmono := nthInLevels_mono k hk 0 m n hmn
      dsimp [gfn, lB]
      have himg : Set.Icc (lurothWord' (gapPair n).1 (1 / ((gapPair n).2 : ℝ)) -
            wordScale (gapPair n).1 * (1 / ((gapPair n).2 : ℝ) - diameter k))
            (lurothWord' (gapPair n).1 (1 / ((gapPair n).2 : ℝ))) =
          lurothWord' (gapPair n).1 '' Set.Icc (diameter k) (1 / ((gapPair n).2 : ℝ)) := by
        rw [← lurothWord'_image_Icc (gapPair n).1 (fun c hc => (hpn.2.1 c hc).1)]
        congr 1
        rw [lurothWord'_affine (gapPair n).1 (diameter k), lurothWord'_affine (gapPair n).1 (1 / ((gapPair n).2 : ℝ))]
        ring
      rw [himg]
      exact avoid_earlier_aux k hk (gapPair m).1 (gapPair n).1 hpm.2.1 hpn.2.1
        (gapPair m).2 (gapPair n).2 hpm.2.2 hpn.2.2 hmono.1 hmono.2 _ (Or.inl Set.Subset.rfl)
    rBridge_avoid_earlier := fun n m hmn => by
      have hpn := nthInLevels_prop k hk 0 n
      have hpm := nthInLevels_prop k hk 0 m
      have hmono := nthInLevels_mono k hk 0 m n hmn
      dsimp [gfn, rB]
      have himg : Set.Icc (lurothWord' (gapPair n).1 (lurothBranch' (gapPair n).2 (diameter k)))
            (lurothWord' (gapPair n).1 (lurothBranch' (gapPair n).2 (diameter k)) +
              wordScale (gapPair n).1 * (lurothBranch' (gapPair n).2 1 - lurothBranch' (gapPair n).2 (diameter k))) =
          lurothWord' (gapPair n).1 '' Set.Icc (lurothBranch' (gapPair n).2 (diameter k)) (lurothBranch' (gapPair n).2 1) := by
        rw [← lurothWord'_image_Icc (gapPair n).1 (fun c hc => (hpn.2.1 c hc).1)]
        congr 1
        rw [lurothWord'_affine (gapPair n).1 (lurothBranch' (gapPair n).2 (diameter k)),
            lurothWord'_affine (gapPair n).1 (lurothBranch' (gapPair n).2 1)]
        ring
      rw [himg]
      exact avoid_earlier_aux k hk (gapPair m).1 (gapPair n).1 hpm.2.1 hpn.2.1
        (gapPair m).2 (gapPair n).2 hpm.2.2 hpn.2.2 hmono.1 hmono.2 _ (Or.inr Set.Subset.rfl)
  }, rfl, rfl, fun n => by
    have hp := nthInLevels_prop k hk 0 n
    have hsc := wordScale_pos_and_le (gapPair n).1 (fun c hc => (hp.2.1 c hc).1)
    dsimp [gfn]
    rw [lurothWord'_affine _ (lurothBranch' (gapPair n).2 (diameter k)), lurothWord'_affine _ (1 / ((gapPair n).2 : ℝ))]
    have hdiff : lurothWord' (gapPair n).1 0 + wordScale (gapPair n).1 * lurothBranch' (gapPair n).2 (diameter k) -
        (lurothWord' (gapPair n).1 0 + wordScale (gapPair n).1 * (1 / ((gapPair n).2 : ℝ))) =
        wordScale (gapPair n).1 * (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) - 1))⁻¹ * diameter k := by
      unfold lurothBranch'; ring
    rw [hdiff]
    have hd_ge : (2 : ℝ) ≤ ((gapPair n).2 : ℝ) := by exact_mod_cast hp.2.2.1
    have hinv_le : (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) - 1))⁻¹ ≤ (2 : ℝ)⁻¹ := by
      rw [inv_le_inv₀ (by nlinarith) (by norm_num)]
      nlinarith
    have hsc_le1 : wordScale (gapPair n).1 ≤ 1 := le_trans hsc.2 (pow_le_one₀ (by norm_num) (by norm_num))
    calc wordScale (gapPair n).1 * (((gapPair n).2 : ℝ) * (((gapPair n).2 : ℝ) - 1))⁻¹ * diameter k
        ≤ 1 * (2 : ℝ)⁻¹ * diameter k := by
          gcongr
          exact inv_nonneg.mpr (by nlinarith)
      _ = diameter k / 2 := by ring⟩
