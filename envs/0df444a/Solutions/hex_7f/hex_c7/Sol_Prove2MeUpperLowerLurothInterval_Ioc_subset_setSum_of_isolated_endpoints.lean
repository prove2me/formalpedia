-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.Ioc_subset_setSum_of_isolated_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:49:54.483077+00:00
-- url     : https://prove2.me/submissions/0b50768f-4b67-440c-b12a-3ac01bbacfa0

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Definitions.hex_c3.hex_43.Def_Prove2MeUpperLowerLurothInterval_Prefix
import Definitions.hex_fb.hex_f2.Def_Prove2MeUpperLowerLurothInterval_GapPresentation
import Theorems.hex_1b.hex_e6.Thm_Prove2MeUpperLowerLurothInterval_oriented_gap_lemma_sum_pos
import Theorems.hex_98.hex_e3.Thm_Prove2MeUpperLowerLurothInterval_upperDigitSet_gapPresentation
import Theorems.hex_dc.hex_b7.Thm_Prove2MeUpperLowerLurothInterval_closure_lowerDigitSet_gapPresentation
import Theorems.hex_c6.hex_67.Thm_Prove2MeUpperLowerLurothInterval_closure_lowerDigitSet_mem_or_prefix
import Theorems.hex_ca.hex_a4.Thm_Prove2MeUpperLowerLurothInterval_upperDigitSet_subset_Icc
import Theorems.hex_b2.hex_f2.Thm_Prove2MeUpperLowerLurothInterval_closure_lowerDigitSet_subset_Icc
import Theorems.hex_d9.hex_ee.Thm_Prove2MeUpperLowerLurothInterval_lowerDigitSet_subset_Ioc
import Theorems.hex_58.hex_2a.Thm_Prove2MeUpperLowerLurothInterval_thickness_product_ge_one

open Prove2MeUpperLowerLurothInterval
open scoped BigOperators

private noncomputable def wordScale (w : List ℕ) : ℝ :=
  (w.map (fun d => ((d : ℝ) * ((d : ℝ) - 1))⁻¹)).prod

private lemma wordScale_nil : wordScale [] = 1 := rfl

private lemma wordScale_cons (d : ℕ) (w : List ℕ) :
    wordScale (d :: w) = ((d : ℝ) * ((d : ℝ) - 1))⁻¹ * wordScale w := by
  simp [wordScale]

private lemma wordScale_append_singleton (w : List ℕ) (d : ℕ) :
    wordScale (w ++ [d]) = wordScale w * ((d : ℝ) * ((d : ℝ) - 1))⁻¹ := by
  simp [wordScale, List.map_append, List.prod_append]

private lemma lurothWord_affine (w : List ℕ) (t : ℝ) :
    lurothWord w t = lurothWord w 0 + wordScale w * t := by
  induction w with
  | nil => simp [lurothWord, wordScale_nil]
  | cons d w' ih =>
    change lurothBranch d (lurothWord w' t) =
      lurothBranch d (lurothWord w' 0) + wordScale (d :: w') * t
    rw [ih, wordScale_cons]
    unfold lurothBranch
    ring

private lemma lurothWord_append_singleton (w : List ℕ) (d : ℕ) (t : ℝ) :
    lurothWord (w ++ [d]) t = lurothWord w (lurothBranch d t) := by
  simp [lurothWord, List.foldr_append]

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

private lemma wordScale_prefix_ge (seq : ℕ → ℕ) (hseq : ∀ i, 2 ≤ seq i) {i j : ℕ} (hij : i ≤ j) :
    wordScale (List.ofFn (fun t : Fin j => seq t)) ≤ wordScale (List.ofFn (fun t : Fin i => seq t)) := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; exact le_rfl
  | succ m ih =>
    by_cases him : i = m + 1
    · subst him; exact le_rfl
    · have him_le : i ≤ m := by omega
      have hih := ih him_le
      have hsplit : List.ofFn (fun t : Fin (m + 1) => seq t) =
          List.ofFn (fun t : Fin m => seq t) ++ [seq m] := by
        rw [List.ofFn_succ']
        simp
      rw [hsplit, wordScale_append_singleton]
      have hsc_pos := (wordScale_pos_and_le (List.ofFn (fun t : Fin m => seq t)) (fun d hd => by
        rw [List.mem_ofFn] at hd; rcases hd with ⟨t, rfl⟩; exact hseq t)).1
      have hm_ge : (2 : ℝ) ≤ (seq m : ℝ) := by exact_mod_cast hseq m
      have hfac_le : ((seq m : ℝ) * ((seq m : ℝ) - 1))⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right; nlinarith
      calc wordScale (List.ofFn (fun t : Fin m => seq t)) * ((seq m : ℝ) * ((seq m : ℝ) - 1))⁻¹
          ≤ wordScale (List.ofFn (fun t : Fin m => seq t)) * 1 :=
            mul_le_mul_of_nonneg_left hfac_le hsc_pos.le
        _ = wordScale (List.ofFn (fun t : Fin m => seq t)) := mul_one _
        _ ≤ wordScale (List.ofFn (fun t : Fin i => seq t)) := hih

private lemma lurothValue_succ (seq : ℕ → ℕ) (hseq : ∀ i, 2 ≤ seq i) :
    lurothValue seq = lurothBranch (seq 0) (lurothValue (fun i => seq (i + 1))) := by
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
  change ∑' i, term i = lurothBranch (seq 0) (lurothValue (fun i => seq (i + 1)))
  rw [hsplit, ht0, hts, tsum_mul_left]
  rfl

private lemma lurothValue_split (n : ℕ) (seq : ℕ → ℕ) (hseq : ∀ i, 2 ≤ seq i) :
    lurothValue seq = lurothWord (List.ofFn (fun i : Fin n => seq i)) (lurothValue (fun i => seq (n + i))) := by
  induction n generalizing seq with
  | zero => simp [lurothWord]
  | succ m ih =>
    rw [List.ofFn_succ, lurothWord]
    change lurothValue seq = lurothBranch (seq 0)
      (lurothWord (List.ofFn (fun i : Fin m => seq (i + 1))) (lurothValue (fun i => seq (m + 1 + i))))
    have h1 : (fun i => seq (m + 1 + i)) = (fun i => (fun j => seq (j + 1)) (m + i)) := by
      ext i; ring_nf
    rw [h1, ← ih (fun j => seq (j + 1)) (fun j => hseq (j + 1))]
    exact lurothValue_succ seq hseq

private lemma const_m_lurothValue (m : ℕ) (hm : 2 ≤ m) :
    lurothValue (fun _ => m) = diameter m := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hdenom_pos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) - 1 := by nlinarith
  let r : ℝ := ((m : ℝ) * ((m : ℝ) - 1))⁻¹
  have hr_nonneg : 0 ≤ r := inv_nonneg.mpr (mul_pos hm_pos hm1_pos).le
  have hr_lt : r < 1 := by
    rw [inv_lt_one_iff₀]
    right
    nlinarith
  let term : ℕ → ℝ := fun i =>
    ((m : ℝ) * ∏ j ∈ Finset.range i, (m : ℝ) * ((m : ℝ) - 1))⁻¹
  have hterm : ∀ i, term i = (m : ℝ)⁻¹ * r ^ i := by
    intro i
    dsimp [term, r]
    rw [Finset.prod_const, Finset.card_range, mul_inv, inv_pow]
  change ∑' i, term i = diameter m
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt]
  unfold diameter
  dsimp [r]
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
  have hdenom_ne : (m : ℝ) * ((m : ℝ) - 1) - 1 ≠ 0 := hdenom_pos.ne'
  field_simp

private lemma diam_bounds (k : ℕ) (hk : 3 ≤ k) :
    0 < diameter k ∧ diameter k < 1 / 2 := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdenom_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) - 1 := by nlinarith
  unfold diameter
  refine ⟨div_pos (by linarith) hdenom_pos, ?_⟩
  rw [div_lt_div_iff₀ hdenom_pos (by norm_num)]
  nlinarith

private lemma one_mem_upperDigitSet (k : ℕ) (hk : 2 ≤ k) : (1 : ℝ) ∈ upperDigitSet k := by
  refine ⟨fun _ => 2, fun _ => ⟨le_rfl, hk⟩, ?_⟩
  rw [const_m_lurothValue 2 le_rfl]
  unfold diameter
  norm_num

private lemma diameter_mem_lowerDigitSet (k : ℕ) (hk : 2 ≤ k) : diameter k ∈ lowerDigitSet k :=
  ⟨fun _ => k, fun _ => ⟨hk, le_rfl⟩, (const_m_lurothValue k hk).symm⟩

private lemma lurothBranch_mem_upper (k d : ℕ) (hd : 2 ≤ d ∧ d ≤ k) {y : ℝ} (hy : y ∈ upperDigitSet k) :
    lurothBranch d y ∈ upperDigitSet k := by
  rcases hy with ⟨seq, hseq, rfl⟩
  refine ⟨fun i => match i with | 0 => d | i + 1 => seq i, fun i => ?_, ?_⟩
  · cases i with
    | zero => exact hd
    | succ j => exact hseq j
  · symm
    rw [lurothValue_succ _ (fun i => by cases i with | zero => exact hd.1 | succ j => exact (hseq j).1)]

private lemma lurothWord_maps_upper (k : ℕ) (w : List ℕ) (hw : ∀ d ∈ w, 2 ≤ d ∧ d ≤ k) :
    lurothWord w '' upperDigitSet k ⊆ upperDigitSet k := by
  rintro x ⟨y, hy, rfl⟩
  induction w with
  | nil => simpa [lurothWord] using hy
  | cons d w' ih =>
    exact lurothBranch_mem_upper k d (hw d List.mem_cons_self)
      (ih (fun z hz => hw z (List.mem_cons_of_mem d hz)))

private lemma lurothBranch_mem_lower (k d : ℕ) (hd : k ≤ d) (hk : 2 ≤ k) {y : ℝ} (hy : y ∈ lowerDigitSet k) :
    lurothBranch d y ∈ lowerDigitSet k := by
  rcases hy with ⟨seq, hseq, rfl⟩
  refine ⟨fun i => match i with | 0 => d | i + 1 => seq i, fun i => ?_, ?_⟩
  · cases i with
    | zero => exact ⟨le_trans hk hd, hd⟩
    | succ j => exact hseq j
  · symm
    rw [lurothValue_succ _ (fun i => by cases i with | zero => exact le_trans hk hd | succ j => exact (hseq j).1)]

private lemma lurothWord_maps_lower (k : ℕ) (hk : 2 ≤ k) (w : List ℕ) (hw : ∀ d ∈ w, k ≤ d) :
    lurothWord w '' lowerDigitSet k ⊆ lowerDigitSet k := by
  rintro x ⟨y, hy, rfl⟩
  induction w with
  | nil => simpa [lurothWord] using hy
  | cons d w' ih =>
    exact lurothBranch_mem_lower k d (hw d List.mem_cons_self) hk
      (ih (fun z hz => hw z (List.mem_cons_of_mem d hz)))

private lemma lurothWord_maps_closure_lower (k : ℕ) (hk : 2 ≤ k) (w : List ℕ) (hw : ∀ d ∈ w, k ≤ d) :
    lurothWord w '' closure (lowerDigitSet k) ⊆ closure (lowerDigitSet k) := by
  have hcont : Continuous (lurothWord w) := by
    have : lurothWord w = fun t => lurothWord w 0 + wordScale w * t := by
      ext t; exact lurothWord_affine w t
    rw [this]
    exact continuous_const.add (continuous_const.mul continuous_id)
  calc
    lurothWord w '' closure (lowerDigitSet k)
        ⊆ closure (lurothWord w '' lowerDigitSet k) := image_closure_subset_closure_image hcont
    _ ⊆ closure (lowerDigitSet k) := closure_mono (lurothWord_maps_lower k hk w hw)

private lemma zero_mem_closure_lower (k : ℕ) (hk : 3 ≤ k) :
    (0 : ℝ) ∈ closure (lowerDigitSet k) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  let d := max k (N + 2)
  have hd_ge_k : k ≤ d := le_max_left _ _
  have hd_ge3 : 3 ≤ d := by omega
  have hd_ge2 : 2 ≤ d := by omega
  have hmem : diameter d ∈ lowerDigitSet k := ⟨fun _ => d, fun _ => ⟨hd_ge2, hd_ge_k⟩, (const_m_lurothValue d hd_ge2).symm⟩
  refine ⟨diameter d, hmem, ?_⟩
  have hdb := diam_bounds d hd_ge3
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge3
  have hN_real : (N : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast le_max_right k (N + 2)
  have h1 : diameter d ≤ 1 / ((d : ℝ) - 1) := by
    unfold diameter
    rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith
  have h2 : 1 / ((d : ℝ) - 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hdb.1]
  linarith

private lemma one_div_mem_closure_lower (k d : ℕ) (hk : 3 ≤ k) (hd : k ≤ d) :
    1 / (d : ℝ) ∈ closure (lowerDigitSet k) := by
  have h0 := zero_mem_closure_lower k hk
  have hmem := lurothWord_maps_closure_lower k (by omega) [d] (fun x hx => by simp at hx; subst hx; exact hd)
    ⟨0, h0, rfl⟩
  simpa [lurothWord, lurothBranch] using hmem

private lemma disjoint_gap_closure_lower (k d : ℕ) (hk : 3 ≤ k) (hd : k ≤ d) :
    Disjoint (Set.Ioo (lurothBranch (d + 1) (diameter k)) (1 / (d : ℝ))) (closure (lowerDigitSet k)) := by
  let U : Set ℝ := Set.Iic (lurothBranch (d + 1) (diameter k)) ∪ Set.Ici (1 / (d : ℝ))
  have hU_closed : IsClosed U := isClosed_Iic.union isClosed_Ici
  have hsub : lowerDigitSet k ⊆ U := by
    rintro y ⟨seq, hseq, rfl⟩
    have h2 : ∀ i, 2 ≤ seq i := fun i => (hseq i).1
    rw [lurothValue_succ seq h2]
    have htail_ioc := lowerDigitSet_subset_Ioc k (by omega) ⟨fun i => seq (i + 1), fun i => hseq (i + 1), rfl⟩
    by_cases hle : seq 0 ≤ d
    · right
      rw [Set.mem_Ici]
      have hs0_ge2 : (2 : ℝ) ≤ (seq 0 : ℝ) := by exact_mod_cast (hseq 0).1
      have hs0_pos : (0 : ℝ) < (seq 0 : ℝ) := by linarith
      have hs0_le : (seq 0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hle
      have h1 : 1 / (d : ℝ) ≤ 1 / (seq 0 : ℝ) := one_div_le_one_div_of_le hs0_pos hs0_le
      have hs01_pos : (0 : ℝ) < (seq 0 : ℝ) - 1 := by linarith
      unfold lurothBranch
      have hmul : 0 < ((seq 0 : ℝ) * ((seq 0 : ℝ) - 1))⁻¹ * lurothValue (fun i => seq (i + 1)) :=
        mul_pos (inv_pos.mpr (mul_pos hs0_pos hs01_pos)) htail_ioc.1
      linarith
    · left
      rw [Set.mem_Iic]
      have hd1_le : d + 1 ≤ seq 0 := by omega
      have hd1_real : ((d : ℝ) + 1) ≤ (seq 0 : ℝ) := by exact_mod_cast hd1_le
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
      unfold lurothBranch
      push_cast
      have h1 : 1 / (seq 0 : ℝ) ≤ 1 / ((d : ℝ) + 1) := one_div_le_one_div_of_le hd1_pos hd1_real
      have h2 : ((seq 0 : ℝ) * ((seq 0 : ℝ) - 1))⁻¹ * lurothValue (fun i => seq (i + 1)) ≤
          (((d : ℝ) + 1) * (((d : ℝ) + 1) - 1))⁻¹ * diameter k := by
        apply mul_le_mul _ htail_ioc.2 htail_ioc.1.le (inv_nonneg.mpr (by nlinarith))
        exact inv_anti₀ (by nlinarith) (mul_le_mul hd1_real (by linarith) (by linarith) (by linarith))
      linarith
  have hclos_sub : closure (lowerDigitSet k) ⊆ U := hU_closed.closure_subset_iff.mpr hsub
  rw [Set.disjoint_left]
  intro x hx hx_clos
  rcases hclos_sub hx_clos with h1 | h2
  · exact absurd hx.1 (not_lt.mpr h1)
  · exact absurd hx.2 (not_lt.mpr h2)

private lemma closure_lower_rescaled (k M : ℕ) (hk : 3 ≤ k) (hM : k ≤ M)
    {y : ℝ} (hy : y ∈ closure (lowerDigitSet k))
    (hy1 : 1 / (M : ℝ) < y) (hy2 : y ≤ lurothBranch M (diameter k)) :
    (M : ℝ) * ((M : ℝ) - 1) * (y - 1 / (M : ℝ)) ∈ closure (lowerDigitSet k) := by
  have hM_real : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 3 ≤ M)
  have hdb := diam_bounds k hk
  have hbranch_lt : lurothBranch M (diameter k) < 1 / ((M : ℝ) - 1) := by
    unfold lurothBranch
    have hM_ne : (M : ℝ) ≠ 0 := by linarith
    have hM1_ne : (M : ℝ) - 1 ≠ 0 := by linarith
    have h1 : 1 / (M : ℝ) + ((M : ℝ) * ((M : ℝ) - 1))⁻¹ * 1 = 1 / ((M : ℝ) - 1) := by
      field_simp; ring
    have hmul : ((M : ℝ) * ((M : ℝ) - 1))⁻¹ * diameter k < ((M : ℝ) * ((M : ℝ) - 1))⁻¹ * 1 :=
      mul_lt_mul_of_pos_left (by linarith [hdb.2]) (inv_pos.mpr (by nlinarith))
    linarith
  let f : ℝ → ℝ := fun z => (M : ℝ) * ((M : ℝ) - 1) * (z - 1 / (M : ℝ))
  have hf_cont : Continuous f := continuous_const.mul (continuous_id.sub continuous_const)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := Metric.continuous_iff.mp hf_cont y ε hε
  let δ := min δ₀ (min (y - 1 / (M : ℝ)) (1 / ((M : ℝ) - 1) - y))
  have hδ_pos : 0 < δ := lt_min hδ₀ (lt_min (sub_pos.mpr hy1) (sub_pos.mpr (lt_of_le_of_lt hy2 hbranch_lt)))
  obtain ⟨z, hz_mem, hz_dist⟩ := Metric.mem_closure_iff.mp hy δ hδ_pos
  have hz_abs : |z - y| < δ := by rwa [Real.dist_eq, abs_sub_comm] at hz_dist
  have hle_y : y - δ < z := by linarith [(abs_lt.mp hz_abs).1]
  have hle_y2 : z < y + δ := by linarith [(abs_lt.mp hz_abs).2]
  have hδ1 : δ ≤ y - 1 / (M : ℝ) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ2 : δ ≤ 1 / ((M : ℝ) - 1) - y := le_trans (min_le_right _ _) (min_le_right _ _)
  have hz1 : 1 / (M : ℝ) < z := by linarith
  have hz2 : z < 1 / ((M : ℝ) - 1) := by linarith
  rcases hz_mem with ⟨seq, hseq, rfl⟩
  have h2 : ∀ i, 2 ≤ seq i := fun i => (hseq i).1
  rw [lurothValue_succ seq h2] at hz1 hz2
  have htail_mem : lurothValue (fun i => seq (i + 1)) ∈ lowerDigitSet k :=
    ⟨fun i => seq (i + 1), fun i => hseq (i + 1), rfl⟩
  have htail_ioc := lowerDigitSet_subset_Ioc k (by omega) htail_mem
  have hs0_eq : seq 0 = M := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs0_ge2 : (2 : ℝ) ≤ (seq 0 : ℝ) := by exact_mod_cast (hseq 0).1
      have hs0_le : (seq 0 : ℝ) ≤ (M : ℝ) - 1 := by
        have h1' : (seq 0 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (by omega : seq 0 + 1 ≤ M)
        linarith
      have hs0_pos : (0 : ℝ) < (seq 0 : ℝ) := by linarith
      have h1 : 1 / ((M : ℝ) - 1) ≤ 1 / (seq 0 : ℝ) := one_div_le_one_div_of_le hs0_pos hs0_le
      have hs01_pos : (0 : ℝ) < (seq 0 : ℝ) - 1 := by linarith
      unfold lurothBranch at hz2
      have hmul : 0 < ((seq 0 : ℝ) * ((seq 0 : ℝ) - 1))⁻¹ * lurothValue (fun i => seq (i + 1)) :=
        mul_pos (inv_pos.mpr (mul_pos hs0_pos hs01_pos)) htail_ioc.1
      linarith
    · have hs0_ge : (M : ℝ) + 1 ≤ (seq 0 : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ seq 0)
      have h1 : 1 / (seq 0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := one_div_le_one_div_of_le (by linarith) hs0_ge
      have h2' : ((seq 0 : ℝ) * ((seq 0 : ℝ) - 1))⁻¹ * lurothValue (fun i => seq (i + 1)) ≤
          (((M : ℝ) + 1) * (M : ℝ))⁻¹ * diameter k := by
        apply mul_le_mul _ htail_ioc.2 htail_ioc.1.le (inv_nonneg.mpr (by nlinarith))
        exact inv_anti₀ (by nlinarith) (mul_le_mul hs0_ge (by linarith) (by linarith) (by linarith))
      have h3 : 1 / ((M : ℝ) + 1) + (((M : ℝ) + 1) * (M : ℝ))⁻¹ * diameter k < 1 / (M : ℝ) := by
        have hM_ne : (M : ℝ) ≠ 0 := by linarith
        have hM1_ne : (M : ℝ) + 1 ≠ 0 := by linarith
        have hdiff : 1 / (M : ℝ) - (1 / ((M : ℝ) + 1) + (((M : ℝ) + 1) * (M : ℝ))⁻¹ * diameter k) =
            (1 - diameter k) / ((M : ℝ) * ((M : ℝ) + 1)) := by field_simp; ring
        have hpos : 0 < (1 - diameter k) / ((M : ℝ) * ((M : ℝ) + 1)) :=
          div_pos (by linarith [hdb.2]) (by nlinarith)
        linarith
      unfold lurothBranch at hz1
      linarith
  have hf_val : f (lurothValue seq) = lurothValue (fun i => seq (i + 1)) := by
    rw [lurothValue_succ seq h2, hs0_eq]
    dsimp [f, lurothBranch]
    have hM_ne : (M : ℝ) ≠ 0 := by linarith
    have hM1_ne : (M : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  refine ⟨lurothValue (fun i => seq (i + 1)), htail_mem, ?_⟩
  rw [← hf_val, dist_comm]
  exact hδ₀_prop (lurothValue seq) (lt_of_lt_of_le (by rwa [dist_comm]) (min_le_left _ _))

private def gapPresentationAffine {X : Set ℝ} {ℓ r : ℝ} (hX : GapPresentation X ℓ r)
    (c s : ℝ) (hs : 0 < s) :
    GapPresentation ((fun t => c + s * t) '' X) ℓ r where
  lo := c + s * hX.lo
  hi := c + s * hX.hi
  lo_mem := ⟨hX.lo, hX.lo_mem, rfl⟩
  hi_mem := ⟨hX.hi, hX.hi_mem, rfl⟩
  hull_le := by nlinarith [hX.hull_le]
  subset_hull := by
    rintro y ⟨t, ht, rfl⟩
    have h := hX.subset_hull ht
    exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
  gaps n := (c + s * (hX.gaps n).1, c + s * (hX.gaps n).2)
  gap_lt n := by nlinarith [hX.gap_lt n]
  gap_endpoints n :=
    ⟨⟨(hX.gaps n).1, (hX.gap_endpoints n).1, rfl⟩,
     ⟨(hX.gaps n).2, (hX.gap_endpoints n).2, rfl⟩⟩
  gap_disjoint n := by
    rw [Set.disjoint_left]
    rintro y hy ⟨t, ht, rfl⟩
    have ht_in : t ∈ Set.Ioo (hX.gaps n).1 (hX.gaps n).2 :=
      ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
    exact Set.disjoint_left.mp (hX.gap_disjoint n) ht_in ht
  cover_compl y hy hy_not := by
    let t := (y - c) / s
    have hy_eq : y = c + s * t := by dsimp [t]; field_simp [hs.ne']; ring
    have ht_hull : t ∈ Set.Icc hX.lo hX.hi := by
      rw [hy_eq] at hy
      exact ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
    have ht_not : t ∉ X := fun htX => hy_not ⟨t, htX, hy_eq.symm⟩
    obtain ⟨n, hn⟩ := hX.cover_compl t ht_hull ht_not
    refine ⟨n, ?_⟩
    rw [hy_eq]
    exact ⟨by nlinarith [hn.1], by nlinarith [hn.2]⟩
  lBridge n := s * hX.lBridge n
  rBridge n := s * hX.rBridge n
  lBridge_ge n := by
    have h := hX.lBridge_ge n
    nlinarith [show (c + s * (hX.gaps n).2) - (c + s * (hX.gaps n).1) =
      s * ((hX.gaps n).2 - (hX.gaps n).1) by ring]
  rBridge_ge n := by
    have h := hX.rBridge_ge n
    nlinarith [show (c + s * (hX.gaps n).2) - (c + s * (hX.gaps n).1) =
      s * ((hX.gaps n).2 - (hX.gaps n).1) by ring]
  lBridge_in_hull n := by nlinarith [hX.lBridge_in_hull n]
  rBridge_in_hull n := by nlinarith [hX.rBridge_in_hull n]
  lBridge_avoid_earlier n m hmn := by
    rw [Set.disjoint_left]
    rintro y hy hy_br
    let t := (y - c) / s
    have hy_eq : y = c + s * t := by dsimp [t]; field_simp [hs.ne']; ring
    rw [hy_eq] at hy hy_br
    have ht_in : t ∈ Set.Ioo (hX.gaps m).1 (hX.gaps m).2 :=
      ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
    have ht_br : t ∈ Set.Icc ((hX.gaps n).1 - hX.lBridge n) (hX.gaps n).1 :=
      ⟨by nlinarith [hy_br.1], by nlinarith [hy_br.2]⟩
    exact Set.disjoint_left.mp (hX.lBridge_avoid_earlier n m hmn) ht_in ht_br
  rBridge_avoid_earlier n m hmn := by
    rw [Set.disjoint_left]
    rintro y hy hy_br
    let t := (y - c) / s
    have hy_eq : y = c + s * t := by dsimp [t]; field_simp [hs.ne']; ring
    rw [hy_eq] at hy hy_br
    have ht_in : t ∈ Set.Ioo (hX.gaps m).1 (hX.gaps m).2 :=
      ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
    have ht_br : t ∈ Set.Icc (hX.gaps n).2 ((hX.gaps n).2 + hX.rBridge n) :=
      ⟨by nlinarith [hy_br.1], by nlinarith [hy_br.2]⟩
    exact Set.disjoint_left.mp (hX.rBridge_avoid_earlier n m hmn) ht_in ht_br

set_option maxHeartbeats 400000 in
private lemma gapPresentation_lower_trunc (k M : ℕ) (hk : 3 ≤ k) (hM : k ≤ M) :
    ∃ g : GapPresentation (closure (lowerDigitSet k) ∩ Set.Icc 0 (lurothBranch M (diameter k)))
      (((k : ℝ) + diameter k) / (1 - diameter k)) (diameter k / (1 - diameter k)),
      g.lo = 0 ∧ g.hi = lurothBranch M (diameter k) ∧
      ∀ n, (g.gaps n).2 - (g.gaps n).1 < 1 / ((M : ℝ) * ((M : ℝ) - 1)) := by
  obtain ⟨gS, hgS_lo, hgS_hi, _⟩ := closure_lowerDigitSet_gapPresentation k hk
  let hi' := lurothBranch M (diameter k)
  let S_M := closure (lowerDigitSet k) ∩ Set.Icc 0 hi'
  have hdb := diam_bounds k hk
  have hM_real : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 3 ≤ M)
  have hhi_mem : hi' ∈ closure (lowerDigitSet k) :=
    subset_closure (lurothBranch_mem_lower k M hM (by omega) (diameter_mem_lowerDigitSet k (by omega)))
  have hhi_le_diam : hi' ≤ diameter k := by
    have := closure_lowerDigitSet_subset_Icc k (by omega) hhi_mem
    exact this.2
  have hhi_pos : 0 < hi' := by
    unfold hi' lurothBranch
    have h1 : 0 < ((M : ℝ) * ((M : ℝ) - 1))⁻¹ := inv_pos.mpr (by nlinarith)
    linarith [mul_pos h1 hdb.1, div_pos one_pos (by linarith : (0 : ℝ) < (M : ℝ))]
  let isGood : ℕ → Prop := fun n => (gS.gaps n).2 ≤ hi'
  have hgood_inf : {n | isGood n}.Infinite := by
    let f : ℕ → ℕ := fun i =>
      let d := M + i
      let z := (lurothBranch (d + 1) (diameter k) + 1 / (d : ℝ)) / 2
      have hd_ge : k ≤ d := by omega
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hlt : lurothBranch (d + 1) (diameter k) < 1 / (d : ℝ) := by
        unfold lurothBranch
        push_cast
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
        have hd1_ne : (d : ℝ) + 1 ≠ 0 := by linarith
        have hsub : (d : ℝ) + 1 - 1 = (d : ℝ) := by ring
        have hdiff : 1 / (d : ℝ) - (1 / ((d : ℝ) + 1) + (((d : ℝ) + 1) * ((d : ℝ) + 1 - 1))⁻¹ * diameter k) =
            (1 - diameter k) / ((d : ℝ) * ((d : ℝ) + 1)) := by rw [hsub]; field_simp; ring
        have hpos : 0 < (1 - diameter k) / ((d : ℝ) * ((d : ℝ) + 1)) :=
          div_pos (by linarith [hdb.2]) (by positivity)
        linarith
      have hz_in : z ∈ Set.Ioo (lurothBranch (d + 1) (diameter k)) (1 / (d : ℝ)) :=
        ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
      have hz_not : z ∉ closure (lowerDigitSet k) :=
        Set.disjoint_left.mp (disjoint_gap_closure_lower k d hk hd_ge) hz_in
      have h1d_le : 1 / (d : ℝ) ≤ diameter k :=
        (closure_lowerDigitSet_subset_Icc k (by omega) (one_div_mem_closure_lower k d hk hd_ge)).2
      have hbr_nonneg : 0 ≤ lurothBranch (d + 1) (diameter k) := by
        unfold lurothBranch; push_cast
        have : 0 ≤ (((d : ℝ) + 1) * (((d : ℝ) + 1) - 1))⁻¹ := inv_nonneg.mpr (by nlinarith)
        linarith [mul_nonneg this hdb.1.le, div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ (d : ℝ) + 1)]
      have hz_hull : z ∈ Set.Icc gS.lo gS.hi := by
        rw [hgS_lo, hgS_hi]
        exact ⟨by linarith [hz_in.1, hbr_nonneg], by linarith [hz_in.2, h1d_le]⟩
      Classical.choose (gS.cover_compl z hz_hull hz_not)
    have hf_prop : ∀ i,
        lurothBranch (M + i + 1) (diameter k) ≤ (gS.gaps (f i)).1 ∧
        (gS.gaps (f i)).2 ≤ 1 / ((M + i : ℕ) : ℝ) ∧
        isGood (f i) := by
      intro i
      let d := M + i
      let z := (lurothBranch (d + 1) (diameter k) + 1 / (d : ℝ)) / 2
      have hd_ge : k ≤ d := by omega
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hlt : lurothBranch (d + 1) (diameter k) < 1 / (d : ℝ) := by
        unfold lurothBranch; push_cast
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
        have hd1_ne : (d : ℝ) + 1 ≠ 0 := by linarith
        have hsub : (d : ℝ) + 1 - 1 = (d : ℝ) := by ring
        have hdiff : 1 / (d : ℝ) - (1 / ((d : ℝ) + 1) + (((d : ℝ) + 1) * ((d : ℝ) + 1 - 1))⁻¹ * diameter k) =
            (1 - diameter k) / ((d : ℝ) * ((d : ℝ) + 1)) := by rw [hsub]; field_simp; ring
        have hpos : 0 < (1 - diameter k) / ((d : ℝ) * ((d : ℝ) + 1)) :=
          div_pos (by linarith [hdb.2]) (by positivity)
        linarith
      have hz_in : z ∈ Set.Ioo (lurothBranch (d + 1) (diameter k)) (1 / (d : ℝ)) :=
        ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
      have hz_not : z ∉ closure (lowerDigitSet k) :=
        Set.disjoint_left.mp (disjoint_gap_closure_lower k d hk hd_ge) hz_in
      have h1d_le : 1 / (d : ℝ) ≤ diameter k :=
        (closure_lowerDigitSet_subset_Icc k (by omega) (one_div_mem_closure_lower k d hk hd_ge)).2
      have hbr_nonneg : 0 ≤ lurothBranch (d + 1) (diameter k) := by
        unfold lurothBranch; push_cast
        have : 0 ≤ (((d : ℝ) + 1) * (((d : ℝ) + 1) - 1))⁻¹ := inv_nonneg.mpr (by nlinarith)
        linarith [mul_nonneg this hdb.1.le, div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ (d : ℝ) + 1)]
      have hz_hull : z ∈ Set.Icc gS.lo gS.hi := by
        rw [hgS_lo, hgS_hi]
        exact ⟨by linarith [hz_in.1, hbr_nonneg], by linarith [hz_in.2, h1d_le]⟩
      have hspec := Classical.choose_spec (gS.cover_compl z hz_hull hz_not)
      change z ∈ Set.Ioo (gS.gaps (f i)).1 (gS.gaps (f i)).2 at hspec
      have hbr_mem : lurothBranch (d + 1) (diameter k) ∈ closure (lowerDigitSet k) :=
        subset_closure (lurothBranch_mem_lower k (d + 1) (by omega) (by omega) (diameter_mem_lowerDigitSet k (by omega)))
      have h1d_mem : 1 / (d : ℝ) ∈ closure (lowerDigitSet k) := one_div_mem_closure_lower k d hk hd_ge
      have h1 : lurothBranch (d + 1) (diameter k) ≤ (gS.gaps (f i)).1 := by
        by_contra hcon; push_neg at hcon
        exact Set.disjoint_left.mp (gS.gap_disjoint (f i)) ⟨hcon, lt_trans hz_in.1 hspec.2⟩ hbr_mem
      have h2 : (gS.gaps (f i)).2 ≤ 1 / (d : ℝ) := by
        by_contra hcon; push_neg at hcon
        exact Set.disjoint_left.mp (gS.gap_disjoint (f i)) ⟨lt_trans hspec.1 hz_in.2, hcon⟩ h1d_mem
      have h1d_le_hi' : 1 / (d : ℝ) ≤ hi' := by
        have h1M : 1 / (d : ℝ) ≤ 1 / (M : ℝ) :=
          one_div_le_one_div_of_le (by linarith) (by exact_mod_cast (by omega : M ≤ d))
        have hM_lt : 1 / (M : ℝ) ≤ hi' := by
          unfold hi' lurothBranch
          linarith [mul_pos (inv_pos.mpr (by nlinarith : 0 < (M : ℝ) * ((M : ℝ) - 1))) hdb.1]
        exact le_trans h1M hM_lt
      exact ⟨h1, h2, le_trans h2 h1d_le_hi'⟩
    have hf_lt_ne : ∀ a b, a < b → f a ≠ f b := by
      intro a b hlt heq
      have hp1 := hf_prop a
      have hp2 := hf_prop b
      rw [heq] at hp1
      have h_le : (M + a : ℕ) + 1 ≤ M + b := by omega
      have h1 : 1 / ((M + b : ℕ) : ℝ) ≤ 1 / (((M + a : ℕ) : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h_le)
      have h2 : 1 / (((M + a : ℕ) : ℝ) + 1) < lurothBranch (M + a + 1) (diameter k) := by
        unfold lurothBranch; push_cast
        have hpos_m : 0 < ((M : ℝ) + (a : ℝ) + 1) * (((M : ℝ) + (a : ℝ) + 1) - 1) := by nlinarith
        linarith [mul_pos (inv_pos.mpr hpos_m) hdb.1]
      have hgap := gS.gap_lt (f b)
      linarith [hp1.1, hp2.2.1]
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ heq
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hlt
      · exact absurd heq (hf_lt_ne i₁ i₂ hlt)
      · rfl
      · exact absurd heq.symm (hf_lt_ne i₂ i₁ hlt)
    exact (Set.infinite_range_of_injective hf_inj).mono (by rintro n ⟨i, rfl⟩; exact (hf_prop i).2.2)
  let idx : ℕ → ℕ := Nat.nth isGood
  have hidx_mem : ∀ n, isGood (idx n) := fun n => Nat.nth_mem_of_infinite hgood_inf n
  have hidx_mono : Monotone idx := (Nat.nth_strictMono hgood_inf).monotone
  let r_S : ℝ := diameter k / (1 - diameter k)
  let ℓ_S : ℝ := ((k : ℝ) + diameter k) / (1 - diameter k)
  have hr_S_lt1 : r_S < 1 := by
    dsimp [r_S]
    rw [div_lt_one (by linarith [hdb.2])]
    linarith [hdb.2]
  have hr_S_pos : 0 < r_S := div_pos hdb.1 (by linarith [hdb.2])
  have hgap_props : ∀ n, (gS.gaps (idx n)).2 - (gS.gaps (idx n)).1 < 1 / ((M : ℝ) * ((M : ℝ) - 1)) ∧
      (gS.gaps (idx n)).2 + r_S * ((gS.gaps (idx n)).2 - (gS.gaps (idx n)).1) ≤ hi' := by
    intro n
    set g₁ := (gS.gaps (idx n)).1
    set g₂ := (gS.gaps (idx n)).2
    have hg_lt : g₁ < g₂ := gS.gap_lt (idx n)
    have hg1_mem : g₁ ∈ closure (lowerDigitSet k) := (gS.gap_endpoints (idx n)).1
    have hg2_mem : g₂ ∈ closure (lowerDigitSet k) := (gS.gap_endpoints (idx n)).2
    have hg1_hull := closure_lowerDigitSet_subset_Icc k (by omega) hg1_mem
    have hg2_hull := closure_lowerDigitSet_subset_Icc k (by omega) hg2_mem
    have hg2_le : g₂ ≤ hi' := hidx_mem n
    by_cases hle : g₂ ≤ 1 / (M : ℝ)
    · have hhi_diff : hi' - 1 / (M : ℝ) = diameter k / ((M : ℝ) * ((M : ℝ) - 1)) := by
        dsimp [hi', lurothBranch]
        field_simp [show (M : ℝ) ≠ 0 by linarith, show (M : ℝ) - 1 ≠ 0 by linarith]
        ring
      have hbound_aux : ∀ d : ℕ, M ≤ d → 1 / ((d : ℝ) + 1) < g₂ → g₂ ≤ 1 / (d : ℝ) →
          g₂ - g₁ < 1 / ((M : ℝ) * ((M : ℝ) - 1)) ∧ r_S * (g₂ - g₁) ≤ diameter k / ((M : ℝ) * ((M : ℝ) - 1)) := by
        intro d hd_ge hd_lo hd_hi
        have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 3 ≤ d)
        have hbr_mem : lurothBranch (d + 1) (diameter k) ∈ closure (lowerDigitSet k) :=
          subset_closure (lurothBranch_mem_lower k (d + 1) (by omega) (by omega) (diameter_mem_lowerDigitSet k (by omega)))
        have h1d1_mem : 1 / ((d : ℝ) + 1) ∈ closure (lowerDigitSet k) := by
          simpa using one_div_mem_closure_lower k (d + 1) hk (by omega)
        have hd_prod_ge : (M : ℝ) * ((M : ℝ) - 1) < (d : ℝ) * ((d : ℝ) + 1) := by
          have hMd : (M : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge
          nlinarith
        by_cases hgt_br : lurothBranch (d + 1) (diameter k) < g₂
        · have hg1_ge : lurothBranch (d + 1) (diameter k) ≤ g₁ := by
            by_contra hcon; push_neg at hcon
            exact Set.disjoint_left.mp (gS.gap_disjoint (idx n)) ⟨hcon, hgt_br⟩ hbr_mem
          have hdiff_le : g₂ - g₁ ≤ (1 - diameter k) / ((d : ℝ) * ((d : ℝ) + 1)) := by
            have hd_ne : (d : ℝ) ≠ 0 := by linarith
            have hd1_ne : (d : ℝ) + 1 ≠ 0 := by linarith
            have heq : 1 / (d : ℝ) - lurothBranch (d + 1) (diameter k) =
                (1 - diameter k) / ((d : ℝ) * ((d : ℝ) + 1)) := by
              have hsub : (d : ℝ) + 1 - 1 = (d : ℝ) := by ring
              unfold lurothBranch; push_cast; rw [hsub]; field_simp; ring
            linarith
          have hlt1 : g₂ - g₁ < 1 / ((M : ℝ) * ((M : ℝ) - 1)) := by
            have h1 : (1 - diameter k) / ((d : ℝ) * ((d : ℝ) + 1)) ≤ 1 / ((d : ℝ) * ((d : ℝ) + 1)) :=
              div_le_div_of_nonneg_right (by linarith [hdb.1]) (by positivity)
            have h2 : 1 / ((d : ℝ) * ((d : ℝ) + 1)) < 1 / ((M : ℝ) * ((M : ℝ) - 1)) :=
              one_div_lt_one_div_of_lt (by nlinarith) hd_prod_ge
            linarith
          have hle2 : r_S * (g₂ - g₁) ≤ diameter k / ((M : ℝ) * ((M : ℝ) - 1)) := by
            have h1 : r_S * (g₂ - g₁) ≤ r_S * ((1 - diameter k) / ((d : ℝ) * ((d : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hdiff_le hr_S_pos.le
            have heq : r_S * ((1 - diameter k) / ((d : ℝ) * ((d : ℝ) + 1))) =
                diameter k / ((d : ℝ) * ((d : ℝ) + 1)) := by
              dsimp [r_S]
              have hne : 1 - diameter k ≠ 0 := by linarith [hdb.2]
              field_simp
            have h2 : diameter k / ((d : ℝ) * ((d : ℝ) + 1)) ≤ diameter k / ((M : ℝ) * ((M : ℝ) - 1)) :=
              div_le_div_of_nonneg_left hdb.1.le (by nlinarith) hd_prod_ge.le
            linarith
          exact ⟨hlt1, hle2⟩
        · push_neg at hgt_br
          have hg1_ge : 1 / ((d : ℝ) + 1) ≤ g₁ := by
            by_contra hcon; push_neg at hcon
            exact Set.disjoint_left.mp (gS.gap_disjoint (idx n)) ⟨hcon, hd_lo⟩ h1d1_mem
          have hdiff_le : g₂ - g₁ ≤ diameter k / ((d : ℝ) * ((d : ℝ) + 1)) := by
            have hd_ne : (d : ℝ) ≠ 0 := by linarith
            have hd1_ne : (d : ℝ) + 1 ≠ 0 := by linarith
            have heq : lurothBranch (d + 1) (diameter k) - 1 / ((d : ℝ) + 1) =
                diameter k / ((d : ℝ) * ((d : ℝ) + 1)) := by
              have hsub : (d : ℝ) + 1 - 1 = (d : ℝ) := by ring
              unfold lurothBranch; push_cast; rw [hsub]; field_simp; ring
            linarith
          have hlt1 : g₂ - g₁ < 1 / ((M : ℝ) * ((M : ℝ) - 1)) := by
            have h1 : diameter k / ((d : ℝ) * ((d : ℝ) + 1)) ≤ 1 / ((d : ℝ) * ((d : ℝ) + 1)) :=
              div_le_div_of_nonneg_right (by linarith [hdb.2]) (by positivity)
            have h2 : 1 / ((d : ℝ) * ((d : ℝ) + 1)) < 1 / ((M : ℝ) * ((M : ℝ) - 1)) :=
              one_div_lt_one_div_of_lt (by nlinarith) hd_prod_ge
            linarith
          have hle2 : r_S * (g₂ - g₁) ≤ diameter k / ((M : ℝ) * ((M : ℝ) - 1)) := by
            have h1 : r_S * (g₂ - g₁) ≤ 1 * (g₂ - g₁) := mul_le_mul_of_nonneg_right hr_S_lt1.le (by linarith)
            have h2 : diameter k / ((d : ℝ) * ((d : ℝ) + 1)) ≤ diameter k / ((M : ℝ) * ((M : ℝ) - 1)) :=
              div_le_div_of_nonneg_left hdb.1.le (by nlinarith) hd_prod_ge.le
            linarith
          exact ⟨hlt1, hle2⟩
      have hg2_pos : 0 < g₂ := lt_of_le_of_lt hg1_hull.1 hg_lt
      by_cases heq_M : g₂ = 1 / (M : ℝ)
      · have h1M1 : 1 / ((M : ℝ) + 1) < g₂ := by
          rw [heq_M]
          exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
        have hres := hbound_aux M le_rfl h1M1 heq_M.le
        exact ⟨hres.1, by linarith [hres.2, hhi_diff, heq_M]⟩
      · have hg2_lt : g₂ < 1 / (M : ℝ) := lt_of_le_of_ne hle heq_M
        let d := Nat.floor (1 / g₂)
        have hd_ge : M ≤ d := by
          apply Nat.le_floor
          rw [le_div_iff₀ hg2_pos]
          have h1' : g₂ * (M : ℝ) < 1 := (lt_div_iff₀ (by linarith : (0 : ℝ) < (M : ℝ))).mp hg2_lt
          linarith
        have hd_le : (d : ℝ) ≤ 1 / g₂ := Nat.floor_le (div_nonneg zero_le_one hg2_pos.le)
        have hd_lt : 1 / g₂ < (d : ℝ) + 1 := Nat.lt_floor_add_one (1 / g₂)
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hd_lo : 1 / ((d : ℝ) + 1) < g₂ := by
          rw [div_lt_iff₀ (by linarith)]
          have := (div_lt_iff₀ hg2_pos).mp hd_lt
          linarith
        have hd_hi : g₂ ≤ 1 / (d : ℝ) := by
          rw [le_div_iff₀ hd_pos]
          have := (le_div_iff₀ hg2_pos).mp hd_le
          linarith
        have hres := hbound_aux d hd_ge hd_lo hd_hi
        exact ⟨hres.1, by linarith [hres.2, hhi_diff, hle]⟩
    · push_neg at hle
      have h1M_mem : 1 / (M : ℝ) ∈ closure (lowerDigitSet k) := one_div_mem_closure_lower k M hk hM
      have hg1_ge : 1 / (M : ℝ) ≤ g₁ := by
        by_contra hcon; push_neg at hcon
        exact Set.disjoint_left.mp (gS.gap_disjoint (idx n)) ⟨hcon, hle⟩ h1M_mem
      have hhi_diff : hi' - 1 / (M : ℝ) = diameter k / ((M : ℝ) * ((M : ℝ) - 1)) := by
        dsimp [hi', lurothBranch]
        field_simp [show (M : ℝ) ≠ 0 by linarith, show (M : ℝ) - 1 ≠ 0 by linarith]
        ring
      have hlt1 : g₂ - g₁ < 1 / ((M : ℝ) * ((M : ℝ) - 1)) := by
        have h1 : g₂ - g₁ ≤ diameter k / ((M : ℝ) * ((M : ℝ) - 1)) := by linarith
        have h2 : diameter k / ((M : ℝ) * ((M : ℝ) - 1)) < 1 / ((M : ℝ) * ((M : ℝ) - 1)) :=
          div_lt_div_of_pos_right (by linarith [hdb.2]) (by nlinarith)
        linarith
      let f : ℝ → ℝ := fun z => (M : ℝ) * ((M : ℝ) - 1) * (z - 1 / (M : ℝ))
      have hf_pos : (0 : ℝ) < (M : ℝ) * ((M : ℝ) - 1) := by nlinarith
      let g₁' := f g₁
      let g₂' := f g₂
      have hg1'_mem : g₁' ∈ closure (lowerDigitSet k) := by
        by_cases heq1 : g₁ = 1 / (M : ℝ)
        · have : g₁' = 0 := by dsimp [g₁', f]; rw [heq1]; ring
          rw [this]; exact zero_mem_closure_lower k hk
        · exact closure_lower_rescaled k M hk hM hg1_mem (lt_of_le_of_ne hg1_ge (Ne.symm heq1)) (le_trans hg_lt.le hg2_le)
      have hg2'_mem : g₂' ∈ closure (lowerDigitSet k) :=
        closure_lower_rescaled k M hk hM hg2_mem hle hg2_le
      have hg'_lt : g₁' < g₂' := by dsimp [g₁', g₂', f]; nlinarith
      have hg'_disj : Disjoint (Set.Ioo g₁' g₂') (closure (lowerDigitSet k)) := by
        rw [Set.disjoint_left]
        intro z hz hz_clos
        have hbr_mem : lurothBranch M z ∈ closure (lowerDigitSet k) :=
          lurothWord_maps_closure_lower k (by omega) [M] (fun x hx => by simp at hx; subst hx; exact hM)
            ⟨z, hz_clos, rfl⟩
        have hbr_in : lurothBranch M z ∈ Set.Ioo g₁ g₂ := by
          dsimp [g₁', g₂', f, lurothBranch] at hz ⊢
          have hM_ne : (M : ℝ) ≠ 0 := by linarith
          have hM1_ne : (M : ℝ) - 1 ≠ 0 := by linarith
          have h1 : 1 / (M : ℝ) + ((M : ℝ) * ((M : ℝ) - 1))⁻¹ * f g₁ = g₁ := by dsimp [f]; field_simp; ring
          have h2 : 1 / (M : ℝ) + ((M : ℝ) * ((M : ℝ) - 1))⁻¹ * f g₂ = g₂ := by dsimp [f]; field_simp; ring
          have hinv_pos : 0 < ((M : ℝ) * ((M : ℝ) - 1))⁻¹ := inv_pos.mpr hf_pos
          have ha1 : ((M : ℝ) * ((M : ℝ) - 1))⁻¹ * f g₁ < ((M : ℝ) * ((M : ℝ) - 1))⁻¹ * z :=
            mul_lt_mul_of_pos_left hz.1 hinv_pos
          have ha2 : ((M : ℝ) * ((M : ℝ) - 1))⁻¹ * z < ((M : ℝ) * ((M : ℝ) - 1))⁻¹ * f g₂ :=
            mul_lt_mul_of_pos_left hz.2 hinv_pos
          exact ⟨by linarith only [ha1, h1], by linarith only [ha2, h2]⟩
        exact Set.disjoint_left.mp (gS.gap_disjoint (idx n)) hbr_in hbr_mem
      let z := (g₁' + g₂') / 2
      have hz_in : z ∈ Set.Ioo g₁' g₂' := ⟨by dsimp [z]; linarith only [hg'_lt], by dsimp [z]; linarith only [hg'_lt]⟩
      have hz_not : z ∉ closure (lowerDigitSet k) := Set.disjoint_left.mp hg'_disj hz_in
      have hz_hull : z ∈ Set.Icc gS.lo gS.hi := by
        have h1' := closure_lowerDigitSet_subset_Icc k (by omega) hg1'_mem
        have h2' := closure_lowerDigitSet_subset_Icc k (by omega) hg2'_mem
        rw [hgS_lo, hgS_hi]
        have hz_eq : z = (g₁' + g₂') / 2 := rfl
        exact ⟨by linarith only [h1'.1, hg'_lt, hz_eq], by linarith only [h2'.2, hg'_lt, hz_eq]⟩
      obtain ⟨m', hm'⟩ := gS.cover_compl z hz_hull hz_not
      have hm'_eq1 : (gS.gaps m').1 = g₁' := by
        apply le_antisymm
        · by_contra hcon; push_neg at hcon
          exact Set.disjoint_left.mp hg'_disj ⟨hcon, lt_trans hm'.1 hz_in.2⟩ (gS.gap_endpoints m').1
        · by_contra hcon; push_neg at hcon
          exact Set.disjoint_left.mp (gS.gap_disjoint m') ⟨hcon, lt_trans hz_in.1 hm'.2⟩ hg1'_mem
      have hm'_eq2 : (gS.gaps m').2 = g₂' := by
        apply le_antisymm
        · by_contra hcon; push_neg at hcon
          exact Set.disjoint_left.mp (gS.gap_disjoint m') ⟨lt_trans hm'.1 hz_in.2, hcon⟩ hg2'_mem
        · by_contra hcon; push_neg at hcon
          exact Set.disjoint_left.mp hg'_disj ⟨lt_trans hz_in.1 hm'.2, hcon⟩ (gS.gap_endpoints m').2
      have hr_ge := gS.rBridge_ge m'
      have hr_hull := gS.rBridge_in_hull m'
      rw [hm'_eq1] at hr_ge
      rw [hm'_eq2] at hr_ge hr_hull
      rw [hgS_hi] at hr_hull
      have hscaled : g₂' + r_S * (g₂' - g₁') ≤ diameter k := by
        change g₂' + r_S * (g₂' - g₁') ≤ diameter k
        linarith
      have hback : g₂ + r_S * (g₂ - g₁) ≤ hi' := by
        have heq1 : (M : ℝ) * ((M : ℝ) - 1) * (g₂ + r_S * (g₂ - g₁) - 1 / (M : ℝ)) =
            g₂' + r_S * (g₂' - g₁') := by
          dsimp [g₁', g₂', f]; ring
        have hle_prod : (M : ℝ) * ((M : ℝ) - 1) * (g₂ + r_S * (g₂ - g₁) - 1 / (M : ℝ)) ≤ diameter k := by
          rw [heq1]; exact hscaled
        have hinv := mul_le_mul_of_nonneg_left hle_prod (inv_pos.mpr hf_pos).le
        have hM_ne : (M : ℝ) ≠ 0 := by linarith
        have hM1_ne : (M : ℝ) - 1 ≠ 0 := by linarith
        have heq2 : ((M : ℝ) * ((M : ℝ) - 1))⁻¹ * ((M : ℝ) * ((M : ℝ) - 1) * (g₂ + r_S * (g₂ - g₁) - 1 / (M : ℝ))) =
            g₂ + r_S * (g₂ - g₁) - 1 / (M : ℝ) := by field_simp
        rw [heq2] at hinv
        dsimp [hi', lurothBranch]
        linarith
      exact ⟨hlt1, hback⟩
  refine ⟨{
    lo := 0
    hi := hi'
    lo_mem := ⟨zero_mem_closure_lower k hk, le_rfl, hhi_pos.le⟩
    hi_mem := ⟨hhi_mem, hhi_pos.le, le_rfl⟩
    hull_le := hhi_pos.le
    subset_hull := fun _ hx => hx.2
    gaps := fun n => gS.gaps (idx n)
    gap_lt := fun n => gS.gap_lt (idx n)
    gap_endpoints := fun n => by
      have h1 := (gS.gap_endpoints (idx n)).1
      have h2 := (gS.gap_endpoints (idx n)).2
      have h1_hull := closure_lowerDigitSet_subset_Icc k (by omega) h1
      have hle := hidx_mem n
      have hlt := gS.gap_lt (idx n)
      exact ⟨⟨h1, h1_hull.1, le_trans hlt.le hle⟩, ⟨h2, le_trans h1_hull.1 hlt.le, hle⟩⟩
    gap_disjoint := fun n => by
      rw [Set.disjoint_left]
      intro y hy hy_mem
      exact Set.disjoint_left.mp (gS.gap_disjoint (idx n)) hy hy_mem.1
    cover_compl := fun y hy hy_not => by
      have hy_notS : y ∉ closure (lowerDigitSet k) := fun hyS => hy_not ⟨hyS, hy⟩
      have hy_hull : y ∈ Set.Icc gS.lo gS.hi := by
        rw [hgS_lo, hgS_hi]
        exact ⟨hy.1, le_trans hy.2 hhi_le_diam⟩
      obtain ⟨m, hm⟩ := gS.cover_compl y hy_hull hy_notS
      have hm_good : isGood m := by
        by_contra hcon; dsimp [isGood] at hcon; push_neg at hcon
        have hlt1 : (gS.gaps m).1 < hi' := lt_of_lt_of_le hm.1 hy.2
        exact Set.disjoint_left.mp (gS.gap_disjoint m) ⟨hlt1, hcon⟩ hhi_mem
      exact ⟨Nat.count isGood m, by simpa [idx, Nat.nth_count hm_good] using hm⟩
    lBridge := fun n => gS.lBridge (idx n)
    rBridge := fun n => r_S * ((gS.gaps (idx n)).2 - (gS.gaps (idx n)).1)
    lBridge_ge := fun n => gS.lBridge_ge (idx n)
    rBridge_ge := fun _ => le_rfl
    lBridge_in_hull := fun n => by
      have h := gS.lBridge_in_hull (idx n)
      rwa [hgS_lo] at h
    rBridge_in_hull := fun n => (hgap_props n).2
    lBridge_avoid_earlier := fun n m hmn => gS.lBridge_avoid_earlier (idx n) (idx m) (hidx_mono hmn)
    rBridge_avoid_earlier := fun n m hmn => by
      have h1 := gS.rBridge_avoid_earlier (idx n) (idx m) (hidx_mono hmn)
      have h2 := gS.rBridge_ge (idx n)
      rw [Set.disjoint_left] at h1 ⊢
      intro y hy hy_br
      exact h1 hy ⟨hy_br.1, le_trans hy_br.2 (by linarith)⟩
  }, rfl, rfl, fun n => (hgap_props n).1⟩

private lemma not_countable_closure_of_left_accum (P : Set ℝ)
    (hP_ne : P.Nonempty)
    (hP_left : ∀ a ∈ P, ∀ ε > 0, ∃ a' ∈ P, a - ε < a' ∧ a' < a) :
    ¬ (closure P).Countable := by
  intro hcount
  rw [Set.countable_iff_exists_subset_range] at hcount
  obtain ⟨f, hf⟩ := hcount
  obtain ⟨a₀, ha₀⟩ := hP_ne
  have hstep : ∀ (n : ℕ) (a r : ℝ), a ∈ P → 0 < r →
      ∃ a' r', a' ∈ P ∧ 0 < r' ∧ r' ≤ r / 6 ∧
        a - r ≤ a' - r' ∧ a' + r' ≤ a + r ∧ f n ∉ Set.Icc (a' - r') (a' + r') := by
    intro n a r ha hr
    obtain ⟨a₁, ha₁, ha₁_gt, ha₁_lt⟩ := hP_left a ha (r / 3) (by linarith only [hr])
    by_cases hne : a₁ = f n
    · obtain ⟨a₂, ha₂, ha₂_gt, ha₂_lt⟩ := hP_left a₁ ha₁ (r / 6) (by linarith only [hr])
      refine ⟨a₂, min (r / 12) ((a₁ - a₂) / 2), ha₂,
        lt_min (by linarith only [hr]) (by linarith only [ha₂_lt]),
        (min_le_left _ _).trans (by linarith only [hr]),
        by linarith only [hr, ha₁_gt, ha₂_gt, min_le_left (r / 12) ((a₁ - a₂) / 2)],
        by linarith only [hr, ha₁_lt, ha₂_lt, min_le_right (r / 12) ((a₁ - a₂) / 2)], ?_⟩
      rintro ⟨_, hhi⟩
      linarith only [hne, ha₂_lt, hhi, min_le_right (r / 12) ((a₁ - a₂) / 2)]
    · refine ⟨a₁, min (r / 6) (|a₁ - f n| / 2), ha₁,
        lt_min (by linarith only [hr]) (div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) two_pos),
        min_le_left _ _,
        by linarith only [hr, ha₁_gt, min_le_left (r / 6) (|a₁ - f n| / 2)],
        by linarith only [hr, ha₁_lt, min_le_left (r / 6) (|a₁ - f n| / 2)], ?_⟩
      rintro ⟨hlo, hhi⟩
      have habs : |a₁ - f n| ≤ min (r / 6) (|a₁ - f n| / 2) :=
        abs_sub_le_iff.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
      have hle := habs.trans (min_le_right _ _)
      have hpos : 0 < |a₁ - f n| := abs_pos.mpr (sub_ne_zero.mpr hne)
      linarith only [hle, hpos]
  let next : ℕ → {p : ℝ × ℝ // p.1 ∈ P ∧ 0 < p.2} → {p : ℝ × ℝ // p.1 ∈ P ∧ 0 < p.2} :=
    fun n p =>
      ⟨⟨(hstep n p.1.1 p.1.2 p.2.1 p.2.2).choose, (hstep n p.1.1 p.1.2 p.2.1 p.2.2).choose_spec.choose⟩,
       (hstep n p.1.1 p.1.2 p.2.1 p.2.2).choose_spec.choose_spec.1,
       (hstep n p.1.1 p.1.2 p.2.1 p.2.2).choose_spec.choose_spec.2.1⟩
  let seq : ℕ → {p : ℝ × ℝ // p.1 ∈ P ∧ 0 < p.2} := Nat.rec ⟨⟨a₀, 1⟩, ha₀, one_pos⟩ next
  let a : ℕ → ℝ := fun n => (seq n).1.1
  let r : ℕ → ℝ := fun n => (seq n).1.2
  have ha_mem : ∀ n, a n ∈ P := fun n => (seq n).2.1
  have hr_pos : ∀ n, 0 < r n := fun n => (seq n).2.2
  have hr_step : ∀ n, r (n + 1) ≤ r n / 6 := fun n =>
    (hstep n (a n) (r n) (ha_mem n) (hr_pos n)).choose_spec.choose_spec.2.2.1
  have hlo_step : ∀ n, a n - r n ≤ a (n + 1) - r (n + 1) := fun n =>
    (hstep n (a n) (r n) (ha_mem n) (hr_pos n)).choose_spec.choose_spec.2.2.2.1
  have hhi_step : ∀ n, a (n + 1) + r (n + 1) ≤ a n + r n := fun n =>
    (hstep n (a n) (r n) (ha_mem n) (hr_pos n)).choose_spec.choose_spec.2.2.2.2.1
  have hf_out : ∀ n, f n ∉ Set.Icc (a (n + 1) - r (n + 1)) (a (n + 1) + r (n + 1)) := fun n =>
    (hstep n (a n) (r n) (ha_mem n) (hr_pos n)).choose_spec.choose_spec.2.2.2.2.2
  have hK_sub : ∀ m n, m ≤ n → Set.Icc (a n - r n) (a n + r n) ⊆ Set.Icc (a m - r m) (a m + r m) := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih =>
      intro z hz
      exact ih ⟨le_trans (hlo_step k) hz.1, le_trans hz.2 (hhi_step k)⟩
  have ha_in_K0 : ∀ n, a n ∈ Set.Icc (a 0 - r 0) (a 0 + r 0) := fun n =>
    hK_sub 0 n (Nat.zero_le n) ⟨by linarith only [hr_pos n], by linarith only [hr_pos n]⟩
  obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq ha_in_K0
  have hy_in_K : ∀ m, y ∈ Set.Icc (a m - r m) (a m + r m) := by
    intro m
    have hev : ∀ᶠ j in Filter.atTop, a (φ j) ∈ Set.Icc (a m - r m) (a m + r m) := by
      filter_upwards [hφ_mono.tendsto_atTop (Filter.eventually_ge_atTop m)] with j hj
      exact hK_sub m (φ j) hj ⟨by linarith only [hr_pos (φ j)], by linarith only [hr_pos (φ j)]⟩
    exact isClosed_Icc.mem_of_tendsto hφ_lim hev
  have hr_bound : ∀ n, r n ≤ (1 / 6 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [r, seq]
    | succ n ih =>
      calc r (n + 1) ≤ r n / 6 := hr_step n
        _ ≤ (1 / 6 : ℝ) ^ n / 6 := by linarith only [ih]
        _ = (1 / 6 : ℝ) ^ (n + 1) := by ring
  have hy_clos : y ∈ closure P := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hpow : Filter.Tendsto (fun n : ℕ => (1 / 6 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hev : ∀ᶠ n : ℕ in Filter.atTop, (1 / 6 : ℝ) ^ n < ε := hpow (Iio_mem_nhds hε)
    obtain ⟨n, hn⟩ := hev.exists
    refine ⟨a n, ha_mem n, ?_⟩
    have hyK := hy_in_K n
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hyK.1, hr_bound n, hn], by linarith only [hyK.2, hr_bound n, hn]⟩
  obtain ⟨n, hn⟩ := hf hy_clos
  exact hf_out n (hn ▸ hy_in_K (n + 1))

set_option maxHeartbeats 2000000 in
theorem solution
    (k : ℕ) (hk : 3 ≤ k)
    (hA : IsCompact (upperDigitSet k))
    (hS : IsCompact (closure (lowerDigitSet k)))
    (hclos : setSum (upperDigitSet k) (closure (lowerDigitSet k)) = Set.Icc (diameter k) (1 + diameter k))
    (hiso : ∀ e ∈ closure (lowerDigitSet k), e ∉ lowerDigitSet k → ∃ δ > 0, ∀ y ∈ closure (lowerDigitSet k), e - δ < y → e ≤ y) :
    Set.Ioc (diameter k) (1 + diameter k) ⊆ setSum (upperDigitSet k) (lowerDigitSet k) := by
  intro x hx
  by_cases hx_top : x = 1 + diameter k
  · rw [hx_top]
    exact ⟨1, one_mem_upperDigitSet k (by omega), diameter k, diameter_mem_lowerDigitSet k (by omega), rfl⟩
  have hx_ioo : x ∈ Set.Ioo (diameter k) (1 + diameter k) :=
    ⟨hx.1, lt_of_le_of_ne hx.2 hx_top⟩
  by_contra hxnot
  let A := upperDigitSet k
  let S := closure (lowerDigitSet k)
  let L := lowerDigitSet k
  let J : Set ℝ := {a ∈ A | x - a ∈ S}
  let P : Set ℝ := {a ∈ J | ∀ ε > 0, ∃ a' ∈ A, a - ε < a' ∧ a' < a}
  have h_extract : ∀ (C D : Set ℝ), IsCompact C → IsCompact D → C ⊆ A → D ⊆ S →
      (∃ η > 0, Set.Ioo (x - η) x ⊆ setSum C D) → ∃ a ∈ C, a ∈ P := by
    intro C D hC_comp hD_comp hCA hDS ⟨η, hη, hIoo⟩
    let y : ℕ → ℝ := fun m => x - η / ((m : ℝ) + 2)
    have hy_mem : ∀ m, y m ∈ setSum C D := fun m => hIoo ⟨by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hdiv : η / ((m : ℝ) + 2) < η := div_lt_self hη (by linarith)
      dsimp [y]; linarith, by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hdiv : 0 < η / ((m : ℝ) + 2) := div_pos hη hm_pos
      dsimp [y]; linarith⟩
    choose a_seq ha_mem s_seq hs_mem hsum_eq using hy_mem
    have hpair_mem : ∀ m, (a_seq m, s_seq m) ∈ C ×ˢ D := fun m => ⟨ha_mem m, hs_mem m⟩
    obtain ⟨⟨a₀, s₀⟩, hCD₀, φ, hφ_mono, hφ_lim⟩ :=
      (hC_comp.prod hD_comp).tendsto_subseq hpair_mem
    have ha_lim : Filter.Tendsto (fun m => a_seq (φ m)) Filter.atTop (nhds a₀) :=
      continuous_fst.continuousAt.tendsto.comp hφ_lim
    have hs_lim : Filter.Tendsto (fun m => s_seq (φ m)) Filter.atTop (nhds s₀) :=
      continuous_snd.continuousAt.tendsto.comp hφ_lim
    have hy_lim : Filter.Tendsto (fun m => y (φ m)) Filter.atTop (nhds x) := by
      have hdiv_lim : Filter.Tendsto (fun m : ℕ => η / ((φ m : ℝ) + 2)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun m : ℕ => (φ m : ℝ) + 2) Filter.atTop Filter.atTop := by
          refine Filter.tendsto_atTop_add_const_right _ 2 ?_
          exact tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
        simpa using tendsto_const_nhds.div_atTop h1
      simpa using tendsto_const_nhds.sub hdiv_lim
    have hsum_lim : Filter.Tendsto (fun m => a_seq (φ m) + s_seq (φ m)) Filter.atTop (nhds (a₀ + s₀)) :=
      ha_lim.add hs_lim
    have hsum_eq' : (fun m => a_seq (φ m) + s_seq (φ m)) = (fun m => y (φ m)) := by
      ext m; exact (hsum_eq (φ m)).symm
    rw [hsum_eq'] at hsum_lim
    have heq_x : a₀ + s₀ = x := tendsto_nhds_unique hsum_lim hy_lim
    have hs₀_eq : s₀ = x - a₀ := by linarith
    have hs₀_S : s₀ ∈ S := hDS hCD₀.2
    have ha₀_A : a₀ ∈ A := hCA hCD₀.1
    have hs₀_notL : s₀ ∉ L := fun hs₀L => hxnot ⟨a₀, ha₀_A, s₀, hs₀L, heq_x.symm⟩
    obtain ⟨δ, hδ, hδ_prop⟩ := hiso s₀ hs₀_S hs₀_notL
    have hs_ev : ∀ᶠ m in Filter.atTop, s₀ - δ < s_seq (φ m) :=
      hs_lim (Ioi_mem_nhds (by linarith))
    have ha_lt_ev : ∀ᶠ m in Filter.atTop, a_seq (φ m) < a₀ := by
      filter_upwards [hs_ev] with m hm
      have hs_le : s₀ ≤ s_seq (φ m) := hδ_prop (s_seq (φ m)) (hDS (hs_mem (φ m))) hm
      have h_eq : a_seq (φ m) + s_seq (φ m) = x - η / ((φ m : ℝ) + 2) := (hsum_eq (φ m)).symm
      have hpos : 0 < η / ((φ m : ℝ) + 2) := div_pos hη (by positivity)
      linarith
    refine ⟨a₀, hCD₀.1, ⟨ha₀_A, hs₀_eq ▸ hs₀_S⟩, ?_⟩
    intro ε hε
    have ha_near : ∀ᶠ m in Filter.atTop, a₀ - ε < a_seq (φ m) :=
      ha_lim (Ioi_mem_nhds (by linarith))
    obtain ⟨m, hm1, hm2⟩ := (ha_near.and ha_lt_ev).exists
    exact ⟨a_seq (φ m), hCA (ha_mem (φ m)), hm1, hm2⟩
  have hP_ne : P.Nonempty := by
    have hη : 0 < x - diameter k := sub_pos.mpr hx_ioo.1
    have hIoo : Set.Ioo (x - (x - diameter k)) x ⊆ setSum A S := by
      rw [hclos]
      intro z hz
      exact ⟨by linarith [hz.1], by linarith [hz.2, hx_ioo.2]⟩
    obtain ⟨a, _, haP⟩ := h_extract A S hA hS Set.Subset.rfl Set.Subset.rfl ⟨x - diameter k, hη, hIoo⟩
    exact ⟨a, haP⟩
  have hP_left : ∀ a ∈ P, ∀ ε > 0, ∃ a' ∈ P, a - ε < a' ∧ a' < a := by
    intro a haP ε hε
    rcases haP with ⟨⟨haA, haS⟩, ha_left⟩
    rcases haA with ⟨seq, hseq, rfl⟩
    have hseq2 : ∀ i, 2 ≤ seq i := fun i => (hseq i).1
    have hdb := diam_bounds k hk
    have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hinf_lt : ∀ N, ∃ n ≥ N, seq n < k := by
      intro N
      by_contra hcon
      push_neg at hcon
      have hge_k : ∀ n ≥ N, seq n = k := fun n hn => le_antisymm (hseq n).2 (hcon n hn)
      by_cases hall : ∀ i, seq i = k
      · have heq : lurothValue seq = diameter k := by
          have : seq = fun _ => k := funext hall
          rw [this, const_m_lurothValue k (by omega)]
        obtain ⟨a', ha'A, _, ha'_lt⟩ := ha_left 1 one_pos
        have ha'_ge := (upperDigitSet_subset_Icc k (by omega) ha'A).1
        linarith
      · push_neg at hall
        have hex_lt : ∃ j < N, seq j < k := by
          obtain ⟨i, hi⟩ := hall
          by_cases hiN : i < N
          · exact ⟨i, hiN, lt_of_le_of_ne (hseq i).2 hi⟩
          · exact absurd (hge_k i (not_lt.mp hiN)) hi
        let S_lt := (Finset.range N).filter (fun i => seq i < k)
        have hS_ne : S_lt.Nonempty := by
          obtain ⟨i, hiN, hik⟩ := hex_lt
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiN, hik⟩⟩
        let j := S_lt.max' hS_ne
        have hj_mem := Finset.max'_mem S_lt hS_ne
        have hj_ltN : j < N := (Finset.mem_filter.mp hj_mem).1 |> Finset.mem_range.mp
        have hj_after : ∀ i, j < i → seq i = k := by
          intro i hi
          by_cases hiN : i < N
          · by_contra hne
            have hi_mem : i ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiN, lt_of_le_of_ne (hseq i).2 hne⟩
            have := Finset.le_max' S_lt i hi_mem
            omega
          · exact hge_k i (not_lt.mp hiN)
        let w_j := List.ofFn (fun i : Fin j => seq i)
        have hwj_pos : 0 < wordScale w_j :=
          (wordScale_pos_and_le w_j (fun d hd => by
            rw [List.mem_ofFn] at hd; rcases hd with ⟨i, rfl⟩; exact hseq2 i)).1
        let δ₀ := wordScale w_j * (((k : ℝ) * ((k : ℝ) - 1))⁻¹ * diameter k)
        have hδ₀_pos : 0 < δ₀ := mul_pos hwj_pos (mul_pos (inv_pos.mpr (by nlinarith)) hdb.1)
        obtain ⟨a', ha'A, ha'_gt, ha'_lt⟩ := ha_left δ₀ hδ₀_pos
        rcases ha'A with ⟨seq', hseq', rfl⟩
        have hseq'2 : ∀ i, 2 ≤ seq' i := fun i => (hseq' i).1
        have hdiff_ex : ∃ i, seq' i ≠ seq i := by
          by_contra hcon
          push_neg at hcon
          have : seq' = seq := funext hcon
          subst this; exact lt_irrefl _ ha'_lt
        let i₀ := Nat.find hdiff_ex
        have hi₀_ne : seq' i₀ ≠ seq i₀ := Nat.find_spec hdiff_ex
        have hi₀_eq : ∀ i < i₀, seq' i = seq i := fun i hi => by
          by_contra hne; exact Nat.find_min hdiff_ex hi hne
        have hi₀_gt : seq i₀ < seq' i₀ := by
          by_contra hcon; push_neg at hcon
          have hlt_d : seq' i₀ < seq i₀ := lt_of_le_of_ne hcon hi₀_ne
          have hp_eq : List.ofFn (fun i : Fin i₀ => seq' i) = List.ofFn (fun i : Fin i₀ => seq i) :=
            List.ofFn_inj.mpr (funext fun i => hi₀_eq i i.isLt)
          rw [lurothValue_split i₀ seq' hseq'2, lurothValue_split i₀ seq hseq2, hp_eq,
              lurothValue_succ _ (fun i => hseq'2 (i₀ + i)), lurothValue_succ _ (fun i => hseq2 (i₀ + i))] at ha'_lt
          simp only [add_zero] at ha'_lt
          have hsc_pos := (wordScale_pos_and_le (List.ofFn (fun i : Fin i₀ => seq i)) (fun d hd => by
            rw [List.mem_ofFn] at hd; rcases hd with ⟨i, rfl⟩; exact hseq2 i)).1
          rw [lurothWord_affine _ (lurothBranch (seq' i₀) _), lurothWord_affine _ (lurothBranch (seq i₀) _)] at ha'_lt
          have ht1 := upperDigitSet_subset_Icc k (by omega) ⟨fun i => seq (i₀ + (i + 1)), fun i => hseq _, rfl⟩
          have ht2 := upperDigitSet_subset_Icc k (by omega) ⟨fun i => seq' (i₀ + (i + 1)), fun i => hseq' _, rfl⟩
          have hd1 : (seq' i₀ : ℝ) + 1 ≤ (seq i₀ : ℝ) := by exact_mod_cast hlt_d
          have hs'_ge2 : (2 : ℝ) ≤ (seq' i₀ : ℝ) := by exact_mod_cast hseq'2 i₀
          have hs'_pos : (0 : ℝ) < (seq' i₀ : ℝ) := by linarith
          have hbr_lt : lurothBranch (seq i₀) (lurothValue (fun i => seq (i₀ + (i + 1)))) <
              lurothBranch (seq' i₀) (lurothValue (fun i => seq' (i₀ + (i + 1)))) := by
            unfold lurothBranch
            have h1 : 1 / (seq i₀ : ℝ) + ((seq i₀ : ℝ) * ((seq i₀ : ℝ) - 1))⁻¹ * 1 ≤ 1 / ((seq' i₀ : ℝ) + 1) +
                (((seq' i₀ : ℝ) + 1) * ((seq' i₀ : ℝ) + 1 - 1))⁻¹ * 1 := by
              have h_inv : 1 / (seq i₀ : ℝ) ≤ 1 / ((seq' i₀ : ℝ) + 1) :=
                one_div_le_one_div_of_le (by linarith) hd1
              have h_mul : ((seq i₀ : ℝ) * ((seq i₀ : ℝ) - 1))⁻¹ ≤ (((seq' i₀ : ℝ) + 1) * ((seq' i₀ : ℝ) + 1 - 1))⁻¹ :=
                inv_anti₀ (by nlinarith) (mul_le_mul hd1 (by linarith) (by linarith) (by linarith))
              linarith
            have h2 : 1 / ((seq' i₀ : ℝ) + 1) + (((seq' i₀ : ℝ) + 1) * ((seq' i₀ : ℝ) + 1 - 1))⁻¹ * 1 =
                1 / (seq' i₀ : ℝ) := by
              have hne1 : (seq' i₀ : ℝ) ≠ 0 := hs'_pos.ne'
              have hne2 : (seq' i₀ : ℝ) + 1 ≠ 0 := by linarith
              have hsub : (seq' i₀ : ℝ) + 1 - 1 = (seq' i₀ : ℝ) := by ring
              rw [hsub]; field_simp
            have h3 : ((seq i₀ : ℝ) * ((seq i₀ : ℝ) - 1))⁻¹ * lurothValue (fun i => seq (i₀ + (i + 1))) ≤
                ((seq i₀ : ℝ) * ((seq i₀ : ℝ) - 1))⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left ht1.2 (inv_nonneg.mpr (by nlinarith))
            have h4 : 0 < ((seq' i₀ : ℝ) * ((seq' i₀ : ℝ) - 1))⁻¹ * lurothValue (fun i => seq' (i₀ + (i + 1))) :=
              mul_pos (inv_pos.mpr (by nlinarith)) (lt_of_lt_of_le hdb.1 ht2.1)
            linarith
          have hmul := mul_lt_mul_of_pos_left hbr_lt hsc_pos
          linarith
        have hi₀_le_j : i₀ ≤ j := by
          by_contra hgt; push_neg at hgt
          have heq_k := hj_after i₀ hgt
          have hle_k := (hseq' i₀).2
          exact absurd hi₀_gt (not_lt.mpr (le_trans hle_k heq_k.ge))
        have hgap_i₀ : lurothValue seq' ≤ lurothValue seq -
            wordScale (List.ofFn (fun i : Fin i₀ => seq i)) * (((seq i₀ : ℝ) * ((seq i₀ : ℝ) - 1))⁻¹ * diameter k) := by
          have hp_eq : List.ofFn (fun i : Fin i₀ => seq' i) = List.ofFn (fun i : Fin i₀ => seq i) :=
            List.ofFn_inj.mpr (funext fun i => hi₀_eq i i.isLt)
          rw [lurothValue_split i₀ seq' hseq'2, lurothValue_split i₀ seq hseq2, hp_eq,
              lurothValue_succ _ (fun i => hseq'2 (i₀ + i)), lurothValue_succ _ (fun i => hseq2 (i₀ + i))]
          simp only [add_zero]
          have hsc_pos := (wordScale_pos_and_le (List.ofFn (fun i : Fin i₀ => seq i)) (fun d hd => by
            rw [List.mem_ofFn] at hd; rcases hd with ⟨i, rfl⟩; exact hseq2 i)).1
          rw [lurothWord_affine _ (lurothBranch (seq' i₀) _), lurothWord_affine _ (lurothBranch (seq i₀) _)]
          have ht1 := upperDigitSet_subset_Icc k (by omega) ⟨fun i => seq (i₀ + (i + 1)), fun i => hseq _, rfl⟩
          have ht2 := upperDigitSet_subset_Icc k (by omega) ⟨fun i => seq' (i₀ + (i + 1)), fun i => hseq' _, rfl⟩
          have hd1 : (seq i₀ : ℝ) + 1 ≤ (seq' i₀ : ℝ) := by exact_mod_cast hi₀_gt
          have hs_ge2 : (2 : ℝ) ≤ (seq i₀ : ℝ) := by exact_mod_cast hseq2 i₀
          have hs_pos : (0 : ℝ) < (seq i₀ : ℝ) := by linarith
          have hbr_le : lurothBranch (seq' i₀) (lurothValue (fun i => seq' (i₀ + (i + 1)))) ≤ 1 / (seq i₀ : ℝ) := by
            unfold lurothBranch
            have h1 : 1 / (seq' i₀ : ℝ) ≤ 1 / ((seq i₀ : ℝ) + 1) :=
              one_div_le_one_div_of_le (by linarith) hd1
            have h2 : ((seq' i₀ : ℝ) * ((seq' i₀ : ℝ) - 1))⁻¹ * lurothValue (fun i => seq' (i₀ + (i + 1))) ≤
                (((seq i₀ : ℝ) + 1) * ((seq i₀ : ℝ) + 1 - 1))⁻¹ * 1 := by
              apply mul_le_mul _ ht2.2 (lt_of_lt_of_le hdb.1 ht2.1).le (inv_nonneg.mpr (by nlinarith))
              exact inv_anti₀ (by nlinarith) (mul_le_mul hd1 (by linarith) (by linarith) (by linarith))
            have h3 : 1 / ((seq i₀ : ℝ) + 1) + (((seq i₀ : ℝ) + 1) * ((seq i₀ : ℝ) + 1 - 1))⁻¹ * 1 =
                1 / (seq i₀ : ℝ) := by
              have hne1 : (seq i₀ : ℝ) ≠ 0 := hs_pos.ne'
              have hne2 : (seq i₀ : ℝ) + 1 ≠ 0 := by linarith
              have hsub : (seq i₀ : ℝ) + 1 - 1 = (seq i₀ : ℝ) := by ring
              rw [hsub]; field_simp
            linarith
          have hbr_ge : 1 / (seq i₀ : ℝ) + ((seq i₀ : ℝ) * ((seq i₀ : ℝ) - 1))⁻¹ * diameter k ≤
              lurothBranch (seq i₀) (lurothValue (fun i => seq (i₀ + (i + 1)))) := by
            unfold lurothBranch
            have := mul_le_mul_of_nonneg_left ht1.1 (inv_nonneg.mpr (by nlinarith : 0 ≤ (seq i₀ : ℝ) * ((seq i₀ : ℝ) - 1)))
            linarith
          have h1 := mul_le_mul_of_nonneg_left hbr_le hsc_pos.le
          have h2 := mul_le_mul_of_nonneg_left hbr_ge hsc_pos.le
          linarith
        have hsc_ge := wordScale_prefix_ge seq hseq2 hi₀_le_j
        have hinv_ge : ((k : ℝ) * ((k : ℝ) - 1))⁻¹ ≤ ((seq i₀ : ℝ) * ((seq i₀ : ℝ) - 1))⁻¹ := by
          have hs_le_k : (seq i₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hseq i₀).2
          have hs_ge2 : (2 : ℝ) ≤ (seq i₀ : ℝ) := by exact_mod_cast hseq2 i₀
          exact inv_anti₀ (by nlinarith) (mul_le_mul hs_le_k (by linarith) (by linarith) (by linarith))
        have hδ_le : δ₀ ≤ wordScale (List.ofFn (fun i : Fin i₀ => seq i)) *
            (((seq i₀ : ℝ) * ((seq i₀ : ℝ) - 1))⁻¹ * diameter k) := by
          dsimp [δ₀]
          exact mul_le_mul hsc_ge (mul_le_mul_of_nonneg_right hinv_ge hdb.1.le)
            (mul_pos (inv_pos.mpr (by nlinarith)) hdb.1).le
            ((wordScale_pos_and_le _ (fun d hd => by
              rw [List.mem_ofFn] at hd; rcases hd with ⟨i, rfl⟩; exact hseq2 i)).1.le)
        linarith
    -- Now get prefix w_S for e_* = x - lurothValue seq
    have he_notL : x - lurothValue seq ∉ L := fun hL =>
      hxnot ⟨lurothValue seq, ⟨seq, hseq, rfl⟩, x - lurothValue seq, hL, by ring⟩
    obtain ⟨w_S, hw_S, he_eq⟩ : ∃ w, (∀ d ∈ w, k ≤ d) ∧ x - lurothValue seq = lurothWord w 0 := by
      rcases closure_lowerDigitSet_mem_or_prefix k hk (x - lurothValue seq) haS with hL | hpref
      · exact absurd hL he_notL
      · exact hpref
    have hw_S2 : ∀ d ∈ w_S, 2 ≤ d := fun d hd => le_trans (by omega) (hw_S d hd)
    have hs_S_pos : 0 < wordScale w_S := (wordScale_pos_and_le w_S hw_S2).1
    let s_S := wordScale w_S
    let B := min ε (min (s_S / (k : ℝ)) ((2 / 3) * s_S * (1 - diameter k) / ((k : ℝ) * ((k : ℝ) - 1))))
    have hB_pos : 0 < B := lt_min hε (lt_min (div_pos hs_S_pos (by linarith))
      (div_pos (mul_pos (mul_pos (by norm_num) hs_S_pos) (by linarith [hdb.2])) (by nlinarith)))
    have hpow_lim : Filter.Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := (Filter.eventually_atTop.mp (hpow_lim (Iio_mem_nhds hB_pos)))
    obtain ⟨n, hn_ge, hn_lt⟩ := hinf_lt N
    let v := List.ofFn (fun i : Fin n => seq i)
    let w_A := v ++ [seq n + 1]
    have hv_len : v.length = n := List.length_ofFn
    have hv_digits : ∀ d ∈ v, 2 ≤ d ∧ d ≤ k := fun d hd => by
      rw [List.mem_ofFn] at hd; rcases hd with ⟨i, rfl⟩; exact hseq i
    have hwA_digits : ∀ d ∈ w_A, 2 ≤ d ∧ d ≤ k := fun d hd => by
      rw [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact hv_digits d hd
      · exact ⟨by have := hseq2 n; omega, by omega⟩
    have hu_n_pos : 0 < wordScale v := (wordScale_pos_and_le v (fun d hd => (hv_digits d hd).1)).1
    have hu_n_le : wordScale v ≤ ((2 : ℝ)⁻¹) ^ n := by
      simpa [hv_len] using (wordScale_pos_and_le v (fun d hd => (hv_digits d hd).1)).2
    have hu_n_lt_B : wordScale v < B :=
      lt_of_le_of_lt hu_n_le (lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn_ge) (hN N le_rfl))
    let u_n := wordScale v
    let M := Nat.floor (s_S / u_n) + 1
    have hM_gt : s_S / u_n < (M : ℝ) := by
      push_cast [M]; exact Nat.lt_floor_add_one (s_S / u_n)
    have hM_le : (M : ℝ) ≤ s_S / u_n + 1 := by
      push_cast [M]; linarith [Nat.floor_le (div_pos hs_S_pos hu_n_pos).le]
    have hu_lt_sk : u_n < s_S / (k : ℝ) := lt_of_lt_of_le hu_n_lt_B (le_trans (min_le_right _ _) (min_le_left _ _))
    have hsk_lt : (k : ℝ) < s_S / u_n := (lt_div_iff₀ hu_n_pos).mpr (by linarith [(lt_div_iff₀ (by linarith : (0 : ℝ) < (k : ℝ))).mp hu_lt_sk])
    have hM_ge_k : k ≤ M := by
      have : (k : ℝ) < (M : ℝ) := lt_trans hsk_lt hM_gt
      exact_mod_cast this.le
    have hM_real : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 3 ≤ M)
    have hM_lt_2 : (M : ℝ) < 2 * (s_S / u_n) := by linarith
    have hMu_lt : (M : ℝ) * u_n < 2 * s_S := by
      have h1 : (M : ℝ) < (2 * s_S) / u_n := by linarith [show 2 * (s_S / u_n) = (2 * s_S) / u_n by ring]
      exact (lt_div_iff₀ hu_n_pos).mp h1
    -- Construct C and D
    let S_M := S ∩ Set.Icc 0 (lurothBranch M (diameter k))
    have hwA_pos : 0 < wordScale w_A := (wordScale_pos_and_le w_A (fun d hd => (hwA_digits d hd).1)).1
    let C := (fun t => lurothWord w_A 0 + wordScale w_A * t) '' A
    let D := (fun t => lurothWord w_S 0 + wordScale w_S * t) '' S_M
    have hC_eq_word : C = lurothWord w_A '' A := by
      have hf : (fun t => lurothWord w_A 0 + wordScale w_A * t) = lurothWord w_A :=
        funext fun t => (lurothWord_affine w_A t).symm
      dsimp [C]; rw [hf]
    have hD_eq_word : D = lurothWord w_S '' S_M := by
      have hf : (fun t => lurothWord w_S 0 + wordScale w_S * t) = lurothWord w_S :=
        funext fun t => (lurothWord_affine w_S t).symm
      dsimp [D]; rw [hf]
    have hC_sub_A : C ⊆ A := hC_eq_word ▸ lurothWord_maps_upper k w_A hwA_digits
    have hD_sub_S : D ⊆ S := hD_eq_word ▸
      ((Set.image_mono Set.inter_subset_left).trans (lurothWord_maps_closure_lower k (by omega) w_S hw_S))
    have hC_comp : IsCompact C := hA.image (continuous_const.add (continuous_const.mul continuous_id))
    have hD_comp : IsCompact D := (hS.inter_right isClosed_Icc).image (continuous_const.add (continuous_const.mul continuous_id))
    -- GapPresentations for C and D
    obtain ⟨gA, hgA_lo, hgA_hi, hgA_gap⟩ := upperDigitSet_gapPresentation k hk
    obtain ⟨gSM, hgSM_lo, hgSM_hi, hgSM_gap⟩ := gapPresentation_lower_trunc k M hk hM_ge_k
    let gC := gapPresentationAffine gA (lurothWord w_A 0) (wordScale w_A) hwA_pos
    let gD := gapPresentationAffine gSM (lurothWord w_S 0) (wordScale w_S) hs_S_pos
    -- Endpoints and diameters of C and D
    have hC_lo : gC.lo = lurothWord w_A (diameter k) := by
      dsimp [gC, gapPresentationAffine]; rw [hgA_lo, ← lurothWord_affine]
    have hC_hi : gC.hi = lurothWord w_A 1 := by
      dsimp [gC, gapPresentationAffine]; rw [hgA_hi, ← lurothWord_affine]
    have hD_lo : gD.lo = lurothWord w_S 0 := by
      dsimp [gD, gapPresentationAffine]; rw [hgSM_lo]; ring
    have hD_hi : gD.hi = lurothWord w_S (lurothBranch M (diameter k)) := by
      dsimp [gD, gapPresentationAffine]; rw [hgSM_hi, ← lurothWord_affine]
    have hC_hi_eq : gC.hi = lurothWord v (1 / (seq n : ℝ)) := by
      rw [hC_hi, lurothWord_append_singleton]
      congr 1
      unfold lurothBranch; push_cast
      have hsn_ge2 : (2 : ℝ) ≤ (seq n : ℝ) := by exact_mod_cast hseq2 n
      have hsn_pos : (0 : ℝ) < (seq n : ℝ) := by linarith
      have hsn_ne : (seq n : ℝ) ≠ 0 := hsn_pos.ne'
      have hsn1_ne : (seq n : ℝ) + 1 ≠ 0 := by linarith
      have hsub : (seq n : ℝ) + 1 - 1 = (seq n : ℝ) := by ring
      rw [hsub]
      field_simp
    have ha_eq : lurothValue seq = lurothWord v (lurothBranch (seq n) (lurothValue (fun i => seq (n + 1 + i)))) := by
      rw [lurothValue_split n seq hseq2, lurothValue_succ _ (fun i => hseq2 (n + i))]
      simp only [add_zero]
      have hsh : (fun i => seq (n + (i + 1))) = (fun i => seq (n + 1 + i)) := by ext i; ring_nf
      rw [hsh]
    have ha_sub_Chi : 0 < lurothValue seq - gC.hi ∧ lurothValue seq - gC.hi ≤ u_n / 2 := by
      rw [ha_eq, hC_hi_eq, lurothWord_affine v (lurothBranch (seq n) (lurothValue (fun i => seq (n + 1 + i)))), lurothWord_affine v (1 / (seq n : ℝ))]
      have htail := upperDigitSet_subset_Icc k (by omega) ⟨fun i => seq (n + 1 + i), fun i => hseq _, rfl⟩
      have hsn_ge2 : (2 : ℝ) ≤ (seq n : ℝ) := by exact_mod_cast hseq2 n
      have heq_diff : lurothWord v 0 + u_n * lurothBranch (seq n) (lurothValue (fun i => seq (n + 1 + i))) -
          (lurothWord v 0 + u_n * (1 / (seq n : ℝ))) =
          u_n * (((seq n : ℝ) * ((seq n : ℝ) - 1))⁻¹ * lurothValue (fun i => seq (n + 1 + i))) := by
        unfold lurothBranch; ring
      rw [heq_diff]
      have hprod_ge2 : (2 : ℝ) ≤ (seq n : ℝ) * ((seq n : ℝ) - 1) := by nlinarith only [hsn_ge2]
      have hprod_pos : (0 : ℝ) < (seq n : ℝ) * ((seq n : ℝ) - 1) := by linarith only [hprod_ge2]
      refine ⟨mul_pos hu_n_pos (mul_pos (inv_pos.mpr hprod_pos) (lt_of_lt_of_le hdb.1 htail.1)), ?_⟩
      have hfac : ((seq n : ℝ) * ((seq n : ℝ) - 1))⁻¹ * lurothValue (fun i => seq (n + 1 + i)) ≤ 1 / 2 := by
        have h1 : ((seq n : ℝ) * ((seq n : ℝ) - 1))⁻¹ ≤ 1 / 2 := by
          rw [inv_eq_one_div, one_div_le_one_div hprod_pos (by norm_num)]; exact hprod_ge2
        have h2 := mul_le_mul h1 htail.2 (lt_of_lt_of_le hdb.1 htail.1).le (by norm_num)
        linarith only [h2]
      have hmul := mul_le_mul_of_nonneg_left hfac hu_n_pos.le
      linarith only [hmul]
    have hC_diam : u_n * (1 - diameter k) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ gC.hi - gC.lo ∧
        gC.hi - gC.lo ≤ u_n / 6 := by
      rw [hC_hi, hC_lo, lurothWord_affine w_A 1, lurothWord_affine w_A (diameter k)]
      have heq : lurothWord w_A 0 + wordScale w_A * 1 - (lurothWord w_A 0 + wordScale w_A * diameter k) =
          wordScale w_A * (1 - diameter k) := by ring
      rw [heq]
      have hwA_eq : wordScale w_A = u_n * (((seq n : ℝ) + 1) * ((seq n : ℝ) + 1 - 1))⁻¹ := by
        dsimp [w_A, u_n]; rw [wordScale_append_singleton]; push_cast; rfl
      rw [hwA_eq]
      have hsn_ge2 : (2 : ℝ) ≤ (seq n : ℝ) := by exact_mod_cast hseq2 n
      have hsn_le : (seq n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : seq n + 1 ≤ k)
      refine ⟨?_, ?_⟩
      · have h1 : ((k : ℝ) * ((k : ℝ) - 1))⁻¹ ≤ (((seq n : ℝ) + 1) * ((seq n : ℝ) + 1 - 1))⁻¹ :=
          inv_anti₀ (by nlinarith only [hsn_ge2]) (mul_le_mul hsn_le (by linarith) (by linarith) (by linarith))
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by linarith [hdb.2] : 0 ≤ 1 - diameter k)) hu_n_pos.le
        calc u_n * (1 - diameter k) / ((k : ℝ) * ((k : ℝ) - 1))
            = u_n * (((k : ℝ) * ((k : ℝ) - 1))⁻¹ * (1 - diameter k)) := by ring
          _ ≤ u_n * ((((seq n : ℝ) + 1) * ((seq n : ℝ) + 1 - 1))⁻¹ * (1 - diameter k)) := h2
          _ = u_n * (((seq n : ℝ) + 1) * ((seq n : ℝ) + 1 - 1))⁻¹ * (1 - diameter k) := by ring
      · have h1 : (((seq n : ℝ) + 1) * ((seq n : ℝ) + 1 - 1))⁻¹ ≤ 1 / 6 := by
          rw [inv_eq_one_div, one_div_le_one_div (by nlinarith) (by norm_num)]; nlinarith
        have h2 : 1 - diameter k ≤ 1 := by linarith [hdb.1]
        have := mul_le_mul h1 h2 (by linarith [hdb.2]) (by norm_num)
        nlinarith
    have hD_diam : s_S / (M : ℝ) < gD.hi - gD.lo := by
      rw [hD_hi, hD_lo, lurothWord_affine w_S (lurothBranch M (diameter k))]
      have heq : lurothWord w_S 0 + s_S * lurothBranch M (diameter k) - lurothWord w_S 0 =
          s_S * lurothBranch M (diameter k) := by ring
      rw [heq]
      have hbr_gt : 1 / (M : ℝ) < lurothBranch M (diameter k) := by
        unfold lurothBranch
        linarith [mul_pos (inv_pos.mpr (by nlinarith : 0 < (M : ℝ) * ((M : ℝ) - 1))) hdb.1]
      have := mul_lt_mul_of_pos_left hbr_gt hs_S_pos
      linarith [show s_S * (1 / (M : ℝ)) = s_S / (M : ℝ) by ring]
    have h_u_half_lt_D : u_n / 2 < gD.hi - gD.lo := by
      have h1 : u_n / 2 < s_S / (M : ℝ) := by
        rw [lt_div_iff₀ (by linarith)]
        linarith [hMu_lt]
      exact lt_trans h1 hD_diam
    have hClo_Dlo_lt : gC.lo + gD.lo < x := by
      have hDlo_eq : gD.lo = x - lurothValue seq := by rw [hD_lo]; exact he_eq.symm
      have hpos : 0 < u_n * (1 - diameter k) / ((k : ℝ) * ((k : ℝ) - 1)) := div_pos (mul_pos hu_n_pos (by linarith [hdb.2])) (by nlinarith)
      have hClt : gC.lo < gC.hi := by linarith [hC_diam.1, hpos]
      linarith [ha_sub_Chi.1]
    have hx_lt_Chi_Dhi : x < gC.hi + gD.hi := by
      have hDlo_eq : gD.lo = x - lurothValue seq := by rw [hD_lo]; exact he_eq.symm
      linarith [ha_sub_Chi.2, h_u_half_lt_D]
    let η := min (x - (gC.lo + gD.lo)) ((gC.hi + gD.hi) - x)
    have hη_pos : 0 < η := lt_min (sub_pos.mpr hClo_Dlo_lt) (sub_pos.mpr hx_lt_Chi_Dhi)
    have hIoo_CD : Set.Ioo (x - η) x ⊆ setSum C D := by
      intro y hy
      have hy_lo : gC.lo + gD.lo ≤ y := by linarith [hy.1, min_le_left (x - (gC.lo + gD.lo)) ((gC.hi + gD.hi) - x)]
      have hy_hi : y ≤ gC.hi + gD.hi := by linarith [hy.2, min_le_right (x - (gC.lo + gD.lo)) ((gC.hi + gD.hi) - x)]
      obtain ⟨hthick1, hthick2⟩ := thickness_product_ge_one k hk
      have h1_sub : 0 < 1 - diameter k := by linarith [hdb.2]
      refine oriented_gap_lemma_sum_pos C D _ _ _ _ y hC_comp hD_comp gC gD ?_ ?_ ?_
        ⟨mul_pos (div_pos h1_sub hdb.1) (div_pos (by linarith) (by linarith)), div_pos (by linarith) h1_sub⟩
        ⟨div_pos h1_sub hdb.1, div_pos hdb.1 h1_sub⟩
        hthick2 hthick1
      · refine max_le (le_min gC.hull_le ?_) (le_min ?_ ?_) <;> linarith [gD.hull_le]
      · intro m hcon
        have hgap_len : (gD.gaps m).2 - (gD.gaps m).1 < s_S / ((M : ℝ) * ((M : ℝ) - 1)) := by
          dsimp [gD, gapPresentationAffine]
          have heq : (lurothWord w_S 0 + s_S * (gSM.gaps m).2) - (lurothWord w_S 0 + s_S * (gSM.gaps m).1) =
              s_S * ((gSM.gaps m).2 - (gSM.gaps m).1) := by ring
          rw [heq]
          have := mul_lt_mul_of_pos_left (hgSM_gap m) hs_S_pos
          linarith [show s_S * (1 / ((M : ℝ) * ((M : ℝ) - 1))) = s_S / ((M : ℝ) * ((M : ℝ) - 1)) by ring]
        have hM1_gt : (2 / 3) * (s_S / u_n) < (M : ℝ) - 1 := by linarith [hM_gt, hsk_lt, hk_real]
        have hM_prod_gt : (2 / 3) * (s_S / u_n) ^ 2 < (M : ℝ) * ((M : ℝ) - 1) := by
          have h1 : (s_S / u_n) * ((2 / 3) * (s_S / u_n)) < (M : ℝ) * ((M : ℝ) - 1) :=
            mul_lt_mul hM_gt hM1_gt.le (by positivity) (by linarith)
          linarith [show (s_S / u_n) * ((2 / 3) * (s_S / u_n)) = (2 / 3) * (s_S / u_n) ^ 2 by ring]
        have hu_lt_B3 : u_n < (2 / 3) * s_S * (1 - diameter k) / ((k : ℝ) * ((k : ℝ) - 1)) :=
          lt_of_lt_of_le hu_n_lt_B (le_trans (min_le_right _ _) (min_le_right _ _))
        have hgap_le_C : s_S / ((M : ℝ) * ((M : ℝ) - 1)) ≤ u_n * (1 - diameter k) / ((k : ℝ) * ((k : ℝ) - 1)) := by
          have h1 : s_S / ((M : ℝ) * ((M : ℝ) - 1)) < s_S / ((2 / 3) * (s_S / u_n) ^ 2) :=
            div_lt_div_of_pos_left hs_S_pos (by positivity) hM_prod_gt
          have h2 : s_S / ((2 / 3) * (s_S / u_n) ^ 2) = (3 / 2) * u_n ^ 2 / s_S := by
            have hs_ne : s_S ≠ 0 := hs_S_pos.ne'
            have hu_ne : u_n ≠ 0 := hu_n_pos.ne'
            field_simp
          have h3 : (3 / 2) * u_n ^ 2 / s_S < u_n * (1 - diameter k) / ((k : ℝ) * ((k : ℝ) - 1)) := by
            have h4 : (3 / 2) * u_n / s_S < (1 - diameter k) / ((k : ℝ) * ((k : ℝ) - 1)) := by
              rw [div_lt_div_iff₀ hs_S_pos (by nlinarith)]
              have := (lt_div_iff₀ (by nlinarith : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1))).mp hu_lt_B3
              linarith
            have h5 := mul_lt_mul_of_pos_right h4 hu_n_pos
            linarith [show (3 / 2) * u_n / s_S * u_n = (3 / 2) * u_n ^ 2 / s_S by ring,
                      show (1 - diameter k) / ((k : ℝ) * ((k : ℝ) - 1)) * u_n = u_n * (1 - diameter k) / ((k : ℝ) * ((k : ℝ) - 1)) by ring]
          linarith
        linarith [hC_diam.1, hcon.1, hcon.2]
      · intro m hcon
        have hgap_len : (gC.gaps m).2 - (gC.gaps m).1 < gC.hi - gC.lo := by
          dsimp [gC, gapPresentationAffine]
          rw [hgA_hi, hgA_lo]
          have heq1 : (lurothWord w_A 0 + wordScale w_A * (gA.gaps m).2) - (lurothWord w_A 0 + wordScale w_A * (gA.gaps m).1) =
              wordScale w_A * ((gA.gaps m).2 - (gA.gaps m).1) := by ring
          have heq2 : (lurothWord w_A 0 + wordScale w_A * 1) - (lurothWord w_A 0 + wordScale w_A * diameter k) =
              wordScale w_A * (1 - diameter k) := by ring
          rw [heq1, heq2]
          have hgap_lt_1m : (gA.gaps m).2 - (gA.gaps m).1 < 1 - diameter k := by linarith [hgA_gap m, hdb.2]
          exact mul_lt_mul_of_pos_left hgap_lt_1m hwA_pos
        linarith [hC_diam.2, h_u_half_lt_D, hcon.1, hcon.2]
    obtain ⟨a', ha'C, ha'P⟩ := h_extract C D hC_comp hD_comp hC_sub_A hD_sub_S ⟨η, hη_pos, hIoo_CD⟩
    have ha'_hull := gC.subset_hull ha'C
    have ha'_lt : a' < lurothValue seq := lt_of_le_of_lt ha'_hull.2 (sub_pos.mp ha_sub_Chi.1)
    have ha'_gt : lurothValue seq - ε < a' := by
      have h1 : lurothValue seq - gC.lo ≤ u_n / 2 + u_n / 6 := by linarith only [ha_sub_Chi.2, hC_diam.2]
      have h2 : u_n < ε := lt_of_lt_of_le hu_n_lt_B (min_le_left _ _)
      linarith only [ha'_hull.1, h1, h2, hu_n_pos]
    exact ⟨a', ha'P, ha'_gt, ha'_lt⟩
  have h_uncount : ¬ (closure P).Countable :=
    not_countable_closure_of_left_accum P hP_ne hP_left
  have hJ_closed : IsClosed J :=
    hA.isClosed.inter (hS.isClosed.preimage (continuous_const.sub continuous_id))
  have hclosP_sub_J : closure P ⊆ J :=
    closure_minimal (fun a ha => ha.1) hJ_closed
  have hJ_sub_img : J ⊆ (fun e => x - e) '' (S \ L) := by
    intro a ha
    refine ⟨x - a, ⟨ha.2, fun hL => hxnot ⟨a, ha.1, x - a, hL, by ring⟩⟩, by ring⟩
  have hSL_sub : S \ L ⊆ Set.range (fun w : List ℕ => lurothWord w 0) := by
    rintro e ⟨heS, heL⟩
    rcases closure_lowerDigitSet_mem_or_prefix k hk e heS with hL | ⟨w, _, rfl⟩
    · exact absurd hL heL
    · exact ⟨w, rfl⟩
  have hSL_count : (S \ L).Countable :=
    (Set.countable_range _).mono hSL_sub
  have h_count : (closure P).Countable :=
    (hSL_count.image _).mono (hclosP_sub_J.trans hJ_sub_img)
  exact h_uncount h_count
