-- Prove2me | solution 1 for ZeroOneSCO.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:32:15.293789+00:00
-- url     : https://prove2.me/submissions/8aacccef-da61-4c5a-baca-8a8b86896ebb

import Mathlib
import Definitions.hex_8c.hex_5e.Def_ZeroOneSCO_Columns

open ZeroOneSCO Finset

namespace ZscoSolB

variable {M N : ℕ} [NeZero M] (Z : Mat M N)

noncomputable def q (n : Fin N) : ℝ := ∑ m, (max (Z m n) 0) ^ 2

noncomputable def cc (Y : Mat M N) (n : Fin N) : ℝ := ∑ m, (Z m n - Y m n) ^ 2

lemma frob_eq (Y : Mat M N) : frobSq (Z - Y) = ∑ n, cc Z Y n := by
  unfold frobSq cc
  rw [Finset.sum_comm]
  rfl

lemma q_nonneg (n : Fin N) : 0 ≤ q Z n := sum_nonneg (fun _ _ => sq_nonneg _)

lemma cc_nonneg (Y : Mat M N) (n : Fin N) : 0 ≤ cc Z Y n := sum_nonneg (fun _ _ => sq_nonneg _)

lemma colPosNorm_eq (n : Fin N) : colPosNorm Z n = Real.sqrt (q Z n) := rfl

lemma mem_gammaPos_iff (Y : Mat M N) (n : Fin N) : n ∈ gammaPos Y ↔ ∃ m, 0 < Y m n := by
  unfold gammaPos colMax
  rw [mem_filter, Finset.lt_sup'_iff]
  simp

lemma not_mem_gammaPos_iff (Y : Mat M N) (n : Fin N) : n ∉ gammaPos Y ↔ ∀ m, Y m n ≤ 0 := by
  rw [mem_gammaPos_iff]; push Not; rfl

lemma q_zero (n : Fin N) (h : n ∉ gammaPos Z) : q Z n = 0 := by
  rw [not_mem_gammaPos_iff] at h
  unfold q
  exact sum_eq_zero (fun m _ => by rw [max_eq_right (h m)]; norm_num)

lemma q_pos (n : Fin N) (h : n ∈ gammaPos Z) : 0 < q Z n := by
  rw [mem_gammaPos_iff] at h
  obtain ⟨m, hm⟩ := h
  unfold q
  have : 0 < (max (Z m n) 0) ^ 2 := by rw [max_eq_left hm.le]; positivity
  exact lt_of_lt_of_le this (single_le_sum (f := fun m => (max (Z m n) 0) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ m))

lemma pt_le (z y : ℝ) (hy : y ≤ 0) : (max z 0) ^ 2 ≤ (z - y) ^ 2 := by
  rcases le_total z 0 with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg (z - y)]
  · rw [max_eq_left h]; nlinarith

lemma pt_eq (z y : ℝ) (hy : y ≤ 0) (h : (z - y) ^ 2 = (max z 0) ^ 2) : y = min z 0 := by
  rcases le_total z 0 with h1 | h1
  · rw [max_eq_right h1] at h; rw [min_eq_left h1]; nlinarith [sq_nonneg (z - y)]
  · rw [max_eq_left h1] at h; rw [min_eq_right h1]; nlinarith

lemma cc_glue (T : Finset (Fin N)) (n : Fin N) :
    cc Z (glue T Z) n = if n ∈ T then q Z n else 0 := by
  unfold cc glue q
  split_ifs with h
  · refine sum_congr rfl (fun m _ => ?_)
    simp only [Matrix.of_apply, if_pos h]
    rcases le_total (Z m n) 0 with h1 | h1
    · rw [min_eq_left h1, max_eq_right h1]; ring
    · rw [min_eq_right h1, max_eq_left h1]; ring
  · exact sum_eq_zero (fun m _ => by simp [h])

lemma gammaPos_glue (T : Finset (Fin N)) : gammaPos (glue T Z) = gammaPos Z \ T := by
  ext n
  rw [mem_sdiff, mem_gammaPos_iff, mem_gammaPos_iff]
  unfold glue
  simp only [Matrix.of_apply]
  by_cases h : n ∈ T
  · simp only [h, if_true, not_true_eq_false, and_false, iff_false]
    push Not
    intro m; exact min_le_right _ _
  · simp [h]

/-- Complement-type comparators. -/
lemma cost_compl (A : Finset (Fin N)) :
    frobSq (Z - glue (univ \ A) Z) = ∑ n, q Z n - ∑ n ∈ A, q Z n := by
  rw [frob_eq]
  simp only [cc_glue]
  rw [← sum_filter]
  have : univ.filter (fun n => n ∈ univ \ A) = univ \ A := by ext; simp
  rw [this, sum_sdiff_eq_sub (subset_univ A)]

lemma feas_compl (s : ℕ) (A : Finset (Fin N)) (hA : A.card ≤ s) :
    glue (univ \ A) Z ∈ S s := by
  show plusZero _ ≤ s
  unfold plusZero
  rw [gammaPos_glue]
  refine le_trans (card_le_card ?_) hA
  intro n hn; rw [mem_sdiff, mem_sdiff] at hn; by_contra h; exact hn.2 ⟨mem_univ n, h⟩

lemma lower (Y : Mat M N) :
    ∑ n, q Z n - ∑ n ∈ gammaPos Y, q Z n ≤ frobSq (Z - Y) := by
  rw [frob_eq, ← sum_sdiff_eq_sub (subset_univ _)]
  calc ∑ n ∈ univ \ gammaPos Y, q Z n ≤ ∑ n ∈ univ \ gammaPos Y, cc Z Y n := by
        refine sum_le_sum (fun n hn => ?_)
        rw [mem_sdiff] at hn
        have h := (not_mem_gammaPos_iff Y n).1 hn.2
        exact sum_le_sum (fun m _ => pt_le _ _ (h m))
    _ ≤ ∑ n, cc Z Y n := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun n _ _ => cc_nonneg Z Y n)

lemma exchange (s : ℕ) (Γs K : Finset (Fin N)) (hsub : Γs ⊆ gammaPos Z)
    (hcard : Γs.card = min s (gammaPos Z).card)
    (hmm : ∀ n ∈ Γs, ∀ n' ∉ Γs, q Z n' ≤ q Z n) (hK : K.card ≤ s) :
    ∑ n ∈ K, q Z n ≤ ∑ n ∈ Γs, q Z n := by
  have e1 := sum_inter_add_sum_sdiff K Γs (q Z)
  have e2 := sum_inter_add_sum_sdiff Γs K (q Z)
  rw [inter_comm] at e2
  suffices h : ∑ n ∈ K \ Γs, q Z n ≤ ∑ n ∈ Γs \ K, q Z n by linarith
  rcases min_choice s (gammaPos Z).card with hm | hm
  · rw [hm] at hcard
    rcases (K \ Γs).eq_empty_or_nonempty with he | hne
    · rw [he, sum_empty]; exact sum_nonneg (fun n _ => q_nonneg Z n)
    have hc : (K \ Γs).card ≤ (Γs \ K).card := by
      have a1 := card_sdiff_add_card_inter K Γs
      have a2 := card_sdiff_add_card_inter Γs K
      rw [inter_comm] at a2
      omega
    have hne2 : (Γs \ K).Nonempty := by
      rw [← card_pos]; have := hne.card_pos; omega
    set c := (Γs \ K).inf' hne2 (q Z)
    have h1 : ∀ x ∈ K \ Γs, q Z x ≤ c := by
      intro x hx
      rw [mem_sdiff] at hx
      exact (le_inf'_iff hne2 _).2 (fun y hy => hmm y (mem_sdiff.1 hy).1 x hx.2)
    have h2 : ∀ y ∈ Γs \ K, c ≤ q Z y := fun y hy => inf'_le _ hy
    have hc0 : 0 ≤ c := (le_inf'_iff hne2 _).2 (fun y _ => q_nonneg Z y)
    calc ∑ n ∈ K \ Γs, q Z n ≤ (K \ Γs).card • c := sum_le_card_nsmul _ _ _ h1
      _ ≤ (Γs \ K).card • c := by
          rw [nsmul_eq_mul, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hc0
      _ ≤ ∑ n ∈ Γs \ K, q Z n := card_nsmul_le_sum _ _ _ h2
  · rw [hm] at hcard
    have heq : Γs = gammaPos Z := eq_of_subset_of_card_le hsub (by omega)
    have : ∑ n ∈ K \ Γs, q Z n = 0 := by
      refine sum_eq_zero (fun n hn => ?_)
      rw [mem_sdiff, heq] at hn
      exact q_zero Z n hn.2
    rw [this]; exact sum_nonneg (fun n _ => q_nonneg Z n)

lemma glue_eq (Γs : Finset (Fin N)) (hsub : Γs ⊆ gammaPos Z) :
    glue ((gammaPos Z \ Γs) ∪ gammaZero Z) Z = glue (univ \ Γs) Z := by
  ext m n
  unfold glue
  simp only [Matrix.of_apply, mem_union, mem_sdiff, mem_univ, true_and]
  by_cases h : n ∈ Γs
  · have hp := hsub h
    have h0 : n ∉ gammaZero Z := by
      unfold gammaZero gammaPos at *
      rw [mem_filter] at hp ⊢
      intro h'; linarith [hp.2, h'.2]
    simp [h, h0]
  · simp only [h, not_false_eq_true, if_true]
    split_ifs with h2
    · rfl
    · push Not at h2
      have hneg : colMax Z n < 0 := by
        have a : n ∉ gammaPos Z := fun hp => h2.1 hp
        have b := h2.2
        unfold gammaPos gammaZero at *
        rw [mem_filter] at a b
        push Not at a b
        rcases lt_or_eq_of_le (a (mem_univ n)) with c | c
        · exact c
        · exact absurd c (b (mem_univ n))
      have : Z m n ≤ 0 := by
        have := Finset.le_sup' (fun m => Z m n) (mem_univ m)
        unfold colMax at hneg
        linarith
      exact (min_eq_left this).symm

end ZscoSolB

open ZscoSolB in
theorem solution {M N : ℕ} [NeZero M] (Z : Mat M N) (s : ℕ) (hs : 0 < s) :
    projS s Z = {Y | ∃ T ∈ TSet Z s, Y = glue T Z} := by
  ext Y
  constructor
  · rintro ⟨hYS, hopt⟩
    set K := gammaPos Y with hKdef
    have hKs : K.card ≤ s := hYS
    have h1 := hopt _ (feas_compl Z s K hKs)
    rw [cost_compl] at h1
    have h2 := lower Z Y
    have heq : frobSq (Z - Y) = ∑ n, q Z n - ∑ n ∈ K, q Z n := le_antisymm h1 h2
    -- termwise equalities
    set d : Fin N → ℝ := fun n => cc Z Y n - (if n ∈ K then 0 else q Z n) with hd
    have hd0 : ∀ n ∈ univ, 0 ≤ d n := by
      intro n _
      simp only [hd]
      split_ifs with h
      · linarith [cc_nonneg Z Y n]
      · have hY := (not_mem_gammaPos_iff Y n).1 h
        have := sum_le_sum (fun m (_ : m ∈ univ) => pt_le (Z m n) (Y m n) (hY m))
        unfold cc q; linarith
    have hdsum : ∑ n, d n = 0 := by
      simp only [hd, sum_sub_distrib]
      rw [← frob_eq, heq]
      have : ∑ n, (if n ∈ K then (0:ℝ) else q Z n) = ∑ n, q Z n - ∑ n ∈ K, q Z n := by
        have e : ∀ n, (if n ∈ K then (0:ℝ) else q Z n) = if n ∈ univ \ K then q Z n else 0 := by
          intro n; by_cases h : n ∈ K <;> simp [h]
        simp_rw [e]
        rw [← sum_sdiff_eq_sub (subset_univ K), ← sum_filter]
        congr 1; ext n; simp
      rw [this]; ring
    have hdz := (sum_eq_zero_iff_of_nonneg hd0).1 hdsum
    have hcolK : ∀ n ∈ K, ∀ m, Y m n = Z m n := by
      intro n hn m
      have h := hdz n (mem_univ n)
      simp only [hd, if_pos hn, sub_zero] at h
      unfold cc at h
      have := (sum_eq_zero_iff_of_nonneg (fun m (_ : m ∈ univ) => sq_nonneg (Z m n - Y m n))).1 h m
        (mem_univ m)
      nlinarith [sq_nonneg (Z m n - Y m n)]
    have hcolC : ∀ n ∉ K, ∀ m, Y m n = min (Z m n) 0 := by
      intro n hn m
      have hY := (not_mem_gammaPos_iff Y n).1 hn
      have h := hdz n (mem_univ n)
      simp only [hd, if_neg hn] at h
      unfold cc q at h
      rw [← sum_sub_distrib] at h
      have := (sum_eq_zero_iff_of_nonneg (fun m (_ : m ∈ univ) =>
        sub_nonneg.2 (pt_le (Z m n) (Y m n) (hY m)))).1 h m (mem_univ m)
      exact pt_eq _ _ (hY m) (by linarith)
    have hYeq : Y = glue (univ \ K) Z := by
      ext m n
      unfold glue
      simp only [Matrix.of_apply, mem_sdiff, mem_univ, true_and]
      by_cases hn : n ∈ K
      · simp only [hn, not_true_eq_false, if_false]; exact hcolK n hn m
      · simp only [hn, not_false_eq_true, if_true]; exact hcolC n hn m
    have hKsub : K ⊆ gammaPos Z := by
      intro n hn
      have := (mem_gammaPos_iff Y n).1 hn
      obtain ⟨m, hm⟩ := this
      rw [hcolK n hn m] at hm
      exact (mem_gammaPos_iff Z n).2 ⟨m, hm⟩
    have hcostY : frobSq (Z - Y) = ∑ n, q Z n - ∑ n ∈ K, q Z n := heq
    have hcard : K.card = min s (gammaPos Z).card := by
      apply le_antisymm (le_min hKs (card_le_card hKsub))
      by_contra hlt
      push Not at hlt
      have hlt2 : K.card < (gammaPos Z).card := lt_of_lt_of_le hlt (min_le_right _ _)
      obtain ⟨n, hn1, hn2⟩ : ∃ n ∈ gammaPos Z, n ∉ K := by
        by_contra hc; push Not at hc
        exact absurd (card_le_card hc) (by omega)
      have hfeas : (insert n K).card ≤ s := by
        rw [card_insert_of_notMem hn2]; have := lt_of_lt_of_le hlt (min_le_left _ _); omega
      have h3 := hopt _ (feas_compl Z s _ hfeas)
      rw [cost_compl, sum_insert hn2, hcostY] at h3
      have := q_pos Z n hn1
      linarith
    have hmm : ∀ n ∈ K, ∀ n' ∉ K, colPosNorm Z n' ≤ colPosNorm Z n := by
      intro n hn n' hn'
      by_contra hlt
      push Not at hlt
      rw [colPosNorm_eq, colPosNorm_eq, Real.sqrt_lt_sqrt_iff (q_nonneg Z n)] at hlt
      set A := insert n' (K.erase n)
      have hA : A.card ≤ s := by
        have : n' ∉ K.erase n := fun h => hn' (mem_of_mem_erase h)
        simp only [A]
        rw [card_insert_of_notMem this, card_erase_of_mem hn]
        have := card_pos.2 ⟨n, hn⟩
        omega
      have h3 := hopt _ (feas_compl Z s A hA)
      have : n' ∉ K.erase n := fun h => hn' (mem_of_mem_erase h)
      rw [cost_compl, sum_insert this, sum_erase_eq_sub hn, hcostY] at h3
      linarith
    refine ⟨(gammaPos Z \ K) ∪ gammaZero Z, ⟨K, hKsub, hcard, hmm, rfl⟩, ?_⟩
    rw [glue_eq Z K hKsub]
    exact hYeq
  · rintro ⟨T, ⟨Γs, hsub, hcard, hmm, rfl⟩, rfl⟩
    rw [glue_eq Z Γs hsub]
    have hΓs : Γs.card ≤ s := by rw [hcard]; exact min_le_left _ _
    refine ⟨feas_compl Z s Γs hΓs, fun Y' hY' => ?_⟩
    rw [cost_compl]
    have hmm' : ∀ n ∈ Γs, ∀ n' ∉ Γs, q Z n' ≤ q Z n := by
      intro n hn n' hn'
      have := hmm n hn n' hn'
      rw [colPosNorm_eq, colPosNorm_eq] at this
      exact (Real.sqrt_le_sqrt_iff (q_nonneg Z n)).1 this
    have hex := exchange Z s Γs (gammaPos Y') hsub hcard hmm' hY'
    have hlow := lower Z Y'
    linarith
