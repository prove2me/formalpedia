-- Prove2me | solution 1 for QuarticGauss390.EigenBound.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:22:26.115349+00:00
-- url     : https://prove2.me/submissions/a94e92c2-5469-46dc-9ed9-66bc666f0c34

import Mathlib
import Definitions.hex_e4.hex_8a.Def_QuarticGauss390_EigenBound_CAR
import Definitions.hex_63.hex_13.Def_QuarticGauss390_EigenBound_Moments

open Matrix
open scoped ComplexOrder

namespace QG390L41
open QuarticGauss390.EigenBound

variable {n : ℕ} (C : CAR n)

noncomputable def prodL (L : List (Fin (2 * n))) : Op n := (L.map C.c).prod

noncomputable def mono (W : Finset (Fin (2 * n))) : Op n := prodL C (W.sort (· ≤ ·))

@[simp] lemma prodL_nil : prodL C [] = 1 := by simp [prodL]
lemma prodL_cons (a : Fin (2 * n)) (L) : prodL C (a :: L) = C.c a * prodL C L := by simp [prodL]
lemma prodL_append (L M : List (Fin (2 * n))) : prodL C (L ++ M) = prodL C L * prodL C M := by
  simp [prodL, List.prod_append]

lemma c_sq (i : Fin (2 * n)) : C.c i * C.c i = 1 := by
  have h := C.anticomm i i
  rw [if_pos rfl] at h
  have h2 : (2 : ℂ) • (C.c i * C.c i) = (2 : ℂ) • (1 : Op n) := by rw [two_smul]; exact h
  exact smul_right_injective (Op n) (two_ne_zero) h2

lemma c_anti {i j : Fin (2 * n)} (h : i ≠ j) : C.c i * C.c j = -(C.c j * C.c i) := by
  have := C.anticomm i j
  rw [if_neg h] at this
  exact eq_neg_of_add_eq_zero_left this

lemma perm_sign {L M : List (Fin (2 * n))} (h : L.Perm M) :
    ∃ k : ℕ, prodL C L = (-1 : ℂ) ^ k • prodL C M := by
  induction h with
  | nil => exact ⟨0, by simp⟩
  | cons x _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k, by rw [prodL_cons, prodL_cons, hk, mul_smul_comm]⟩
  | swap x y l =>
    by_cases hxy : x = y
    · subst hxy; exact ⟨0, by simp⟩
    · refine ⟨1, ?_⟩
      simp only [prodL_cons, ← Matrix.mul_assoc]
      rw [c_anti C (Ne.symm hxy)]
      simp
  | trans _ _ ih1 ih2 =>
    obtain ⟨k, hk⟩ := ih1
    obtain ⟨m, hm⟩ := ih2
    exact ⟨k + m, by rw [hk, hm, smul_smul, pow_add]⟩

lemma comm_sign (i : Fin (2 * n)) (L : List (Fin (2 * n))) :
    C.c i * prodL C L = (-1 : ℂ) ^ (L.length + L.count i) • (prodL C L * C.c i) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [prodL_cons, ← Matrix.mul_assoc]
    by_cases hai : a = i
    · subst hai
      rw [c_sq, Matrix.one_mul, ih, smul_mul_assoc, Matrix.mul_assoc, c_sq,
        Matrix.mul_one, smul_smul, List.count_cons_self, List.length_cons]
      have : (-1 : ℂ) ^ (L.length + 1 + (L.count a + 1)) * (-1) ^ (L.length + L.count a) = 1 := by
        rw [← pow_add]
        exact Even.neg_one_pow ⟨L.length + L.count a + 1, by ring⟩
      rw [this, one_smul]
    · rw [c_anti C (Ne.symm hai), neg_mul, Matrix.mul_assoc, ih, mul_smul_comm,
        List.count_cons_of_ne hai, List.length_cons]
      rw [show L.length + 1 + L.count i = (L.length + L.count i) + 1 by ring, pow_succ,
        mul_neg_one, neg_smul, Matrix.mul_assoc]

lemma trace_zero_of_anti (X : Op n) (i : Fin (2 * n)) (h : C.c i * X = -(X * C.c i)) :
    X.trace = 0 := by
  have h1 : X.trace = (C.c i * (X * C.c i)).trace := by
    rw [trace_mul_comm, Matrix.mul_assoc, c_sq, Matrix.mul_one]
  have h2 : (C.c i * (X * C.c i)).trace = -X.trace := by
    rw [← Matrix.mul_assoc, h, neg_mul, Matrix.mul_assoc, c_sq, Matrix.mul_one, trace_neg]
  have : X.trace = -X.trace := h1.trans h2
  have h3 : (2 : ℂ) * X.trace = 0 := by linear_combination this
  simpa using h3

lemma count_sort (W : Finset (Fin (2 * n))) (i : Fin (2 * n)) :
    (W.sort (· ≤ ·)).count i = if i ∈ W then 1 else 0 := by
  split_ifs with h
  · exact List.count_eq_one_of_mem (Finset.sort_nodup _ _) ((Finset.mem_sort _).2 h)
  · exact List.count_eq_zero_of_not_mem (by rwa [Finset.mem_sort])

lemma sort_perm_insert (W : Finset (Fin (2 * n))) (a : Fin (2 * n)) (ha : a ∉ W) :
    ((insert a W).sort (· ≤ ·)).Perm (a :: W.sort (· ≤ ·)) := by
  apply List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _)
  · exact List.nodup_cons.2 ⟨by rwa [Finset.mem_sort], Finset.sort_nodup _ _⟩
  · simp [Finset.sort_toFinset]

lemma sort_perm_erase (W : Finset (Fin (2 * n))) (a : Fin (2 * n)) (ha : a ∈ W) :
    (W.sort (· ≤ ·)).Perm (a :: (W.erase a).sort (· ≤ ·)) := by
  apply List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _)
  · exact List.nodup_cons.2 ⟨by simp [Finset.mem_sort], Finset.sort_nodup _ _⟩
  · simp [Finset.sort_toFinset, Finset.insert_erase ha]

lemma normal_form (L : List (Fin (2 * n))) :
    ∃ (W : Finset (Fin (2 * n))) (k : ℕ), (∀ i, i ∈ W ↔ Odd (L.count i)) ∧
      prodL C L = (-1 : ℂ) ^ k • mono C W := by
  induction L with
  | nil => exact ⟨∅, 0, by simp, by simp [mono]⟩
  | cons a L ih =>
    obtain ⟨W, k, hW, hk⟩ := ih
    by_cases ha : a ∈ W
    · obtain ⟨m, hm⟩ := perm_sign C (sort_perm_erase W a ha)
      refine ⟨W.erase a, k + m, ?_, ?_⟩
      · intro i
        rw [Finset.mem_erase, hW]
        by_cases hia : i = a
        · subst hia
          rw [List.count_cons_self, Nat.odd_add_one]
          simp only [ne_eq, not_true_eq_false, false_and, false_iff, not_not]
          exact (hW i).1 ha
        · rw [List.count_cons_of_ne (Ne.symm hia)]
          simp [hia]
      · rw [prodL_cons, hk, mono, hm, prodL_cons, mul_smul_comm, mul_smul_comm, smul_smul,
          ← Matrix.mul_assoc, c_sq, Matrix.one_mul, pow_add, mono]
    · obtain ⟨m, hm⟩ := perm_sign C (sort_perm_insert W a ha)
      refine ⟨insert a W, k + m, ?_, ?_⟩
      · intro i
        rw [Finset.mem_insert, hW]
        by_cases hia : i = a
        · subst hia
          rw [List.count_cons_self, Nat.odd_add_one]
          simp only [true_or, true_iff]
          exact fun h => ha ((hW i).2 h)
        · rw [List.count_cons_of_ne (Ne.symm hia)]
          simp [hia]
      · rw [prodL_cons, hk, mul_smul_comm, mono, mono, hm, ← prodL_cons, smul_smul, pow_add]
        have : (-1 : ℂ) ^ m * (-1) ^ m = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
        rw [mul_assoc, this, mul_one]


lemma trace_mono_eq_zero (W : Finset (Fin (2 * n))) (hW : W.Nonempty) : (mono C W).trace = 0 := by
  rcases Nat.even_or_odd W.card with he | ho
  · obtain ⟨i, hi⟩ := hW
    apply trace_zero_of_anti C _ i
    rw [mono, comm_sign, Finset.length_sort, count_sort, if_pos hi,
      (show Odd (W.card + 1) from he.add_one).neg_one_pow, neg_one_smul]
  · have : ∃ i, i ∉ W := by
      by_contra h
      push Not at h
      have hu : W = Finset.univ := Finset.eq_univ_of_forall h
      rw [hu, Finset.card_univ, Fintype.card_fin] at ho
      exact (Nat.not_even_iff_odd.2 ho) (even_two_mul n)
    obtain ⟨i, hi⟩ := this
    apply trace_zero_of_anti C _ i
    rw [mono, comm_sign, Finset.length_sort, count_sort, if_neg hi, add_zero, ho.neg_one_pow,
      neg_one_smul]

lemma trace_prodL_eq_zero (L : List (Fin (2 * n))) (h : ∃ i, Odd (L.count i)) :
    (prodL C L).trace = 0 := by
  obtain ⟨W, k, hW, hk⟩ := normal_form C L
  obtain ⟨i, hi⟩ := h
  rw [hk, trace_smul, trace_mono_eq_zero C W ⟨i, (hW i).2 hi⟩, smul_zero]

lemma trace_prodL_im (L : List (Fin (2 * n))) : (prodL C L).trace.im = 0 := by
  obtain ⟨W, k, hW, hk⟩ := normal_form C L
  rcases W.eq_empty_or_nonempty with h | h
  · subst h
    rw [hk]
    simp [mono, trace_smul, trace_one]
    have h2 : ((2 : ℂ) ^ n).im = 0 := by
      rw [show (2 : ℂ) ^ n = ((2 ^ n : ℝ) : ℂ) by push_cast; rfl]; exact Complex.ofReal_im _
    rcases neg_one_pow_eq_or ℂ k with h1 | h1 <;> simp [h1, h2]
  · rw [hk, trace_smul, trace_mono_eq_zero C W h, smul_zero, Complex.zero_im]

lemma normTrace_one : normTrace n (1 : Op n) = 1 := by
  simp [normTrace, trace_one]

lemma prodL_conj (L : List (Fin (2 * n))) : (prodL C L)ᴴ = prodL C L.reverse := by
  rw [prodL, conjTranspose_list_prod, List.map_map, prodL, List.map_reverse,
    show (conjTranspose ∘ C.c) = C.c from funext fun i => (C.herm i).eq]

lemma prodL_rev_mul (L : List (Fin (2 * n))) : prodL C L.reverse * prodL C L = 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.reverse_cons, prodL_append, prodL_cons]
    simp only [prodL_cons, prodL_nil, Matrix.mul_one]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (C.c a), c_sq, Matrix.one_mul, ih]

lemma mono_conj_mul (W : Finset (Fin (2 * n))) : (mono C W)ᴴ * mono C W = 1 := by
  rw [mono, prodL_conj, prodL_rev_mul]

lemma rev_sign (L : List (Fin (2 * n))) (hL : L.Nodup) :
    prodL C L.reverse = (-1 : ℂ) ^ (L.length.choose 2) • prodL C L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    rw [List.reverse_cons, prodL_append, ih hL.2, smul_mul_assoc]
    rw [show prodL C [a] = C.c a by simp [prodL], prodL_cons]
    have hc := comm_sign C a L
    rw [List.count_eq_zero_of_not_mem hL.1, add_zero] at hc
    have hc' : prodL C L * C.c a = (-1 : ℂ) ^ L.length • (C.c a * prodL C L) := by
      rw [hc, smul_smul, ← pow_add, ← two_mul, pow_mul]; simp
    rw [hc', smul_smul, ← pow_add, List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right,
      add_comm L.length]

lemma mono_herm (S : Finset (Fin (2 * n))) (hS : S.card = 4) : (mono C S)ᴴ = mono C S := by
  rw [mono, prodL_conj, rev_sign C _ (Finset.sort_nodup _ _), Finset.length_sort, hS,
    show (4 : ℕ).choose 2 = 6 from rfl]
  norm_num

lemma mono_sq (S : Finset (Fin (2 * n))) (hS : S.card = 4) : mono C S * mono C S = 1 := by
  conv_lhs => arg 1; rw [← mono_herm C S hS]
  exact mono_conj_mul C S

lemma countP_sort_mem (S T : Finset (Fin (2 * n))) :
    (T.sort (· ≤ ·)).countP (fun x => decide (x ∈ S)) = (S ∩ T).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    ((Finset.sort_nodup _ _).filter _), List.toFinset_filter, Finset.sort_toFinset]
  congr 1
  ext x; simp [and_comm]

lemma monoMul (M : List (Fin (2 * n))) (S : Finset (Fin (2 * n))) (hS : S.card = 4) :
    prodL C M * mono C S = (-1 : ℂ) ^ (M.countP (fun x => decide (x ∈ S))) •
      (mono C S * prodL C M) := by
  induction M with
  | nil => simp
  | cons m M ih =>
    rw [prodL_cons, Matrix.mul_assoc, ih, mul_smul_comm, ← Matrix.mul_assoc]
    have hc := comm_sign C m (S.sort (· ≤ ·))
    rw [Finset.length_sort, count_sort, hS] at hc
    rw [← mono] at hc
    rw [hc, smul_mul_assoc, smul_smul, List.countP_cons, Matrix.mul_assoc]
    congr 1
    by_cases hm : m ∈ S
    · simp [hm, pow_succ]
    · simp [hm]; norm_num

lemma mono_comm (S T : Finset (Fin (2 * n))) (hS : S.card = 4) :
    mono C T * mono C S = (-1 : ℂ) ^ ((S ∩ T).card) • (mono C S * mono C T) := by
  show prodL C (T.sort (· ≤ ·)) * mono C S = _
  rw [monoMul C _ S hS, countP_sort_mem, ← mono]


lemma qOp_eq (t : Pair n) : qOp C t = Complex.I • prodL C [t.1.1, t.1.2] := by
  simp [qOp, prodL]

lemma count_pair (t : Pair n) (i : Fin (2 * n)) :
    [t.1.1, t.1.2].count i = if (i = t.1.1 ∨ i = t.1.2) then 1 else 0 := by
  have hne : t.1.1 ≠ t.1.2 := ne_of_lt t.2
  by_cases h1 : i = t.1.1
  · subst h1; simp [List.count_cons, hne]
  · by_cases h2 : i = t.1.2
    · subst h2; simp [Ne.symm hne, hne]
    · simp [List.count_cons, h1, h2, Ne.symm h1, Ne.symm h2]

lemma pair_unique (t s : Pair n)
    (h : ∀ i, (i = t.1.1 ∨ i = t.1.2) ↔ (i = s.1.1 ∨ i = s.1.2)) : t = s := by
  have ht := t.2; have hs := s.2
  have a1 := (h t.1.1).1 (Or.inl rfl)
  have a2 := (h t.1.2).1 (Or.inr rfl)
  have a3 := (h s.1.1).2 (Or.inl rfl)
  have a4 := (h s.1.2).2 (Or.inr rfl)
  rw [Fin.lt_def] at ht hs
  simp only [Fin.ext_iff] at a1 a2 a3 a4
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> omega

lemma exp2 (L : List (Fin (2 * n))) :
    ∑ t : Pair n, normTrace n (prodL C L * qOp C t) • qOp C t =
      if (∃ t : Pair n, ∀ i, Odd (L.count i) ↔ (i = t.1.1 ∨ i = t.1.2)) then prodL C L
      else 0 := by
  have hterm : ∀ t : Pair n, ¬ (∀ i, Odd (L.count i) ↔ (i = t.1.1 ∨ i = t.1.2)) →
      normTrace n (prodL C L * qOp C t) = 0 := by
    intro t ht
    obtain ⟨i, hi⟩ := not_forall.1 ht
    rw [qOp_eq, mul_smul_comm, ← prodL_append, normTrace, trace_smul,
      trace_prodL_eq_zero C _ ⟨i, ?_⟩, smul_zero, mul_zero]
    rw [List.count_append, count_pair]
    split_ifs with hp
    · rw [Nat.odd_add_one]; tauto
    · rw [add_zero]; tauto
  split_ifs with h
  · obtain ⟨t0, ht0⟩ := h
    rw [Finset.sum_eq_single t0]
    · obtain ⟨W, k, hW, hk⟩ := normal_form C L
      have hne : t0.1.1 ≠ t0.1.2 := ne_of_lt t0.2
      have hperm : (W.sort (· ≤ ·)).Perm [t0.1.1, t0.1.2] := by
        apply List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _)
        · simp [hne]
        · rw [Finset.sort_toFinset]; ext i; rw [hW, ht0]; simp
      obtain ⟨m, hm⟩ := perm_sign C hperm
      rw [mono, hm, smul_smul] at hk
      have hPP : prodL C [t0.1.1, t0.1.2] * prodL C [t0.1.1, t0.1.2] = -1 := by
        simp only [prodL_cons, prodL_nil, Matrix.mul_one]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (C.c t0.1.2), c_anti C (Ne.symm hne), neg_mul,
          mul_neg, Matrix.mul_assoc, c_sq, Matrix.mul_one, c_sq]
      rw [hk, qOp_eq, smul_mul_smul_comm, hPP, normTrace, trace_smul, trace_neg, trace_one,
        smul_smul]
      simp only [smul_eq_mul]
      have hc : ((Fintype.card (Basis n) : ℕ) : ℂ) = 2 ^ n := by simp
      rw [hc]
      have h2 : ((2 : ℂ) ^ n)⁻¹ * ((-1) ^ k * (-1) ^ m * Complex.I * -2 ^ n) * Complex.I =
          (-1) ^ k * (-1) ^ m := by
        field_simp
        rw [Complex.I_sq]; ring
      rw [h2]
    · intro t _ htne
      rw [hterm t ?_, zero_smul]
      intro ht
      apply htne
      apply pair_unique
      intro i; rw [← ht, ← ht0]
    · simp
  · apply Finset.sum_eq_zero
    intro t _
    rw [hterm t (fun ht => h ⟨t, ht⟩), zero_smul]


abbrev QS (n : ℕ) : Finset (Finset (Fin (2 * n))) :=
  Finset.powersetCard 4 (Finset.univ : Finset (Fin (2 * n)))

lemma exp4 (L : List (Fin (2 * n))) :
    ∑ U ∈ QS n, normTrace n ((mono C U)ᴴ * prodL C L) • mono C U =
      if (∃ U ∈ QS n, ∀ i, Odd (L.count i) ↔ i ∈ U) then prodL C L else 0 := by
  have hterm : ∀ U, ¬ (∀ i, Odd (L.count i) ↔ i ∈ U) →
      normTrace n ((mono C U)ᴴ * prodL C L) = 0 := by
    intro U hU
    obtain ⟨i, hi⟩ := not_forall.1 hU
    rw [mono, prodL_conj, ← prodL_append, normTrace, trace_prodL_eq_zero C _ ⟨i, ?_⟩, mul_zero]
    rw [List.count_append, List.count_reverse, count_sort]
    split_ifs with hp
    · rw [add_comm, Nat.odd_add_one]; tauto
    · rw [zero_add]; tauto
  split_ifs with h
  · obtain ⟨U0, hU0, ht0⟩ := h
    rw [Finset.sum_eq_single U0]
    · obtain ⟨W, k, hW, hk⟩ := normal_form C L
      have hWU : W = U0 := by ext i; rw [hW, ht0]
      subst hWU
      have hn1 : normTrace n ((-1 : ℂ) ^ k • (1 : Op n)) = (-1) ^ k := by
        rw [normTrace, trace_smul, smul_eq_mul, mul_left_comm, ← normTrace, normTrace_one,
          mul_one]
      rw [hk, mul_smul_comm, mono_conj_mul, hn1]
    · intro U _ hne
      rw [hterm U ?_, zero_smul]
      intro hh; apply hne; ext i; rw [← hh, ← ht0]
    · intro h'; exact absurd hU0 h'
  · apply Finset.sum_eq_zero
    intro U hU
    rw [hterm U (fun hh => h ⟨U, hU, hh⟩), zero_smul]

lemma cond2 (S : Finset (Fin (2 * n))) (hS : S.card = 4) (r : Pair n) (L : List (Fin (2 * n)))
    (hL : ∀ i, L.count i = (if i ∈ S then 1 else 0) +
      (if (i = r.1.1 ∨ i = r.1.2) then 1 else 0)) :
    (∃ t : Pair n, ∀ i, Odd (L.count i) ↔ (i = t.1.1 ∨ i = t.1.2)) ↔
      (r.1.1 ∈ S ∧ r.1.2 ∈ S) := by
  have hne : r.1.1 ≠ r.1.2 := ne_of_lt r.2
  constructor
  · rintro ⟨t, ht⟩
    by_contra hc
    have key : ∀ a ∈ S, a ≠ r.1.1 → a ≠ r.1.2 → (a = t.1.1 ∨ a = t.1.2) := by
      intro a ha h1 h2; rw [← ht, hL]; simp [ha, h1, h2]
    have h3 : ({t.1.1, t.1.2} : Finset _).card ≤ 2 := Finset.card_le_two
    rw [not_and_or] at hc
    rcases hc with h | h
    · have hsub : S.erase r.1.2 ⊆ {t.1.1, t.1.2} := by
        intro a ha
        rw [Finset.mem_erase] at ha
        have : a ≠ r.1.1 := fun e => h (e ▸ ha.2)
        simpa using key a ha.2 this ha.1
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.pred_card_le_card_erase (s := S) (a := r.1.2)
      omega
    · have hsub : S.erase r.1.1 ⊆ {t.1.1, t.1.2} := by
        intro a ha
        rw [Finset.mem_erase] at ha
        have : a ≠ r.1.2 := fun e => h (e ▸ ha.2)
        simpa using key a ha.2 ha.1 this
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.pred_card_le_card_erase (s := S) (a := r.1.1)
      omega
  · rintro ⟨h1, h2⟩
    have hV : ((S.erase r.1.1).erase r.1.2).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hne, h2⟩),
        Finset.card_erase_of_mem h1, hS]
    obtain ⟨x, y, hxy, hxyV⟩ := Finset.card_eq_two.1 hV
    have hmem : ∀ i, Odd (L.count i) ↔ i ∈ (S.erase r.1.1).erase r.1.2 := by
      intro i
      rw [hL]
      simp only [Finset.mem_erase]
      by_cases ha : i = r.1.1
      · subst ha; simp [h1, hne]
      · by_cases hb : i = r.1.2
        · subst hb; simp [h2, hne]
        · by_cases hi : i ∈ S <;> simp [hi, ha, hb]
    rw [hxyV] at hmem
    rcases lt_or_gt_of_ne hxy with hl | hl
    · exact ⟨⟨(x, y), hl⟩, fun i => by rw [hmem]; simp⟩
    · exact ⟨⟨(y, x), hl⟩, fun i => by rw [hmem]; simp [or_comm]⟩

lemma cond4 (S T : Finset (Fin (2 * n))) (hS : S.card = 4) (hT : T.card = 4)
    (L : List (Fin (2 * n)))
    (hL : ∀ i, L.count i = (if i ∈ S then 1 else 0) + (if i ∈ T then 1 else 0)) :
    (∃ U ∈ QS n, ∀ i, Odd (L.count i) ↔ i ∈ U) ↔ (S ∩ T).card = 2 := by
  have hodd : ∀ i, Odd (L.count i) ↔ i ∈ (S \ T) ∪ (T \ S) := by
    intro i; rw [hL]; by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> simp [h1, h2]
  have hcard : ((S \ T) ∪ (T \ S)).card + 2 * (S ∩ T).card = 8 := by
    rw [Finset.card_union_eq_card_add_card.2 disjoint_sdiff_sdiff]
    have a := Finset.card_sdiff_add_card_inter S T
    have b := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at b; omega
  constructor
  · rintro ⟨U, hU, hU'⟩
    have : U = (S \ T) ∪ (T \ S) := by ext i; rw [← hU', hodd]
    subst this
    rw [Finset.mem_powersetCard] at hU
    omega
  · intro h
    exact ⟨(S \ T) ∪ (T \ S), Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩, hodd⟩


lemma normTrace_sum {ι : Type*} (s : Finset ι) (f : ι → Op n) :
    normTrace n (∑ i ∈ s, f i) = ∑ i ∈ s, normTrace n (f i) := by
  simp [normTrace, trace_sum, Finset.mul_sum]

lemma normTrace_smul (c : ℂ) (A : Op n) : normTrace n (c • A) = c * normTrace n A := by
  simp [normTrace, trace_smul]; ring

lemma card_of_mem {S : Finset (Fin (2 * n))} (hS : S ∈ QS n) : S.card = 4 :=
  (Finset.mem_powersetCard.1 hS).2

lemma pairsIn_card (W : Finset (Fin (2 * n))) :
    (Finset.univ.filter (fun p : Pair n => p.1.1 ∈ W ∧ p.1.2 ∈ W)).card = W.card.choose 2 := by
  rw [← Finset.card_powersetCard]
  refine Finset.card_bij (fun p _ => ({p.1.1, p.1.2} : Finset _)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_powersetCard, Finset.card_pair (ne_of_lt p.2)]
    refine ⟨?_, rfl⟩
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hp.1
    · exact hp.2
  · intro p _ q _ he
    apply pair_unique
    intro i
    have := congrArg (fun s => i ∈ s) he
    simpa using this
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT.2
    have hx : x ∈ W := hT.1 (by simp)
    have hy : y ∈ W := hT.1 (by simp)
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact ⟨⟨(x, y), hlt⟩, by simp [hx, hy], rfl⟩
    · exact ⟨⟨(y, x), hlt⟩, by simp [hx, hy], Finset.pair_comm _ _⟩

/-- `q_r` commutes with `c_S` when `r ⊆ S`. -/
lemma q_mono_comm (S : Finset (Fin (2 * n))) (hS : S.card = 4) (r : Pair n)
    (h1 : r.1.1 ∈ S) (h2 : r.1.2 ∈ S) : qOp C r * mono C S = mono C S * qOp C r := by
  have hc : ∀ i ∈ S, C.c i * mono C S = -(mono C S * C.c i) := by
    intro i hi
    rw [mono, comm_sign, Finset.length_sort, count_sort, if_pos hi, hS]
    norm_num
  rw [qOp_eq, smul_mul_assoc, mul_smul_comm]
  congr 1
  simp only [prodL_cons, prodL_nil, Matrix.mul_one]
  rw [Matrix.mul_assoc, hc _ h2, mul_neg, ← Matrix.mul_assoc, hc _ h1, neg_mul, neg_neg,
    Matrix.mul_assoc]

lemma q_sq (r : Pair n) : qOp C r * qOp C r = 1 := by
  have hne : r.1.1 ≠ r.1.2 := ne_of_lt r.2
  rw [qOp_eq, smul_mul_smul_comm, Complex.I_mul_I]
  simp only [prodL_cons, prodL_nil, Matrix.mul_one]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (C.c r.1.2), c_anti C (Ne.symm hne), neg_mul,
    mul_neg, Matrix.mul_assoc, c_sq, Matrix.mul_one, c_sq]
  simp

lemma count_sort_pair (S : Finset (Fin (2 * n))) (r : Pair n) (i : Fin (2 * n)) :
    (S.sort (· ≤ ·) ++ [r.1.1, r.1.2]).count i =
      (if i ∈ S then 1 else 0) + (if (i = r.1.1 ∨ i = r.1.2) then 1 else 0) := by
  rw [List.count_append, count_sort, count_pair]

lemma count_pair_sort (S : Finset (Fin (2 * n))) (r : Pair n) (i : Fin (2 * n)) :
    ([r.1.1, r.1.2] ++ S.sort (· ≤ ·)).count i =
      (if i ∈ S then 1 else 0) + (if (i = r.1.1 ∨ i = r.1.2) then 1 else 0) := by
  rw [List.count_append, count_sort, count_pair, add_comm]

lemma sum_t (S : Finset (Fin (2 * n))) (hS : S.card = 4) (r : Pair n) :
    ∑ t : Pair n, normTrace n (mono C S * qOp C r * qOp C t) • qOp C t =
      if (r.1.1 ∈ S ∧ r.1.2 ∈ S) then mono C S * qOp C r else 0 := by
  have e : mono C S * qOp C r = Complex.I • prodL C (S.sort (· ≤ ·) ++ [r.1.1, r.1.2]) := by
    rw [qOp_eq, mul_smul_comm, prodL_append, mono]
  simp_rw [e, smul_mul_assoc, normTrace_smul, mul_smul, ← Finset.smul_sum, exp2,
    cond2 S hS r _ (count_sort_pair S r)]
  split_ifs <;> simp

lemma sum_p (S : Finset (Fin (2 * n))) (hS : S.card = 4) (r : Pair n) :
    ∑ p : Pair n, normTrace n (mono C S * qOp C p * qOp C r) • qOp C p =
      if (r.1.1 ∈ S ∧ r.1.2 ∈ S) then qOp C r * mono C S else 0 := by
  have e : qOp C r * mono C S = Complex.I • prodL C ([r.1.1, r.1.2] ++ S.sort (· ≤ ·)) := by
    rw [qOp_eq, smul_mul_assoc, prodL_append, mono]
  have hcyc : ∀ p : Pair n, normTrace n (mono C S * qOp C p * qOp C r) =
      normTrace n (qOp C r * mono C S * qOp C p) := by
    intro p; simp only [normTrace]; rw [trace_mul_comm, Matrix.mul_assoc]
  simp_rw [hcyc, e, smul_mul_assoc, normTrace_smul, mul_smul, ← Finset.smul_sum, exp2,
    cond2 S hS r _ (count_pair_sort S r)]
  split_ifs <;> simp

lemma normTrace_mmqq_im (S : Finset (Fin (2 * n))) (p t : Pair n) :
    (normTrace n (mono C S * qOp C p * qOp C t)).im = 0 := by
  have e : mono C S * qOp C p * qOp C t = (Complex.I * Complex.I) •
      prodL C (S.sort (· ≤ ·) ++ [p.1.1, p.1.2] ++ [t.1.1, t.1.2]) := by
    rw [qOp_eq, qOp_eq, prodL_append, prodL_append, ← mono]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
  rw [e, Complex.I_mul_I, normTrace_smul, normTrace]
  have h2 : ((2 : ℂ) ^ n).im = 0 := by
    rw [show (2 : ℂ) ^ n = ((2 ^ n : ℝ) : ℂ) by push_cast; rfl]; exact Complex.ofReal_im _
  simp [Complex.mul_im, trace_prodL_im, h2]

variable (r : Finset (Fin (2 * n)) → ℝ)

lemma quartic_eq : quartic C r = ∑ S ∈ QS n, (r S : ℂ) • mono C S := rfl

lemma coef_entry (p t : Pair n) :
    ((coefMatrix C (quartic C r) p t : ℝ) : ℂ) =
      ∑ S ∈ QS n, (r S : ℂ) * normTrace n (mono C S * qOp C p * qOp C t) := by
  have hz : (((2 : ℂ) ^ n)⁻¹ • quartic C r * qOp C p * qOp C t).trace =
      ∑ S ∈ QS n, (r S : ℂ) * normTrace n (mono C S * qOp C p * qOp C t) := by
    rw [smul_mul_assoc, smul_mul_assoc, trace_smul, smul_eq_mul, quartic_eq,
      Finset.sum_mul, Finset.sum_mul, trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [smul_mul_assoc, smul_mul_assoc, trace_smul, smul_eq_mul, normTrace]; ring
  simp only [coefMatrix, momentMatrix, of_apply]
  rw [hz]
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      normTrace_mmqq_im, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]

noncomputable def F (w : Finset (Fin (2 * n)) → Finset (Fin (2 * n)) → ℂ) : Op n :=
  ∑ S ∈ QS n, ∑ T ∈ QS n, (w S T * ((r S : ℂ) * (r T : ℂ))) • (mono C S * mono C T)

lemma F_lin (a b : ℂ) (w v : Finset (Fin (2 * n)) → Finset (Fin (2 * n)) → ℂ) :
    F C r (fun S T => a * w S T + b * v S T) = a • F C r w + b • F C r v := by
  simp only [F, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
  congr 1; ring

lemma F_odd (d : Finset (Fin (2 * n)) → Finset (Fin (2 * n)) → ℂ) (hsym : ∀ S T, d S T = d T S)
    (heven : ∀ S ∈ QS n, ∀ T ∈ QS n, Even (S ∩ T).card → d S T = 0) : F C r d = 0 := by
  set g := fun S T => (d S T * ((r S : ℂ) * (r T : ℂ))) • (mono C S * mono C T) with hg
  have hanti : ∀ S ∈ QS n, ∀ T ∈ QS n, g S T = -g T S := by
    intro S hS T hT
    rcases Nat.even_or_odd (S ∩ T).card with he | ho
    · simp [g, heven S hS T hT he, heven T hT S hS (by rwa [Finset.inter_comm])]
    · simp only [g]
      rw [mono_comm C S T (card_of_mem hS), ho.neg_one_pow, hsym S T]
      simp only [neg_one_smul, smul_neg, neg_neg]
      congr 1; ring
  have h : F C r d = -F C r d := by
    calc F C r d = ∑ S ∈ QS n, ∑ T ∈ QS n, g S T := rfl
      _ = ∑ S ∈ QS n, ∑ T ∈ QS n, -g T S :=
          Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun T hT => hanti S hS T hT
      _ = -∑ T ∈ QS n, ∑ S ∈ QS n, g T S := by
          rw [Finset.sum_comm]; simp [Finset.sum_neg_distrib]
      _ = -F C r d := rfl
  have h2 : (2 : ℂ) • F C r d = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero


lemma F_add (w v : Finset (Fin (2 * n)) → Finset (Fin (2 * n)) → ℂ) :
    F C r (fun S T => w S T + v S T) = F C r w + F C r v := by
  simp only [F, ← Finset.sum_add_distrib, ← add_smul, add_mul]

lemma F_sub (w v : Finset (Fin (2 * n)) → Finset (Fin (2 * n)) → ℂ) :
    F C r (fun S T => w S T - v S T) = F C r w - F C r v := by
  simp only [F, ← Finset.sum_sub_distrib, ← sub_smul, sub_mul]

lemma F_smul (a : ℂ) (w : Finset (Fin (2 * n)) → Finset (Fin (2 * n)) → ℂ) :
    F C r (fun S T => a * w S T) = a • F C r w := by
  simp only [F, Finset.smul_sum, smul_smul, mul_assoc]

lemma ind_mul (S T : Finset (Fin (2 * n))) (m : Pair n) :
    (if (m.1.1 ∈ S ∧ m.1.2 ∈ S) then (1 : ℂ) else 0) *
      (if (m.1.1 ∈ T ∧ m.1.2 ∈ T) then (1 : ℂ) else 0) =
    if (m.1.1 ∈ S ∩ T ∧ m.1.2 ∈ S ∩ T) then 1 else 0 := by
  simp only [Finset.mem_inter]
  split_ifs <;> simp_all

lemma N_eq (S T : Finset (Fin (2 * n))) :
    ∑ m : Pair n, (if (m.1.1 ∈ S ∧ m.1.2 ∈ S) then (1 : ℂ) else 0) *
      (if (m.1.1 ∈ T ∧ m.1.2 ∈ T) then (1 : ℂ) else 0) = (((S ∩ T).card.choose 2 : ℕ) : ℂ) := by
  simp_rw [ind_mul]
  rw [Finset.sum_boole, pairsIn_card]

lemma I1 : coefHam C (coefMatrix C (quartic C r) * coefMatrix C (quartic C r)) =
    F C r (fun S T => (((S ∩ T).card.choose 2 : ℕ) : ℂ)) := by
  set κ : Pair n → Pair n → ℂ := fun p t =>
    ∑ S ∈ QS n, (r S : ℂ) * normTrace n (mono C S * qOp C p * qOp C t) with hκdef
  have hκ : ∀ p t, ((coefMatrix C (quartic C r) p t : ℝ) : ℂ) = κ p t := coef_entry C r
  have step1 : coefHam C (coefMatrix C (quartic C r) * coefMatrix C (quartic C r)) =
      ∑ m : Pair n, (∑ p, κ p m • qOp C p) * (∑ t, κ m t • qOp C t) := by
    simp only [coefHam, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, hκ,
      Finset.sum_smul, Finset.sum_mul_sum, smul_mul_smul_comm]
    calc ∑ p, ∑ t, ∑ m, (κ p m * κ m t) • (qOp C p * qOp C t)
        = ∑ p, ∑ m, ∑ t, (κ p m * κ m t) • (qOp C p * qOp C t) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hY : ∀ m : Pair n, ∑ t, κ m t • qOp C t = ∑ T ∈ QS n, (r T : ℂ) •
      (if (m.1.1 ∈ T ∧ m.1.2 ∈ T) then mono C T * qOp C m else 0) := by
    intro m
    simp only [hκdef, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [← sum_t C T (card_of_mem hT) m, Finset.smul_sum]
  have hY' : ∀ m : Pair n, ∑ p, κ p m • qOp C p = ∑ S ∈ QS n, (r S : ℂ) •
      (if (m.1.1 ∈ S ∧ m.1.2 ∈ S) then qOp C m * mono C S else 0) := by
    intro m
    simp only [hκdef, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [← sum_p C S (card_of_mem hS) m, Finset.smul_sum]
  have hprod : ∀ (m : Pair n) (S T : Finset (Fin (2 * n))), S ∈ QS n → T ∈ QS n →
      (if (m.1.1 ∈ S ∧ m.1.2 ∈ S) then qOp C m * mono C S else 0) *
        (if (m.1.1 ∈ T ∧ m.1.2 ∈ T) then mono C T * qOp C m else 0) =
      ((if (m.1.1 ∈ S ∧ m.1.2 ∈ S) then (1 : ℂ) else 0) *
        (if (m.1.1 ∈ T ∧ m.1.2 ∈ T) then (1 : ℂ) else 0)) • (mono C S * mono C T) := by
    intro m S T hS hT
    by_cases h1 : (m.1.1 ∈ S ∧ m.1.2 ∈ S)
    · by_cases h2 : (m.1.1 ∈ T ∧ m.1.2 ∈ T)
      · rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2, mul_one, one_smul,
          q_mono_comm C S (card_of_mem hS) m h1.1 h1.2, Matrix.mul_assoc,
          ← Matrix.mul_assoc (qOp C m), q_mono_comm C T (card_of_mem hT) m h2.1 h2.2,
          Matrix.mul_assoc, q_sq, Matrix.mul_one]
      · simp [h2]
    · simp [h1]
  rw [step1]
  simp_rw [hY, hY']
  calc ∑ m : Pair n, (∑ S ∈ QS n, (r S : ℂ) •
        (if (m.1.1 ∈ S ∧ m.1.2 ∈ S) then qOp C m * mono C S else 0)) *
        (∑ T ∈ QS n, (r T : ℂ) •
        (if (m.1.1 ∈ T ∧ m.1.2 ∈ T) then mono C T * qOp C m else 0))
      = ∑ m : Pair n, ∑ S ∈ QS n, ∑ T ∈ QS n,
          (((if (m.1.1 ∈ S ∧ m.1.2 ∈ S) then (1 : ℂ) else 0) *
            (if (m.1.1 ∈ T ∧ m.1.2 ∈ T) then (1 : ℂ) else 0)) * ((r S : ℂ) * (r T : ℂ))) •
            (mono C S * mono C T) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun T hT => ?_
        rw [smul_mul_smul_comm, hprod m S T hS hT, smul_smul, mul_comm ((r S : ℂ) * _)]
    _ = ∑ S ∈ QS n, ∑ m : Pair n, ∑ T ∈ QS n,
          (((if (m.1.1 ∈ S ∧ m.1.2 ∈ S) then (1 : ℂ) else 0) *
            (if (m.1.1 ∈ T ∧ m.1.2 ∈ T) then (1 : ℂ) else 0)) * ((r S : ℂ) * (r T : ℂ))) •
            (mono C S * mono C T) := Finset.sum_comm
    _ = ∑ S ∈ QS n, ∑ T ∈ QS n, ∑ m : Pair n,
          (((if (m.1.1 ∈ S ∧ m.1.2 ∈ S) then (1 : ℂ) else 0) *
            (if (m.1.1 ∈ T ∧ m.1.2 ∈ T) then (1 : ℂ) else 0)) * ((r S : ℂ) * (r T : ℂ))) •
            (mono C S * mono C T) := Finset.sum_congr rfl fun S _ => Finset.sum_comm
    _ = F C r (fun S T => (((S ∩ T).card.choose 2 : ℕ) : ℂ)) := by
        simp only [F]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.sum_smul, ← Finset.sum_mul, N_eq]

lemma I3 : quartic C r * quartic C r = F C r (fun _ _ => 1) := by
  rw [quartic_eq, Finset.sum_mul_sum]
  simp only [F, one_mul, smul_mul_smul_comm]

lemma I3' : quartic C r * quartic C r = ∑ S ∈ QS n, ∑ T ∈ QS n,
    ((r S : ℂ) * (r T : ℂ)) • prodL C (S.sort (· ≤ ·) ++ T.sort (· ≤ ·)) := by
  rw [I3]; simp only [F, one_mul, prodL_append, mono]

lemma I2 : F C r (fun S T => if S = T then 1 else 0) =
    (∑ S ∈ QS n, (r S : ℂ) * (r S : ℂ)) • (1 : Op n) := by
  simp only [F, ite_mul, one_mul, zero_mul, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [if_pos hS, mono_sq C S (card_of_mem hS)]

lemma normTrace_mm (S T : Finset (Fin (2 * n))) (hS : S.card = 4) :
    normTrace n (mono C S * mono C T) = if S = T then 1 else 0 := by
  split_ifs with h
  · subst h; rw [mono_sq C S hS, normTrace_one]
  · rw [mono, mono, ← prodL_append, normTrace, trace_prodL_eq_zero, mul_zero]
    have : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∈ T ∧ i ∉ S) := by
      by_contra hc
      push Not at hc
      exact h (Finset.ext fun i => ⟨(hc i).1, (hc i).2⟩)
    obtain ⟨i, hi⟩ := this
    refine ⟨i, ?_⟩
    rw [List.count_append, count_sort, count_sort]
    rcases hi with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]

lemma I7 : normTrace n (quartic C r * quartic C r) = ∑ S ∈ QS n, (r S : ℂ) * (r S : ℂ) := by
  rw [I3, F, normTrace_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [normTrace_sum]
  simp only [normTrace_smul, one_mul, normTrace_mm C _ _ (card_of_mem hS), mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, if_pos hS]

lemma I4 : degPart C 4 (quartic C r * quartic C r) =
    F C r (fun S T => if (S ∩ T).card = 2 then 1 else 0) := by
  have hm : ∀ U, monomial C U = mono C U := fun _ => rfl
  rw [I3']
  simp only [degPart, hm, Finset.mul_sum, mul_smul_comm, normTrace_sum, normTrace_smul,
    Finset.sum_smul]
  simp only [mul_smul]
  rw [Finset.sum_comm]
  simp only [F]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T hT => ?_
  simp only [← Finset.smul_sum]
  erw [exp4 C (S.sort (· ≤ ·) ++ T.sort (· ≤ ·))]
  have hc := cond4 S T (card_of_mem hS) (card_of_mem hT) (S.sort (· ≤ ·) ++ T.sort (· ≤ ·))
    (fun i => by rw [List.count_append, count_sort, count_sort])
  by_cases h2 : (S ∩ T).card = 2
  · rw [if_pos (hc.2 h2), if_pos h2, smul_smul, one_mul, prodL_append, mul_comm]; rfl
  · rw [if_neg (fun h => h2 (hc.1 h)), if_neg h2]; simp


noncomputable def Ri (i : Fin (2 * n)) : Op n :=
  ∑ S ∈ QS n, (((if i ∈ S then r S else 0 : ℝ)) : ℂ) • mono C S

lemma sum_ind (S : Finset (Fin (2 * n))) (x : ℂ) :
    ∑ i : Fin (2 * n), (if i ∈ S then x else 0) = (S.card : ℂ) * x := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

lemma I6 : ∑ i, Ri C r i = (4 : ℂ) • quartic C r := by
  simp only [Ri]
  rw [Finset.sum_comm, quartic_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [← Finset.sum_smul, smul_smul]
  congr 1
  have : ∀ i, ((if i ∈ S then r S else 0 : ℝ) : ℂ) = if i ∈ S then (r S : ℂ) else 0 :=
    fun i => by split_ifs <;> simp
  simp_rw [this]
  rw [sum_ind, card_of_mem hS]; norm_num

lemma I5 : ∑ i, Ri C r i * Ri C r i = F C r (fun S T => ((S ∩ T).card : ℂ)) := by
  have hcoef : ∀ S T : Finset (Fin (2 * n)), ∑ i : Fin (2 * n),
      ((((if i ∈ S then r S else 0 : ℝ)) : ℂ) * (((if i ∈ T then r T else 0 : ℝ)) : ℂ)) =
      ((S ∩ T).card : ℂ) * ((r S : ℂ) * (r T : ℂ)) := by
    intro S T
    have : ∀ i : Fin (2 * n), ((((if i ∈ S then r S else 0 : ℝ)) : ℂ) *
        (((if i ∈ T then r T else 0 : ℝ)) : ℂ)) =
        if i ∈ S ∩ T then ((r S : ℂ) * (r T : ℂ)) else 0 := by
      intro i
      by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> simp [h1, h2]
    simp_rw [this]
    exact sum_ind _ _
  simp only [Ri, Finset.sum_mul_sum, smul_mul_smul_comm]
  calc ∑ i : Fin (2 * n), ∑ S ∈ QS n, ∑ T ∈ QS n,
        ((((if i ∈ S then r S else 0 : ℝ)) : ℂ) * (((if i ∈ T then r T else 0 : ℝ)) : ℂ)) •
          (mono C S * mono C T)
      = ∑ S ∈ QS n, ∑ i : Fin (2 * n), ∑ T ∈ QS n,
        ((((if i ∈ S then r S else 0 : ℝ)) : ℂ) * (((if i ∈ T then r T else 0 : ℝ)) : ℂ)) •
          (mono C S * mono C T) := Finset.sum_comm
    _ = ∑ S ∈ QS n, ∑ T ∈ QS n, ∑ i : Fin (2 * n),
        ((((if i ∈ S then r S else 0 : ℝ)) : ℂ) * (((if i ∈ T then r T else 0 : ℝ)) : ℂ)) •
          (mono C S * mono C T) := Finset.sum_congr rfl fun S _ => Finset.sum_comm
    _ = _ := by
        simp only [F]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.sum_smul, hcoef]

lemma sigma_sq : sigma n (quartic C r) ^ 2 = ∑ S ∈ QS n, r S * r S := by
  have h : (normTrace n (quartic C r * quartic C r)).re = ∑ S ∈ QS n, r S * r S := by
    rw [I7, Complex.re_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [sigma, h, Real.sq_sqrt (Finset.sum_nonneg fun S _ => mul_self_nonneg _)]

lemma even_cases (S T : Finset (Fin (2 * n))) (hS : S.card = 4) (hT : T.card = 4)
    (he : Even (S ∩ T).card) :
    ((S ∩ T).card = 0 ∧ S ≠ T) ∨ ((S ∩ T).card = 2 ∧ S ≠ T) ∨ ((S ∩ T).card = 4 ∧ S = T) := by
  have hle : (S ∩ T).card ≤ 4 := hS ▸ Finset.card_le_card Finset.inter_subset_left
  have h4 : S = T ↔ (S ∩ T).card = 4 := by
    constructor
    · rintro rfl; rw [Finset.inter_self, hS]
    · intro hk
      have e1 : S ∩ T = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have e2 : S ∩ T = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      rw [← e1, e2]
  obtain ⟨m, hm⟩ := he
  rcases (by omega : (S ∩ T).card = 0 ∨ (S ∩ T).card = 2 ∨ (S ∩ T).card = 4) with h | h | h
  · exact Or.inl ⟨h, fun e => by have := h4.1 e; omega⟩
  · exact Or.inr (Or.inl ⟨h, fun e => by have := h4.1 e; omega⟩)
  · exact Or.inr (Or.inr ⟨h, h4.2 h⟩)

lemma herm_comb (f : Finset (Fin (2 * n)) → ℝ) :
    (∑ S ∈ QS n, ((f S : ℝ) : ℂ) • mono C S)ᴴ = ∑ S ∈ QS n, ((f S : ℝ) : ℂ) • mono C S := by
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [conjTranspose_smul, mono_herm C S (card_of_mem hS)]
  simp

end QG390L41

open QuarticGauss390.EigenBound QG390L41 in
theorem solution {n : ℕ} (hn : 2 ≤ n) (C : CAR n) (r : Finset (Fin (2 * n)) → ℝ) :
    let R := quartic C r
    let Cm := coefMatrix C R
    let s := sigma n R
    coefHam C (Cm * Cm) = ((6 * s ^ 2 : ℝ) : ℂ) • (1 : Op n) + degPart C 4 (R * R) ∧
    (((n : ℂ) / 4) • coefHam C (Cm * Cm) - ((n * s ^ 2 : ℝ) : ℂ) • (1 : Op n) -
      R * R).PosSemidef := by
  intro R Cm s
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hs2 : ((s ^ 2 : ℝ) : ℂ) = ∑ S ∈ QS n, (r S : ℂ) * (r S : ℂ) := by
    simp only [s, R]; rw [sigma_sq]; push_cast; rfl
  have hδ : ((s ^ 2 : ℝ) : ℂ) • (1 : Op n) = F C r (fun S T => if S = T then 1 else 0) := by
    rw [I2, hs2]
  have hsymδ : ∀ S T : Finset (Fin (2 * n)),
      (if S = T then (1 : ℂ) else 0) = if T = S then 1 else 0 := by
    intro S T; by_cases h : S = T
    · simp [h]
    · simp [h, Ne.symm h]
  constructor
  · show coefHam C (Cm * Cm) = ((6 * s ^ 2 : ℝ) : ℂ) • (1 : Op n) + degPart C 4 (R * R)
    rw [show ((6 * s ^ 2 : ℝ) : ℂ) • (1 : Op n) = (6 : ℂ) • (((s ^ 2 : ℝ) : ℂ) • (1 : Op n)) by
      rw [smul_smul]; push_cast; rfl, hδ, ← F_smul]
    simp only [Cm, R]
    rw [I1, I4, ← F_add, ← sub_eq_zero, ← F_sub]
    apply F_odd
    · intro S T
      rw [Finset.inter_comm, hsymδ]
    · intro S hS T hT he
      rcases even_cases S T (card_of_mem hS) (card_of_mem hT) he with
        ⟨hk, hne⟩ | ⟨hk, hne⟩ | ⟨hk, heq⟩
      · rw [hk, if_neg hne]; norm_num
      · rw [hk, if_neg hne]; norm_num
      · rw [hk, if_pos heq, show Nat.choose 4 2 = 6 from rfl]; norm_num
  · set a : ℂ := (((2 : ℝ) / n : ℝ) : ℂ) with ha
    have ha' : a = 2 / (n : ℂ) := by rw [ha]; push_cast; rfl
    set X : Fin (2 * n) → Op n := fun i => Ri C r i - a • R with hX
    have hRh : Rᴴ = R := herm_comb C r
    have hXh : ∀ i, (X i)ᴴ = X i := by
      intro i
      simp only [hX, conjTranspose_sub, conjTranspose_smul, hRh]
      rw [show (Ri C r i)ᴴ = Ri C r i from herm_comb C _]
      simp [ha]
    have hexp : ∀ i, X i * X i = Ri C r i * Ri C r i - a • (Ri C r i * R) - a • (R * Ri C r i) +
        (a * a) • (R * R) := by
      intro i
      simp only [hX, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
      abel
    have hsumX : ∑ i, X i * X i = F C r (fun S T => ((S ∩ T).card : ℂ) - 8 / n * 1) := by
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, I6, I5,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_mul_assoc, mul_smul_comm,
        F_sub, F_smul, ← I3]
      simp only [R]
      rw [← Nat.cast_smul_eq_nsmul ℂ]
      simp only [smul_smul]
      have : ((2 * n : ℕ) : ℂ) * (a * a) = a * 4 + a * 4 - 8 / n := by
        rw [ha']; push_cast; field_simp; ring
      rw [this, sub_smul, add_smul]
      abel
    have htarget : ((n : ℂ) / 4) • coefHam C (Cm * Cm) - ((n * s ^ 2 : ℝ) : ℂ) • (1 : Op n) -
        R * R = ((n : ℂ) / 8) • ∑ i, X i * X i := by
      rw [show ((n * s ^ 2 : ℝ) : ℂ) • (1 : Op n) = (n : ℂ) • (((s ^ 2 : ℝ) : ℂ) • (1 : Op n)) by
        rw [smul_smul]; push_cast; rfl, hδ, hsumX]
      simp only [Cm, R]
      rw [I1, I3, ← F_smul, ← F_smul, ← F_smul, ← F_sub, ← F_sub, ← sub_eq_zero, ← F_sub]
      apply F_odd
      · intro S T
        rw [Finset.inter_comm, hsymδ]
      · intro S hS T hT he
        rcases even_cases S T (card_of_mem hS) (card_of_mem hT) he with
          ⟨hk, hne⟩ | ⟨hk, hne⟩ | ⟨hk, heq⟩
        · rw [hk, if_neg hne]; field_simp; norm_num
        · rw [hk, if_neg hne]; field_simp; norm_num; ring
        · rw [hk, if_pos heq, show Nat.choose 4 2 = 6 from rfl]; field_simp; norm_num; ring
    rw [htarget]
    have hpos : (0 : ℂ) ≤ (n : ℂ) / 8 := by
      rw [show (n : ℂ) / 8 = (((n : ℝ) / 8 : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.zero_le_real.2 (by positivity)
    refine PosSemidef.smul ?_ hpos
    refine posSemidef_sum _ fun i _ => ?_
    have := posSemidef_conjTranspose_mul_self (X i)
    rwa [hXh i] at this
