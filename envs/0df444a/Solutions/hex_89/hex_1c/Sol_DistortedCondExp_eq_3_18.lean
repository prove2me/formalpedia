-- Prove2me | solution 1 for DistortedCondExp.eq_3_18
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T17:25:12.804167+00:00
-- url     : https://prove2.me/submissions/9f86eccf-ea96-493e-afa6-81c7a6e5c153

import Mathlib
import Definitions.hex_f3.hex_71.Def_DistortedCondExp_Distortion
import Definitions.hex_cc.hex_c3.Def_DistortedCondExp_Tree
import Definitions.hex_b3.hex_04.Def_DistortedCondExp_Dynamic
import Theorems.hex_4f.hex_f0.Thm_DistortedCondExp_q_mem_Ioo

open MeasureTheory Set
open DistortedCondExp

private lemma lev_le {N : ℕ} (i : ℕ) (ω : Path N) : lev i ω ≤ i := by
  unfold lev
  have hsub : (Finset.univ.filter fun m : Fin N => (m : ℕ) < i ∧ ω m = true) ⊆
      Finset.univ.filter fun m : Fin N => (m : ℕ) < i := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    exact hm.1
  calc
    (Finset.univ.filter fun m : Fin N => (m : ℕ) < i ∧ ω m = true).card
        ≤ (Finset.univ.filter fun m : Fin N => (m : ℕ) < i).card := Finset.card_le_card hsub
    _ ≤ (Finset.range i).card := by
      refine Finset.card_le_card_of_injOn (fun m : Fin N => (m : ℕ)) ?_ ?_
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range] at hm ⊢
        exact hm
      · intro m₁ _ m₂ _ h
        exact Fin.ext h
    _ = i := Finset.card_range i

private lemma lev_congr {N : ℕ} {i : ℕ} {ω₁ ω₂ : Path N}
    (h : ∀ m : Fin N, (m : ℕ) < i → ω₁ m = ω₂ m) : lev i ω₁ = lev i ω₂ := by
  unfold lev
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hm, hw⟩ <;> refine ⟨hm, ?_⟩
  · rw [← h m hm]; exact hw
  · rw [h m hm]; exact hw

private lemma lev_succ {N : ℕ} {i : ℕ} (hi : i < N) (ω : Path N) :
    lev (i + 1) ω = lev i ω + if ω ⟨i, hi⟩ = true then 1 else 0 := by
  unfold lev
  by_cases hω : ω ⟨i, hi⟩ = true
  · simp only [hω, ↓reduceIte]
    have hset : (Finset.univ.filter fun m : Fin N => (m : ℕ) < i + 1 ∧ ω m = true) =
        insert ⟨i, hi⟩ (Finset.univ.filter fun m : Fin N => (m : ℕ) < i ∧ ω m = true) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hlt, hw⟩
        by_cases hEq : (m : ℕ) = i
        · exact Or.inl hEq
        · exact Or.inr ⟨by omega, hw⟩
      · rintro (hEq | ⟨hlt, hw⟩)
        · refine ⟨by omega, ?_⟩
          have : m = ⟨i, hi⟩ := Fin.ext hEq
          rw [this]; exact hω
        · exact ⟨by omega, hw⟩
    have hnotmem : (⟨i, hi⟩ : Fin N) ∉
        Finset.univ.filter fun m : Fin N => (m : ℕ) < i ∧ ω m = true := by
      simp
    rw [hset, Finset.card_insert_of_notMem hnotmem]
  · rw [if_neg hω, add_zero]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hw⟩
      refine ⟨?_, hw⟩
      by_contra hge
      have hEq : m = ⟨i, hi⟩ := Fin.ext (show (m : ℕ) = i by omega)
      rw [hEq] at hw
      exact hω hw
    · rintro ⟨hlt, hw⟩
      exact ⟨by omega, hw⟩

private def prefixWeight (r : ℕ → ℕ → ℝ) {N : ℕ} (i : ℕ) (ω : Path N) : ℝ :=
  ∏ m ∈ Finset.univ.filter (fun m : Fin N => (m : ℕ) < i),
    if ω m = true then r m (lev m ω) else 1 - r m (lev m ω)

private lemma prefixWeight_succ {N : ℕ} (r : ℕ → ℕ → ℝ) {i : ℕ} (hi : i < N) (ω : Path N) :
    prefixWeight r (i + 1) ω =
      prefixWeight r i ω * (if ω ⟨i, hi⟩ = true then r i (lev i ω) else 1 - r i (lev i ω)) := by
  unfold prefixWeight
  have hset : (Finset.univ.filter fun m : Fin N => (m : ℕ) < i + 1) =
      insert ⟨i, hi⟩ (Finset.univ.filter fun m : Fin N => (m : ℕ) < i) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨i, hi⟩ : Fin N) ∉ Finset.univ.filter fun m : Fin N => (m : ℕ) < i := by
    simp
  rw [hset, Finset.prod_insert hnotmem, mul_comm]

private lemma prefixWeight_congr {N : ℕ} (r : ℕ → ℕ → ℝ) {i : ℕ} {ω₁ ω₂ : Path N}
    (h : ∀ m : Fin N, (m : ℕ) < i → ω₁ m = ω₂ m) :
    prefixWeight r i ω₁ = prefixWeight r i ω₂ := by
  unfold prefixWeight
  refine Finset.prod_congr rfl fun m hm => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  rw [h m hm, lev_congr (fun m' hm' => h m' (lt_trans hm' hm))]

private lemma prefixWeight_N {N : ℕ} (r : ℕ → ℕ → ℝ) (ω : Path N) :
    prefixWeight r N ω = pathWeight r ω := by
  unfold prefixWeight pathWeight
  have hset : (Finset.univ.filter fun m : Fin N => (m : ℕ) < N) = Finset.univ := by
    ext m
    simp
  rw [hset]

private lemma histAtom_N {N : ℕ} (ω : Path N) : histAtom N ω = {ω} := by
  ext ω'
  simp only [histAtom, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · intro h
    funext m
    exact h m m.isLt
  · rintro rfl m _
    rfl

private lemma histAtom_split {N : ℕ} {i : ℕ} (hi : i < N) (ω : Path N) :
    histAtom i ω =
      histAtom (i + 1) (Function.update ω ⟨i, hi⟩ true) ∪
      histAtom (i + 1) (Function.update ω ⟨i, hi⟩ false) := by
  ext ω'
  simp only [histAtom, mem_union, mem_ofPred_eq]
  constructor
  · intro h
    cases hval : ω' ⟨i, hi⟩
    · right
      intro m hm
      by_cases hEq : m = ⟨i, hi⟩
      · subst hEq; simp [hval]
      · have hlt : (m : ℕ) < i := by
          have : (m : ℕ) ≠ i := fun heq => hEq (Fin.ext heq)
          omega
        simp [Function.update, hEq, h m hlt]
    · left
      intro m hm
      by_cases hEq : m = ⟨i, hi⟩
      · subst hEq; simp [hval]
      · have hlt : (m : ℕ) < i := by
          have : (m : ℕ) ≠ i := fun heq => hEq (Fin.ext heq)
          omega
        simp [Function.update, hEq, h m hlt]
  · rintro (h | h) m hm
    · have hne : m ≠ ⟨i, hi⟩ := fun heq => by simp [heq] at hm
      have := h m (Nat.lt_succ_of_lt hm)
      simpa [Function.update, hne] using this
    · have hne : m ≠ ⟨i, hi⟩ := fun heq => by simp [heq] at hm
      have := h m (Nat.lt_succ_of_lt hm)
      simpa [Function.update, hne] using this

private lemma histAtom_disjoint {N : ℕ} {i : ℕ} (hi : i < N) (ω : Path N) :
    Disjoint
      (histAtom (i + 1) (Function.update ω ⟨i, hi⟩ true))
      (histAtom (i + 1) (Function.update ω ⟨i, hi⟩ false)) := by
  rw [Set.disjoint_left]
  intro ω' h1 h2
  have ht := h1 ⟨i, hi⟩ (Nat.lt_succ_self i)
  have hf := h2 ⟨i, hi⟩ (Nat.lt_succ_self i)
  simp only [Function.update_self] at ht hf
  rw [ht] at hf
  exact Bool.noConfusion hf

private lemma prob_union_disjoint {N : ℕ} (r : ℕ → ℕ → ℝ) {A B : Set (Path N)}
    (h : Disjoint A B) : prob r (A ∪ B) = prob r A + prob r B := by
  unfold prob
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B
  · exact False.elim (Set.disjoint_left.mp h hA hB)
  · simp [hA, hB]
  · simp [hA, hB]
  · simp [hA, hB]

private lemma prob_singleton {N : ℕ} (r : ℕ → ℕ → ℝ) (ω : Path N) :
    prob r {ω} = pathWeight r ω := by
  unfold prob
  simp only [Finset.sum_filter, mem_singleton_iff]
  simp

private lemma prob_histAtom {N : ℕ} (r : ℕ → ℕ → ℝ) :
    ∀ d, d ≤ N → ∀ ω : Path N, prob r (histAtom (N - d) ω) = prefixWeight r (N - d) ω := by
  intro d
  induction d with
  | zero =>
    intro _ ω
    simp only [Nat.sub_zero]
    rw [histAtom_N, prob_singleton, prefixWeight_N]
  | succ d ih =>
    intro hd ω
    have hi : N - (d + 1) < N := by omega
    have hsucc : N - (d + 1) + 1 = N - d := by omega
    rw [histAtom_split hi ω, prob_union_disjoint r (histAtom_disjoint hi ω)]
    rw [hsucc, ih (by omega), ih (by omega), ← hsucc]
    rw [prefixWeight_succ r hi, prefixWeight_succ r hi]
    simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true]
    have hcongrT : ∀ m : Fin N, (m : ℕ) < N - (d + 1) →
        Function.update ω ⟨N - (d + 1), hi⟩ true m = ω m := by
      intro m hm
      have hne : m ≠ ⟨N - (d + 1), hi⟩ := fun heq => by simp [heq] at hm
      simp [hne]
    have hcongrF : ∀ m : Fin N, (m : ℕ) < N - (d + 1) →
        Function.update ω ⟨N - (d + 1), hi⟩ false m = ω m := by
      intro m hm
      have hne : m ≠ ⟨N - (d + 1), hi⟩ := fun heq => by simp [heq] at hm
      simp [hne]
    rw [prefixWeight_congr r hcongrT, prefixWeight_congr r hcongrF,
      lev_congr hcongrT, lev_congr hcongrF]
    ring

private lemma prob_histAtom_of_le {N : ℕ} (r : ℕ → ℕ → ℝ) {i : ℕ} (hi : i ≤ N) (ω : Path N) :
    prob r (histAtom i ω) = prefixWeight r i ω := by
  have hEq : N - (N - i) = i := by omega
  rw [← hEq, prob_histAtom r (N - i) (Nat.sub_le N i) ω]

private lemma prob_univ {N : ℕ} (r : ℕ → ℕ → ℝ) : prob r (Set.univ : Set (Path N)) = 1 := by
  have h0 : histAtom 0 (fun _ : Fin N => false) = Set.univ := by
    ext ω
    simp [histAtom]
  rw [← h0, prob_histAtom_of_le r (Nat.zero_le N)]
  unfold prefixWeight
  have hfilt : (Finset.univ.filter fun m : Fin N => (m : ℕ) < 0) = ∅ := by
    ext m; simp
  rw [hfilt, Finset.prod_empty]

private lemma prob_empty {N : ℕ} (r : ℕ → ℕ → ℝ) : prob r (∅ : Set (Path N)) = 0 := by
  unfold prob
  simp only [Finset.sum_filter]
  simp

private def pref {N : ℕ} {i : ℕ} (hi : i ≤ N) (ω : Path N) : Fin i → Bool :=
  fun m => ω ⟨m, lt_of_lt_of_le m.isLt hi⟩

private def padPath (N : ℕ) (i : ℕ) (π : Fin i → Bool) : Path N :=
  fun m => if h : (m : ℕ) < i then π ⟨m, h⟩ else false

private lemma pref_eq_iff_mem_histAtom {N : ℕ} {i : ℕ} (hi : i ≤ N) (π : Fin i → Bool)
    (ω : Path N) : pref hi ω = π ↔ ω ∈ histAtom i (padPath N i π) := by
  constructor
  · intro h m hm
    have := congrFun h ⟨m, hm⟩
    simpa [pref, padPath, hm] using this
  · intro h
    funext m
    have := h ⟨m, lt_of_lt_of_le m.isLt hi⟩ m.isLt
    simpa [pref, padPath, m.isLt] using this

private lemma prob_lev_and_up {N : ℕ} (r : ℕ → ℕ → ℝ) {i : ℕ} (hi : i < N) (j : ℕ) :
    prob r {ω : Path N | lev i ω = j ∧ ω ⟨i, hi⟩ = true} =
      r i j * prob r {ω : Path N | lev i ω = j} := by
  classical
  have hi_le : i ≤ N := le_of_lt hi
  have hL : prob r {ω : Path N | lev i ω = j ∧ ω ⟨i, hi⟩ = true} =
      ∑ π ∈ Finset.univ.filter (fun π : Fin i → Bool => lev i (padPath N i π) = j),
        prob r (histAtom (i + 1) (Function.update (padPath N i π) ⟨i, hi⟩ true)) := by
    unfold prob
    simp only [Finset.sum_filter]
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := pref hi_le)]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hπ : lev i (padPath N i π) = j
    · simp only [hπ, ↓reduceIte]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hpref : pref hi_le ω = π
      · have hmem_i : ω ∈ histAtom i (padPath N i π) := (pref_eq_iff_mem_histAtom hi_le π ω).mp hpref
        have hlev : lev i ω = j := by rw [lev_congr hmem_i, hπ]
        have hiff : ω ∈ histAtom (i + 1) (Function.update (padPath N i π) ⟨i, hi⟩ true) ↔
            ω ⟨i, hi⟩ = true := by
          constructor
          · intro h
            have := h ⟨i, hi⟩ (Nat.lt_succ_self i)
            simpa [Function.update_self] using this
          · intro hup m hm
            by_cases hEq : m = ⟨i, hi⟩
            · subst hEq; simp [hup]
            · have hlt : (m : ℕ) < i := by
                have : (m : ℕ) ≠ i := fun heq => hEq (Fin.ext heq)
                omega
              simp [Function.update, hEq, hmem_i m hlt]
        simp [hpref, hlev, hiff]
      · have hnotmem : ω ∉ histAtom (i + 1) (Function.update (padPath N i π) ⟨i, hi⟩ true) := by
          intro hmem
          apply hpref
          rw [pref_eq_iff_mem_histAtom hi_le π ω]
          intro m hm
          have hne : m ≠ ⟨i, hi⟩ := fun heq => by simp [heq] at hm
          have := hmem m (Nat.lt_succ_of_lt hm)
          simpa [Function.update, hne] using this
        simp [hpref, hnotmem]
    · simp only [hπ, ↓reduceIte]
      refine Finset.sum_eq_zero fun ω hω => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      have hmem_i : ω ∈ histAtom i (padPath N i π) := (pref_eq_iff_mem_histAtom hi_le π ω).mp hω
      have hne : lev i ω ≠ j := by rw [lev_congr hmem_i]; exact hπ
      simp [hne]
  have hR : prob r {ω : Path N | lev i ω = j} =
      ∑ π ∈ Finset.univ.filter (fun π : Fin i → Bool => lev i (padPath N i π) = j),
        prob r (histAtom i (padPath N i π)) := by
    unfold prob
    simp only [Finset.sum_filter]
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := pref hi_le)]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hπ : lev i (padPath N i π) = j
    · simp only [hπ, ↓reduceIte]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hpref : pref hi_le ω = π
      · have hmem_i : ω ∈ histAtom i (padPath N i π) := (pref_eq_iff_mem_histAtom hi_le π ω).mp hpref
        have hlev : lev i ω = j := by rw [lev_congr hmem_i, hπ]
        simp [hpref, hmem_i, hlev]
      · have hnotmem : ω ∉ histAtom i (padPath N i π) := by
          rwa [← pref_eq_iff_mem_histAtom hi_le π ω]
        simp [hpref, hnotmem]
    · simp only [hπ, ↓reduceIte]
      refine Finset.sum_eq_zero fun ω hω => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      have hmem_i : ω ∈ histAtom i (padPath N i π) := (pref_eq_iff_mem_histAtom hi_le π ω).mp hω
      have hne : lev i ω ≠ j := by rw [lev_congr hmem_i]; exact hπ
      simp [hne]
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π hπ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
  rw [prob_histAtom_of_le r (by omega), prob_histAtom_of_le r hi_le,
    prefixWeight_succ r hi]
  simp only [Function.update_self, ↓reduceIte]
  have hcongr : ∀ m : Fin N, (m : ℕ) < i →
      Function.update (padPath N i π) ⟨i, hi⟩ true m = padPath N i π m := by
    intro m hm
    have hne : m ≠ ⟨i, hi⟩ := fun heq => by simp [heq] at hm
    simp [hne]
  rw [prefixWeight_congr r hcongr, lev_congr hcongr, hπ, mul_comm]

private lemma prob_lev_ge_succ {N : ℕ} (r : ℕ → ℕ → ℝ) {i : ℕ} (hi : i < N) (j : ℕ) :
    prob r {ω : Path N | j + 1 ≤ lev (i + 1) ω} =
      prob r {ω : Path N | j + 1 ≤ lev i ω} +
        r i j * (prob r {ω : Path N | j ≤ lev i ω} - prob r {ω : Path N | j + 1 ≤ lev i ω}) := by
  have hsplit : {ω : Path N | j + 1 ≤ lev (i + 1) ω} =
      {ω : Path N | j + 1 ≤ lev i ω} ∪ {ω : Path N | lev i ω = j ∧ ω ⟨i, hi⟩ = true} := by
    ext ω
    simp only [mem_union, mem_ofPred_eq]
    rw [lev_succ hi ω]
    cases hval : ω ⟨i, hi⟩
    · simp
    · simp; omega
  have hdisj : Disjoint
      {ω : Path N | j + 1 ≤ lev i ω}
      {ω : Path N | lev i ω = j ∧ ω ⟨i, hi⟩ = true} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [mem_ofPred_eq] at h1 h2
    omega
  have hdiff : prob r {ω : Path N | lev i ω = j} =
      prob r {ω : Path N | j ≤ lev i ω} - prob r {ω : Path N | j + 1 ≤ lev i ω} := by
    have hsplit2 : {ω : Path N | j ≤ lev i ω} =
        {ω : Path N | lev i ω = j} ∪ {ω : Path N | j + 1 ≤ lev i ω} := by
      ext ω
      simp only [mem_union, mem_ofPred_eq]
      omega
    have hdisj2 : Disjoint {ω : Path N | lev i ω = j} {ω : Path N | j + 1 ≤ lev i ω} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [mem_ofPred_eq] at h1 h2
      omega
    have hadd : prob r {ω : Path N | j ≤ lev i ω} =
        prob r {ω : Path N | lev i ω = j} + prob r {ω : Path N | j + 1 ≤ lev i ω} := by
      rw [hsplit2, prob_union_disjoint r hdisj2]
    linarith
  rw [hsplit, prob_union_disjoint r hdisj, prob_lev_and_up r hi j, hdiff]

private lemma X_ge_iff_lev_ge {N : ℕ} {x p : ℕ → ℕ → ℝ} (htree : IsBinomialTree N x p)
    {n k : ℕ} (hn : n ≤ N) (hk : k ≤ n) (ω : Path N) :
    x n k ≤ X x n ω ↔ k ≤ lev n ω := by
  unfold X
  have hmono := htree.1 n hn
  have hk_mem : k ∈ Iic n := hk
  have hlev_mem : lev n ω ∈ Iic n := lev_le n ω
  exact hmono.le_iff_le hk_mem hlev_mem

private lemma G_eq_prob_lev {N : ℕ} {x p : ℕ → ℕ → ℝ} (htree : IsBinomialTree N x p)
    {n : ℕ} (hn : n ≤ N) (k : ℕ) :
    G N x p n k = prob p {ω : Path N | k ≤ lev n ω} := by
  unfold G
  by_cases hk : k ≤ n
  · simp only [hk, ↓reduceIte]
    congr 1
    ext ω
    exact X_ge_iff_lev_ge htree hn hk ω
  · simp only [hk, ↓reduceIte]
    have hempty : {ω : Path N | k ≤ lev n ω} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      have := lev_le n ω
      omega
    rw [hempty, prob_empty]

private lemma phiExt_zero {N : ℕ} {φ : ℕ → ℝ → ℝ}
    (hφ : ∀ n, 1 ≤ n → n ≤ N → IsDistortion (φ n)) {n : ℕ} (hn : n ≤ N) :
    phiExt φ n 0 = 0 := by
  unfold phiExt
  split_ifs with h0
  · rfl
  · exact (hφ n (by omega) hn).2.2.1

private lemma phiExt_one {N : ℕ} {φ : ℕ → ℝ → ℝ}
    (hφ : ∀ n, 1 ≤ n → n ≤ N → IsDistortion (φ n)) {n : ℕ} (hn : n ≤ N) :
    phiExt φ n 1 = 1 := by
  unfold phiExt
  split_ifs with h0
  · rfl
  · exact (hφ n (by omega) hn).2.2.2

theorem solution (N : ℕ) (x p : ℕ → ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (htree : IsBinomialTree N x p) (hφ : ∀ n, 1 ≤ n → n ≤ N → IsDistortion (φ n))
    (h314 : Cond314 N x p φ) :
    ∀ n, n ≤ N → ∀ k, k ≤ n →
      phiExt φ n (prob p {ω : Path N | x n k ≤ X x n ω}) =
        prob (qPlus N x p φ) {ω : Path N | x n k ≤ X x n ω} := by
  set q := qPlus N x p φ
  have hmain : ∀ n, n ≤ N → ∀ k : ℕ,
      phiExt φ n (G N x p n k) = prob q {ω : Path N | k ≤ lev n ω} := by
    intro n
    induction n with
    | zero =>
      intro _ k
      rw [G_eq_prob_lev htree (Nat.zero_le N) k]
      cases k with
      | zero =>
        have huniv : {ω : Path N | 0 ≤ lev 0 ω} = Set.univ := by ext ω; simp
        rw [huniv, prob_univ, prob_univ, phiExt_one hφ (Nat.zero_le N)]
      | succ k =>
        have hempty : {ω : Path N | k + 1 ≤ lev 0 ω} = ∅ := by
          ext ω
          have := lev_le 0 ω
          simp; omega
        rw [hempty, prob_empty, prob_empty, phiExt_zero hφ (Nat.zero_le N)]
    | succ n ih =>
      intro hn1 k
      have hn : n < N := by omega
      cases k with
      | zero =>
        rw [G_eq_prob_lev htree hn1 0]
        have huniv : {ω : Path N | 0 ≤ lev (n + 1) ω} = Set.univ := by ext ω; simp
        rw [huniv, prob_univ, prob_univ, phiExt_one hφ hn1]
      | succ j =>
        by_cases hj : j ≤ n
        · rw [prob_lev_ge_succ q hn j, ← ih (le_of_lt hn) (j + 1), ← ih (le_of_lt hn) j]
          have hcond := h314 n j hj hn
          have hden : 0 < phiExt φ n (G N x p n j) - phiExt φ n (G N x p n (j + 1)) := by
            linarith
          have hne : phiExt φ n (G N x p n j) - phiExt φ n (G N x p n (j + 1)) ≠ 0 :=
            ne_of_gt hden
          simp only [q, qPlus]
          field_simp [hne]
          ring
        · have hG0 : G N x p (n + 1) (j + 1) = 0 := by
            unfold G
            have hnotle : ¬ (j + 1 ≤ n + 1) := by omega
            simp [hnotle]
          have hempty : {ω : Path N | j + 1 ≤ lev (n + 1) ω} = ∅ := by
            ext ω
            have := lev_le (n + 1) ω
            simp; omega
          rw [hG0, phiExt_zero hφ hn1, hempty, prob_empty]
  intro n hn k hk
  have h1 := hmain n hn k
  rw [G_eq_prob_lev htree hn k] at h1
  have hset : {ω : Path N | x n k ≤ X x n ω} = {ω : Path N | k ≤ lev n ω} := by
    ext ω; exact X_ge_iff_lev_ge htree hn hk ω
  rw [hset]
  exact h1
