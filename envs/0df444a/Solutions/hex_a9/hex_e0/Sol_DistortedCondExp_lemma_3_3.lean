-- Prove2me | solution 1 for DistortedCondExp.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T17:27:19.002593+00:00
-- url     : https://prove2.me/submissions/c35ea48d-3e67-4075-9951-1528bf6d1020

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

private lemma prefixWeight_pos {N : ℕ} {r : ℕ → ℕ → ℝ}
    (hr : ∀ i j, j ≤ i → i < N → 0 < r i j ∧ r i j < 1) (i : ℕ) (ω : Path N) :
    0 < prefixWeight r i ω := by
  unfold prefixWeight
  refine Finset.prod_pos fun m _ => ?_
  have hrm := hr m (lev m ω) (lev_le m ω) m.isLt
  split_ifs
  · exact hrm.1
  · linarith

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

private lemma sum_on_union_disjoint {N : ℕ} (f : Path N → ℝ) {A B : Set (Path N)}
    (h : Disjoint A B) [DecidablePred (· ∈ A ∪ B)] [DecidablePred (· ∈ A)]
    [DecidablePred (· ∈ B)] :
    (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ A ∪ B), f ω) =
      (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ A), f ω) +
      (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ B), f ω) := by
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B
  · exact False.elim (Set.disjoint_left.mp h hA hB)
  · simp [hA, hB]
  · simp [hA, hB]
  · simp [hA, hB]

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

private lemma uLemma_rec (x q : ℕ → ℕ → ℝ) (g : ℝ → ℝ) {n i : ℕ} (hi : i < n) (j : ℕ) :
    uLemma x q g n i j =
      q i j * uLemma x q g n (i + 1) (j + 1) + (1 - q i j) * uLemma x q g n (i + 1) j := by
  unfold uLemma
  have hsub : n - i = (n - (i + 1)) + 1 := by omega
  rw [hsub]
  simp only [uAux]
  have hsub2 : n - (n - (i + 1) + 1) = i := by omega
  rw [hsub2]

open Classical in
theorem solution (N : ℕ) (x p : ℕ → ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (htree : IsBinomialTree N x p) (hφ : ∀ n, 1 ≤ n → n ≤ N → IsDistortion (φ n))
    (h314 : Cond314 N x p φ)
    (g : ℝ → ℝ) (hg : InI g) (n : ℕ) (hn : 0 < n) (hnN : n ≤ N) :
    (∀ i, i ≤ n → ∀ j j', j ≤ j' → j' ≤ i →
      uLemma x (qPlus N x p φ) g n i j ≤ uLemma x (qPlus N x p φ) g n i j') ∧
    (∀ i, i ≤ n → ∀ ω : Path N,
      cexp (qPlus N x p φ) (fun ω' => g (X x n ω')) (histAtom i ω) =
        uLemma x (qPlus N x p φ) g n i (lev i ω)) := by
  set q := qPlus N x p φ
  have hq : ∀ i j, j ≤ i → i < N → 0 < q i j ∧ q i j < 1 :=
    q_mem_Ioo N x p φ htree hφ h314
  constructor
  · have haux : ∀ d, d ≤ n → ∀ j j', j ≤ j' → j' ≤ n - d →
        uAux x q g n d j ≤ uAux x q g n d j' := by
      intro d
      induction d with
      | zero =>
        intro _ j j' hjj' hj'
        simp only [uAux]
        exact hg.2.1 ((htree.1 n hnN).monotoneOn (by simpa using hjj'.trans hj')
          (by simpa using hj') hjj')
      | succ d ih =>
        intro hd j j' hjj' hj'
        have hstep : ∀ k, k + 1 ≤ n - (d + 1) →
            uAux x q g n (d + 1) k ≤ uAux x q g n (d + 1) (k + 1) := by
          intro k hk
          simp only [uAux]
          have hi : n - (d + 1) < N := by omega
          have hq1 := hq (n - (d + 1)) k (by omega) hi
          have hq2 := hq (n - (d + 1)) (k + 1) (by omega) hi
          have hle1 : uAux x q g n d k ≤ uAux x q g n d (k + 1) :=
            ih (by omega) k (k + 1) (Nat.le_succ k) (by omega)
          have hle2 : uAux x q g n d (k + 1) ≤ uAux x q g n d (k + 2) :=
            ih (by omega) (k + 1) (k + 2) (Nat.le_succ _) (by omega)
          have h1 : q (n - (d + 1)) k * uAux x q g n d (k + 1) +
              (1 - q (n - (d + 1)) k) * uAux x q g n d k ≤ uAux x q g n d (k + 1) := by
            nlinarith
          have h2 : uAux x q g n d (k + 1) ≤
              q (n - (d + 1)) (k + 1) * uAux x q g n d (k + 2) +
              (1 - q (n - (d + 1)) (k + 1)) * uAux x q g n d (k + 1) := by
            nlinarith
          exact h1.trans h2
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjj'
        induction m with
        | zero => simp
        | succ m ihm =>
          exact (ihm (by omega) (by omega)).trans (hstep (j + m) (by omega))
    intro i hi j j' hjj' hj'
    unfold uLemma
    exact haux (n - i) (Nat.sub_le n i) j j' hjj' (by omega)
  · have hcexp : ∀ d, d ≤ n → ∀ ω : Path N,
        cexp q (fun ω' => g (X x n ω')) (histAtom (n - d) ω) =
          uLemma x q g n (n - d) (lev (n - d) ω) := by
      intro d
      induction d with
      | zero =>
        intro _ ω
        simp only [Nat.sub_zero]
        unfold uLemma
        simp only [Nat.sub_self, uAux]
        unfold cexp
        simp only [Finset.sum_filter]
        have hsum : (∑ ω' : Path N, if ω' ∈ histAtom n ω then pathWeight q ω' * g (X x n ω') else 0) =
            prob q (histAtom n ω) * g (X x n ω) := by
          unfold prob
          simp only [Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ω' _ => ?_
          split_ifs with hω'
          · rw [X, X, lev_congr hω']
          · simp
        have hpos : 0 < prob q (histAtom n ω) := by
          have hEq : N - (N - n) = n := by omega
          rw [← hEq, prob_histAtom q (N - n) (Nat.sub_le N n) ω, hEq]
          exact prefixWeight_pos hq n ω
        rw [hsum, mul_div_cancel_left₀ _ (ne_of_gt hpos), X]
      | succ d ih =>
        intro hd ω
        set i := n - (d + 1)
        have hi_lt_n : i < n := by omega
        have hi_lt_N : i < N := lt_of_lt_of_le hi_lt_n hnN
        have hsucc : i + 1 = n - d := by omega
        set ωT := Function.update ω ⟨i, hi_lt_N⟩ true
        set ωF := Function.update ω ⟨i, hi_lt_N⟩ false
        have hcongrT : ∀ m : Fin N, (m : ℕ) < i → ωT m = ω m := by
          intro m hm
          have hne : m ≠ ⟨i, hi_lt_N⟩ := fun heq => by simp [heq] at hm
          simp [ωT, hne]
        have hcongrF : ∀ m : Fin N, (m : ℕ) < i → ωF m = ω m := by
          intro m hm
          have hne : m ≠ ⟨i, hi_lt_N⟩ := fun heq => by simp [heq] at hm
          simp [ωF, hne]
        have hprob_i : prob q (histAtom i ω) = prefixWeight q i ω := by
          have hEq : N - (N - i) = i := by omega
          rw [← hEq, prob_histAtom q (N - i) (Nat.sub_le N i) ω, hEq]
        have hprob_T : prob q (histAtom (i + 1) ωT) = prefixWeight q i ω * q i (lev i ω) := by
          have hEq : N - (N - (i + 1)) = i + 1 := by omega
          rw [← hEq, prob_histAtom q (N - (i + 1)) (Nat.sub_le N (i + 1)) ωT, hEq,
            prefixWeight_succ q hi_lt_N ωT]
          simp only [ωT, Function.update_self, ↓reduceIte]
          rw [prefixWeight_congr q hcongrT, lev_congr hcongrT]
        have hprob_F : prob q (histAtom (i + 1) ωF) = prefixWeight q i ω * (1 - q i (lev i ω)) := by
          have hEq : N - (N - (i + 1)) = i + 1 := by omega
          rw [← hEq, prob_histAtom q (N - (i + 1)) (Nat.sub_le N (i + 1)) ωF, hEq,
            prefixWeight_succ q hi_lt_N ωF]
          simp only [ωF, Function.update_self, Bool.false_eq_true, ↓reduceIte]
          rw [prefixWeight_congr q hcongrF, lev_congr hcongrF]
        have hpos_i : 0 < prefixWeight q i ω := prefixWeight_pos hq i ω
        have hq_i := hq i (lev i ω) (lev_le i ω) hi_lt_N
        have hpos_T : 0 < prob q (histAtom (i + 1) ωT) := by
          rw [hprob_T]; exact mul_pos hpos_i hq_i.1
        have hpos_F : 0 < prob q (histAtom (i + 1) ωF) := by
          rw [hprob_F]; exact mul_pos hpos_i (sub_pos.mpr hq_i.2)
        have hihT := ih (by omega) ωT
        have hihF := ih (by omega) ωF
        rw [← hsucc] at hihT hihF
        have hlevT : lev (i + 1) ωT = lev i ω + 1 := by
          rw [lev_succ hi_lt_N ωT]
          simp [ωT, lev_congr hcongrT]
        have hlevF : lev (i + 1) ωF = lev i ω := by
          rw [lev_succ hi_lt_N ωF]
          simp [ωF, lev_congr hcongrF]
        rw [hlevT] at hihT
        rw [hlevF] at hihF
        unfold cexp at hihT hihF ⊢
        simp only [Finset.sum_filter] at hihT hihF ⊢
        have hsplit_sum :
            (∑ ω' : Path N, if ω' ∈ histAtom i ω then pathWeight q ω' * g (X x n ω') else 0) =
            (∑ ω' : Path N, if ω' ∈ histAtom (i + 1) ωT then pathWeight q ω' * g (X x n ω') else 0) +
            (∑ ω' : Path N, if ω' ∈ histAtom (i + 1) ωF then pathWeight q ω' * g (X x n ω') else 0) := by
          rw [histAtom_split hi_lt_N ω, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ω' _ => ?_
          by_cases hT : ω' ∈ histAtom (i + 1) (Function.update ω ⟨i, hi_lt_N⟩ true) <;>
            by_cases hF : ω' ∈ histAtom (i + 1) (Function.update ω ⟨i, hi_lt_N⟩ false)
          · exact False.elim (Set.disjoint_left.mp (histAtom_disjoint hi_lt_N ω) hT hF)
          · rw [if_pos (mem_union_left _ hT), if_pos hT, if_neg hF, add_zero]
          · rw [if_pos (mem_union_right _ hF), if_neg hT, if_pos hF, zero_add]
          · rw [if_neg (by rintro (h | h); exact hT h; exact hF h), if_neg hT, if_neg hF, add_zero]
        have hsumT : (∑ ω' : Path N, if ω' ∈ histAtom (i + 1) ωT then
              pathWeight q ω' * g (X x n ω') else 0) =
            prob q (histAtom (i + 1) ωT) * uLemma x q g n (i + 1) (lev i ω + 1) := by
          rw [← hihT, mul_div_cancel₀ _ (ne_of_gt hpos_T)]
        have hsumF : (∑ ω' : Path N, if ω' ∈ histAtom (i + 1) ωF then
              pathWeight q ω' * g (X x n ω') else 0) =
            prob q (histAtom (i + 1) ωF) * uLemma x q g n (i + 1) (lev i ω) := by
          rw [← hihF, mul_div_cancel₀ _ (ne_of_gt hpos_F)]
        rw [hsplit_sum, hsumT, hsumF, hprob_T, hprob_F, hprob_i,
          uLemma_rec x q g hi_lt_n (lev i ω)]
        have hne_i : prefixWeight q i ω ≠ 0 := ne_of_gt hpos_i
        field_simp [hne_i]
    intro i hi ω
    have hEq : n - (n - i) = i := by omega
    rw [← hEq]
    exact hcexp (n - i) (Nat.sub_le n i) ω
