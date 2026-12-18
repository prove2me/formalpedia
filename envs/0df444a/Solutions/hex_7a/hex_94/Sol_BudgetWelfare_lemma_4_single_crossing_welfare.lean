-- Prove2me | solution 1 for BudgetWelfare.lemma_4_single_crossing_welfare
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:45:17.248622+00:00
-- url     : https://prove2.me/submissions/3039d07e-418c-4460-9d36-e28fc4149f03

import Mathlib
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare
import Definitions.hex_2c.hex_95.Def_BudgetWelfare_MovingPhantom
import Definitions.hex_e5.hex_40.Def_BudgetWelfare_NamedMechanisms
import Definitions.hex_8c.hex_cb.Def_BudgetWelfare_UtilProp
import Definitions.hex_fd.hex_67.Def_BudgetWelfare_SMProportional
namespace BudgetWelfare
open Finset
namespace CoreAux
theorem sorted (l : List ℝ) : List.Pairwise (· ≤ ·) (sortedVals l) :=
  List.pairwise_insertionSort _ _
theorem sorted_getElem_le_iff (s : List ℝ) (hs : List.Pairwise (· ≤ ·) s) (r : ℕ)
    (hr : r < s.length) (v : ℝ) :
    s[r] ≤ v ↔ r + 1 ≤ s.countP (fun x => decide (x ≤ v)) := by
  constructor
  · intro h
    have htk : (s.take (r + 1)).countP (fun x => decide (x ≤ v)) = r + 1 := by
      have hlen : (s.take (r + 1)).length = r + 1 := by simp; omega
      refine (List.countP_eq_length.2 ?_).trans hlen
      intro a ha
      rw [List.mem_iff_getElem] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      simp only [List.getElem_take, decide_eq_true_eq]
      have hi' : i < r + 1 := by simp at hi; omega
      rcases Nat.lt_or_ge i r with h1 | h1
      · exact le_trans (List.pairwise_iff_getElem.1 hs i r (by omega) hr h1) h
      · have : i = r := by omega
        subst this; exact h
    rw [← htk]
    exact (List.take_sublist _ _).countP_le
  · intro h
    by_contra hlt
    push Not at hlt
    have hsplit := List.take_append_drop r s
    have hdrop : (s.drop r).countP (fun x => decide (x ≤ v)) = 0 := by
      rw [List.countP_eq_zero]
      intro a ha
      rw [List.mem_iff_getElem] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      simp only [List.getElem_drop, decide_eq_true_eq, not_le]
      have hi' : r + i < s.length := by simp at hi; omega
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; simpa using hlt
      · exact lt_of_lt_of_le hlt (List.pairwise_iff_getElem.1 hs r (r + i) hr hi' (by omega))
    have htake : (s.take r).countP (fun x => decide (x ≤ v)) ≤ r := by
      calc _ ≤ (s.take r).length := List.countP_le_length
        _ ≤ r := by simp
    have : s.countP (fun x => decide (x ≤ v)) ≤ r := by
      rw [← hsplit, List.countP_append, hdrop]; omega
    omega
theorem countP_ofFn_card {n : ℕ} (f : Fin n → ℝ) (q : ℝ → Prop) [DecidablePred q] :
    (List.ofFn f).countP (fun x => decide (q x)) = (Finset.univ.filter (fun i => q (f i))).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons, ih, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_succ]
    by_cases h : q (f 0) <;> simp [h, add_comm]
theorem getD_prop (l : List ℝ) (p : ℝ → Prop) (hl : ∀ x ∈ l, p x) (h0 : p 0) (r : ℕ) :
    p ((sortedVals l).getD r 0) := by
  by_cases hr : r < (sortedVals l).length
  · rw [List.getD_eq_getElem _ _ hr]
    exact hl _ ((List.perm_insertionSort _ _).subset (List.getElem_mem hr))
  · rw [List.getD_eq_default _ _ (by omega)]; exact h0
theorem sum_map_eq_sum_Icc (s : List ℝ) (g : ℝ → ℝ) :
    (s.map g).sum = ∑ k ∈ Finset.Icc 1 s.length, g (s.getD (k - 1) 0) := by
  have h1 : (s.map g).sum = ∑ i : Fin s.length, g s[i] := by
    conv_lhs => rw [← List.ofFn_getElem (xs := s)]
    rw [List.map_ofFn, List.sum_ofFn]; rfl
  have h2 : ∑ i : Fin s.length, g s[i] = ∑ i : Fin s.length, g (s.getD (i : ℕ) 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem _ _ i.2]; rfl
  rw [h1, h2, Fin.sum_univ_eq_sum_range (fun k => g (s.getD k 0))]
  have : Finset.Icc 1 s.length = Finset.Ico 1 (s.length + 1) := rfl
  rw [this, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by simp) fun k _ => ?_
  congr 2; omega
end CoreAux
theorem sortedVals_length (l : List ℝ) : (sortedVals l).length = l.length := by
  exact List.length_insertionSort _ _
theorem sortedVals_perm (l : List ℝ) : (sortedVals l).Perm l := by
  exact List.perm_insertionSort _ _
theorem sortedVals_getD_le_iff (l : List ℝ) (r : ℕ) (hr : r < l.length) (v : ℝ) :
    (sortedVals l).getD r 0 ≤ v ↔ r + 1 ≤ l.countP (fun x => decide (x ≤ v)) := by
  have hr' : r < (sortedVals l).length := by rw [sortedVals_length]; exact hr
  rw [List.getD_eq_getElem _ _ hr', CoreAux.sorted_getElem_le_iff _ (CoreAux.sorted l) r hr' v,
    (sortedVals_perm l).countP_eq]
theorem lt_sortedVals_getD_iff (l : List ℝ) (r : ℕ) (hr : r < l.length) (v : ℝ) :
    v < (sortedVals l).getD r 0 ↔ l.length - r ≤ l.countP (fun x => decide (v < x)) := by
  have h := sortedVals_getD_le_iff l r hr v
  have hc := List.length_eq_countP_add_countP (fun x => decide (x ≤ v)) (l := l)
  have he : l.countP (fun a => decide ¬(decide (a ≤ v)) = true) = l.countP (fun x => decide (v < x)) := by
    congr 1; funext x; simp
  rw [he] at hc
  constructor
  · intro hlt
    have : ¬ (r + 1 ≤ l.countP (fun x => decide (x ≤ v))) := fun h' => absurd (h.2 h') (not_le.2 hlt)
    omega
  · intro hle
    by_contra hn
    push Not at hn
    have := h.1 hn
    omega
theorem sortedVals_getD_mem (l : List ℝ) (r : ℕ) (hr : r < l.length) :
    (sortedVals l).getD r 0 ∈ l := by
  have hr' : r < (sortedVals l).length := by rw [sortedVals_length]; exact hr
  rw [List.getD_eq_getElem _ _ hr']
  exact (sortedVals_perm l).subset (List.getElem_mem hr')
theorem sortedVals_getD_mono (l : List ℝ) {r s : ℕ} (hrs : r ≤ s) (hs : s < l.length) :
    (sortedVals l).getD r 0 ≤ (sortedVals l).getD s 0 := by
  have hs' : s < (sortedVals l).length := by rw [sortedVals_length]; exact hs
  rw [List.getD_eq_getElem _ _ (lt_of_le_of_lt hrs hs'), List.getD_eq_getElem _ _ hs']
  rcases Nat.lt_or_ge r s with h | h
  · exact List.pairwise_iff_getElem.1 (CoreAux.sorted l) r s _ hs' h
  · have : r = s := by omega
    subst this; exact le_rfl
theorem vote_nonneg {n m : ℕ} (P : Profile n m) (i : Fin n) (j : Fin m) : 0 ≤ vote P i j := by
  exact (P i).2.1 j
theorem vote_le_one {n m : ℕ} (P : Profile n m) (i : Fin n) (j : Fin m) : vote P i j ≤ 1 := by
  have h := (P i).2
  calc vote P i j = (P i).1 j := rfl
    _ ≤ ∑ j', (P i).1 j' := Finset.single_le_sum (fun j' _ => h.1 j') (Finset.mem_univ j)
    _ = 1 := h.2
theorem sum_vote {n m : ℕ} (P : Profile n m) (i : Fin n) : ∑ j, vote P i j = 1 := by
  exact (P i).2.2
theorem mu_zero {n m : ℕ} (P : Profile n m) (j : Fin m) : mu P 0 j = 0 := by
  simp [mu]
theorem mu_nonneg {n m : ℕ} (P : Profile n m) (k : ℕ) (j : Fin m) : 0 ≤ mu P k j := by
  unfold mu
  split_ifs
  · exact le_rfl
  · apply CoreAux.getD_prop _ (fun x => 0 ≤ x) _ le_rfl
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact vote_nonneg P i j
theorem mu_le_one {n m : ℕ} (P : Profile n m) (k : ℕ) (j : Fin m) : mu P k j ≤ 1 := by
  unfold mu
  split_ifs
  · exact zero_le_one
  · apply CoreAux.getD_prop _ (fun x => x ≤ 1) _ zero_le_one
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact vote_le_one P i j
theorem mu_le_iff {n m : ℕ} (P : Profile n m) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (j : Fin m)
    (v : ℝ) : mu P k j ≤ v ↔ k ≤ (univ.filter (fun i => vote P i j ≤ v)).card := by
  have hk0 : k ≠ 0 := by omega
  simp only [mu, hk0, if_false]
  rw [sortedVals_getD_le_iff _ _ (by simp; omega), CoreAux.countP_ofFn_card]
  omega
theorem lt_mu_iff {n m : ℕ} (P : Profile n m) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (j : Fin m)
    (v : ℝ) : v < mu P k j ↔ n + 1 - k ≤ (univ.filter (fun i => v < vote P i j)).card := by
  have hk0 : k ≠ 0 := by omega
  simp only [mu, hk0, if_false]
  rw [lt_sortedVals_getD_iff _ _ (by simp; omega),
    CoreAux.countP_ofFn_card (fun i => vote P i j) (fun x => v < x)]
  simp only [List.length_ofFn]
  constructor <;> intro h <;> omega
theorem mu_mono {n m : ℕ} (P : Profile n m) (j : Fin m) {k k' : ℕ} (hkk' : k ≤ k')
    (hk' : k' ≤ n) : mu P k j ≤ mu P k' j := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; rw [mu_zero]; exact mu_nonneg P k' j
  · have hk0 : k ≠ 0 := by omega
    have hk0' : k' ≠ 0 := by omega
    simp only [mu, hk0, hk0', if_false]
    exact sortedVals_getD_mono _ (by omega) (by simp; omega)
theorem exists_vote_eq_mu {n m : ℕ} (P : Profile n m) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (j : Fin m) : ∃ i, vote P i j = mu P k j := by
  have hk0 : k ≠ 0 := by omega
  simp only [mu, hk0, if_false]
  obtain ⟨i, hi⟩ := List.mem_ofFn.1 (sortedVals_getD_mem (List.ofFn fun i => vote P i j) (k - 1)
    (by simp; omega))
  exact ⟨i, hi⟩
theorem vote_le_mu_n {n m : ℕ} (P : Profile n m) (i : Fin n) (j : Fin m) :
    vote P i j ≤ mu P n j := by
  have hn : 1 ≤ n := by have := i.2; omega
  have h := (mu_le_iff P hn le_rfl j (mu P n j)).1 le_rfl
  have hc : (univ.filter (fun i => vote P i j ≤ mu P n j)) = univ := by
    apply Finset.eq_univ_of_card
    apply le_antisymm (Finset.card_le_univ _)
    simpa using h
  have : i ∈ univ.filter (fun i => vote P i j ≤ mu P n j) := by rw [hc]; exact Finset.mem_univ i
  exact (Finset.mem_filter.1 this).2
theorem one_le_sum_mu_n {n m : ℕ} (hn : 1 ≤ n) (P : Profile n m) : 1 ≤ ∑ j, mu P n j := by
  calc (1 : ℝ) = ∑ j, vote P ⟨0, hn⟩ j := (sum_vote P _).symm
    _ ≤ ∑ j, mu P n j := Finset.sum_le_sum fun j _ => vote_le_mu_n P _ j
theorem sum_min_vote_eq_sum_min_mu {n m : ℕ} (P : Profile n m) (j : Fin m) (x : ℝ) :
    ∑ i, min (vote P i j) x = ∑ k ∈ Icc 1 n, min (mu P k j) x := by
  have h1 : ∑ i, min (vote P i j) x = ((List.ofFn fun i => vote P i j).map (fun y => min y x)).sum := by
    rw [List.map_ofFn, List.sum_ofFn]; rfl
  rw [h1, ((sortedVals_perm _).map _).sum_eq.symm, CoreAux.sum_map_eq_sum_Icc, sortedVals_length,
    List.length_ofFn]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : k ≠ 0 := by simp at hk; omega
  simp [mu, hk0]
theorem welfare_eq_sum_layers {n m : ℕ} (P : Profile n m) (a : Fin m → ℝ) :
    welfare P a = ∑ k ∈ Icc 1 n, overlap a (fun j => mu P k j) := by
  unfold welfare utility overlap
  rw [Finset.sum_comm]
  have : ∀ j, ∑ i, min (vote P i j) (a j) = ∑ k ∈ Icc 1 n, min (a j) (mu P k j) := fun j => by
    rw [sum_min_vote_eq_sum_min_mu]
    exact Finset.sum_congr rfl fun k _ => min_comm _ _
  simp_rw [this]
  exact Finset.sum_comm
end BudgetWelfare
namespace BudgetWelfare
noncomputable def medAt {n m : ℕ} (φ : ℕ → ℝ) (P : Profile n m) (j : Fin m) : ℝ :=
  med ((List.range (n + 1)).map φ ++ List.ofFn (fun i => vote P i j))
theorem phantomMedian_eq_medAt {n m : ℕ} (f : ℕ → ℝ → ℝ) (P : Profile n m) (t : ℝ) (j : Fin m) :
    phantomMedian f P t j = medAt (fun k => f k t) P j := rfl
namespace MP1
open Finset
theorem countP_eq_sum {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = (l.map (fun x => if p x = true then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [List.countP_cons, h, ih] <;> omega
theorem countP_ofFn {n : ℕ} (g : Fin n → ℝ) (p : ℝ → Bool) :
    (List.ofFn g).countP p = (univ.filter (fun i => p (g i) = true)).card := by
  rw [countP_eq_sum, Finset.card_filter, List.map_ofFn, List.sum_ofFn]
  rfl
theorem countP_range_map (n : ℕ) (φ : ℕ → ℝ) (p : ℝ → Bool) :
    ((List.range n).map φ).countP p = ((range n).filter (fun k => p (φ k) = true)).card := by
  rw [countP_eq_sum, Finset.card_filter]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.map_append, List.sum_append,
      Finset.sum_range_succ, ih]; simp
theorem med_le_iff' (l : List ℝ) (n : ℕ) (hl : l.length = 2 * n + 1) (v : ℝ) :
    med l ≤ v ↔ n + 1 ≤ l.countP (fun x => decide (x ≤ v)) := by
  unfold med
  have : l.length / 2 = n := by omega
  rw [this]
  exact sortedVals_getD_le_iff l n (by omega) v
theorem lt_med_iff' (l : List ℝ) (n : ℕ) (hl : l.length = 2 * n + 1) (v : ℝ) :
    v < med l ↔ n + 1 ≤ l.countP (fun x => decide (v < x)) := by
  unfold med
  have : l.length / 2 = n := by omega
  rw [this, lt_sortedVals_getD_iff l n (by omega) v, hl]
  constructor <;> intro h <;> omega
theorem countP_lt_add_le (l : List ℝ) (v : ℝ) :
    l.countP (fun x => decide (x < v)) + l.countP (fun x => decide (v ≤ x)) = l.length := by
  rw [List.length_eq_countP_add_countP (fun x => decide (x < v))]
  congr 1
  apply List.countP_congr
  intro x _; simp
theorem le_med_iff' (l : List ℝ) (n : ℕ) (hl : l.length = 2 * n + 1) (v : ℝ) :
    v ≤ med l ↔ n + 1 ≤ l.countP (fun x => decide (v ≤ x)) := by
  have hc := countP_lt_add_le l v
  constructor
  · intro hv
    by_contra hcon
    push Not at hcon
    have h1 : n + 1 ≤ l.countP (fun x => decide (x < v)) := by omega
    have hne : (l.toFinset.filter (· < v)).Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      have : l.countP (fun x => decide (x < v)) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx hxv
        have : x ∈ l.toFinset.filter (· < v) := by simp [hx, of_decide_eq_true hxv]
        rw [he] at this; simp at this
      omega
    set w := (l.toFinset.filter (· < v)).max' hne with hw
    have hwm := Finset.max'_mem _ hne
    rw [← hw] at hwm
    have hwv : w < v := (Finset.mem_filter.1 hwm).2
    have h2 : l.countP (fun x => decide (x < v)) ≤ l.countP (fun x => decide (x ≤ w)) := by
      apply List.countP_mono_left
      intro x hx hxv
      have : x ∈ l.toFinset.filter (· < v) := by simp [hx, of_decide_eq_true hxv]
      have := Finset.le_max' _ x this
      simpa [← hw] using this
    have : med l ≤ w := (med_le_iff' l n hl w).2 (by omega)
    linarith
  · intro h
    by_contra hcon
    push Not at hcon
    have h1 := (med_le_iff' l n hl (med l)).1 le_rfl
    have h2 : l.countP (fun x => decide (x ≤ med l)) ≤ l.countP (fun x => decide (x < v)) := by
      apply List.countP_mono_left
      intro x _ hx
      have := of_decide_eq_true hx
      simp; linarith
    omega
variable {n m : ℕ}
theorem medAt_len (φ : ℕ → ℝ) (P : Profile n m) (j : Fin m) :
    ((List.range (n + 1)).map φ ++ List.ofFn (fun i => vote P i j)).length = 2 * n + 1 := by
  simp; omega
theorem countP_medList (φ : ℕ → ℝ) (P : Profile n m) (j : Fin m) (q : ℝ → Prop) [DecidablePred q] :
    ((List.range (n + 1)).map φ ++ List.ofFn (fun i => vote P i j)).countP (fun x => decide (q x)) =
      ((range (n + 1)).filter (fun k => q (φ k))).card + (univ.filter (fun i => q (vote P i j))).card := by
  rw [List.countP_append, countP_range_map, countP_ofFn]
  simp only [decide_eq_true_eq]
theorem medAt_le_iff (φ : ℕ → ℝ) (P : Profile n m) (j : Fin m) (v : ℝ) :
    medAt φ P j ≤ v ↔ n + 1 ≤ ((range (n + 1)).filter (fun k => φ k ≤ v)).card +
      (univ.filter (fun i => vote P i j ≤ v)).card := by
  unfold medAt; rw [med_le_iff' _ n (medAt_len φ P j), countP_medList φ P j (fun x => x ≤ v)]
theorem lt_medAt_iff (φ : ℕ → ℝ) (P : Profile n m) (j : Fin m) (v : ℝ) :
    v < medAt φ P j ↔ n + 1 ≤ ((range (n + 1)).filter (fun k => v < φ k)).card +
      (univ.filter (fun i => v < vote P i j)).card := by
  unfold medAt; rw [lt_med_iff' _ n (medAt_len φ P j), countP_medList φ P j (fun x => v < x)]
theorem le_medAt_iff (φ : ℕ → ℝ) (P : Profile n m) (j : Fin m) (v : ℝ) :
    v ≤ medAt φ P j ↔ n + 1 ≤ ((range (n + 1)).filter (fun k => v ≤ φ k)).card +
      (univ.filter (fun i => v ≤ vote P i j)).card := by
  unfold medAt; rw [le_med_iff' _ n (medAt_len φ P j), countP_medList φ P j (fun x => v ≤ x)]
theorem medAt_le_add (φ ψ : ℕ → ℝ) (P : Profile n m) (j : Fin m) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ k ≤ n, φ k ≤ ψ k + ε) : medAt φ P j ≤ medAt ψ P j + ε := by
  rw [medAt_le_iff]
  have h0 := (medAt_le_iff ψ P j (medAt ψ P j)).1 le_rfl
  have h1 : ((range (n + 1)).filter (fun k => ψ k ≤ medAt ψ P j)).card ≤
      ((range (n + 1)).filter (fun k => φ k ≤ medAt ψ P j + ε)).card := by
    apply card_le_card; intro k hk
    simp only [mem_filter, mem_range] at hk ⊢
    exact ⟨hk.1, by linarith [h k (by omega)]⟩
  have h2 : (univ.filter (fun i => vote P i j ≤ medAt ψ P j)).card ≤
      (univ.filter (fun i => vote P i j ≤ medAt ψ P j + ε)).card := by
    apply card_le_card; intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢; linarith
  omega
theorem medAt_mono (φ ψ : ℕ → ℝ) (P : Profile n m) (j : Fin m)
    (h : ∀ k ≤ n, φ k ≤ ψ k) : medAt φ P j ≤ medAt ψ P j := by
  have := medAt_le_add φ ψ P j 0 le_rfl (fun k hk => by linarith [h k hk])
  linarith
theorem medAt_nonneg (φ : ℕ → ℝ) (P : Profile n m) (j : Fin m) (h : ∀ k ≤ n, 0 ≤ φ k) :
    0 ≤ medAt φ P j := by
  rw [le_medAt_iff]
  have h1 : ((range (n + 1)).filter (fun k => 0 ≤ φ k)).card = n + 1 := by
    rw [filter_true_of_mem (fun k hk => h k (by simp at hk; omega))]; simp
  omega
theorem medAt_le_zero (φ : ℕ → ℝ) (P : Profile n m) (j : Fin m) (h : ∀ k ≤ n, φ k ≤ 0) :
    medAt φ P j ≤ 0 := by
  rw [medAt_le_iff]
  have h1 : ((range (n + 1)).filter (fun k => φ k ≤ 0)).card = n + 1 := by
    rw [filter_true_of_mem (fun k hk => h k (by simp at hk; omega))]; simp
  omega
theorem continuousOn_phantomMedian (f : ℕ → ℝ → ℝ) (hf : ∀ k ≤ n, ContinuousOn (f k) (Set.Icc 0 1))
    (P : Profile n m) (j : Fin m) :
    ContinuousOn (fun t => phantomMedian f P t j) (Set.Icc 0 1) := by
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hall : ∀ᶠ y in nhdsWithin x (Set.Icc 0 1), ∀ k ∈ range (n + 1), dist (f k y) (f k x) < ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro k hk
    have := (hf k (by simp at hk; omega)) x hx
    rw [ContinuousWithinAt, Metric.tendsto_nhds] at this
    exact this (ε / 2) (by linarith)
  filter_upwards [hall] with y hy
  have hk : ∀ k ≤ n, |f k y - f k x| ≤ ε / 2 := fun k hkn =>
    le_of_lt (by have := hy k (by simp; omega); rwa [Real.dist_eq] at this)
  have a1 := medAt_le_add (fun k => f k y) (fun k => f k x) P j (ε / 2) (by linarith)
    (fun k hkn => by have := hk k hkn; rw [abs_le] at this; linarith)
  have a2 := medAt_le_add (fun k => f k x) (fun k => f k y) P j (ε / 2) (by linarith)
    (fun k hkn => by have := hk k hkn; rw [abs_le] at this; linarith)
  rw [Real.dist_eq, phantomMedian_eq_medAt, phantomMedian_eq_medAt, abs_lt]
  constructor <;> linarith
theorem count_lt_ge (hn : 1 ≤ n) (v : ℝ) (hv : 0 ≤ v) :
    (n : ℝ) * (1 - v) ≤ ((range (n + 1)).filter (fun k : ℕ => v < ((n : ℝ) - (k : ℝ)) / n)).card := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hx : (n : ℝ) * (1 - v) ≤ 0
  · exact le_trans hx (Nat.cast_nonneg _)
  push Not at hx
  have hxn : (n : ℝ) * (1 - v) ≤ n := by nlinarith
  have hc : ⌈(n : ℝ) * (1 - v)⌉₊ ≤ n := by
    rw [Nat.ceil_le]; exact hxn
  have hsub : range ⌈(n : ℝ) * (1 - v)⌉₊ ⊆ (range (n + 1)).filter (fun k : ℕ => v < ((n : ℝ) - (k : ℝ)) / n) := by
    intro k hk
    rw [mem_range, Nat.lt_ceil] at hk
    simp only [mem_filter, mem_range]
    refine ⟨?_, ?_⟩
    · have : (k : ℝ) < n + 1 := by linarith
      exact_mod_cast this
    · rw [lt_div_iff₀ hnpos]; nlinarith
  calc (n : ℝ) * (1 - v) ≤ ⌈(n : ℝ) * (1 - v)⌉₊ := Nat.le_ceil _
    _ = ((range ⌈(n : ℝ) * (1 - v)⌉₊).card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast card_le_card hsub
theorem votes_above_le (hn : 1 ≤ n) (φ : ℕ → ℝ) (P : Profile n m) (j : Fin m)
    (hφ : ∀ k ≤ n, 1 - (k : ℝ) / n ≤ φ k) (hφ0 : ∀ k ≤ n, 0 ≤ φ k) :
    ((univ.filter (fun i => medAt φ P j < vote P i j)).card : ℝ) ≤ n * medAt φ P j := by
  set v := medAt φ P j with hvdef
  have hv0 : 0 ≤ v := medAt_nonneg φ P j hφ0
  have hnot : ¬ v < medAt φ P j := lt_irrefl _
  rw [lt_medAt_iff] at hnot
  push Not at hnot
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := count_lt_ge hn v hv0
  have h2 : ((range (n + 1)).filter (fun k : ℕ => v < ((n : ℝ) - (k : ℝ)) / n)).card ≤
      ((range (n + 1)).filter (fun k => v < φ k)).card := by
    apply card_le_card; intro k hk
    simp only [mem_filter, mem_range] at hk ⊢
    refine ⟨hk.1, lt_of_lt_of_le hk.2 ?_⟩
    have := hφ k (by omega)
    rw [sub_div, div_self (ne_of_gt hnpos)]; exact this
  have h3 : (((range (n + 1)).filter (fun k => v < φ k)).card : ℝ) +
      ((univ.filter (fun i => v < vote P i j)).card : ℝ) ≤ n := by exact_mod_cast (by omega)
  have h2' : (((range (n + 1)).filter (fun k : ℕ => v < ((n : ℝ) - (k : ℝ)) / n)).card : ℝ) ≤
      ((range (n + 1)).filter (fun k => v < φ k)).card := by exact_mod_cast h2
  linarith
theorem sum_medAt_ge_one (hn : 1 ≤ n) (φ : ℕ → ℝ) (P : Profile n m)
    (hφ : ∀ k ≤ n, 1 - (k : ℝ) / n ≤ φ k) (hφ0 : ∀ k ≤ n, 0 ≤ φ k) :
    1 ≤ ∑ j, medAt φ P j := by
  by_contra hlt
  push Not at hlt
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hex : ∀ i : Fin n, 1 ≤ (univ.filter (fun j => medAt φ P j < vote P i j)).card := by
    intro i
    have : ∑ j, medAt φ P j < ∑ j, vote P i j := by rw [sum_vote]; exact hlt
    obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt this
    exact Finset.card_pos.2 ⟨j, by simp [hj]⟩
  have hdc : ∑ j, ((univ.filter (fun i => medAt φ P j < vote P i j)).card : ℝ) =
      ∑ i, ((univ.filter (fun j => medAt φ P j < vote P i j)).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_comm
  have hge : (n : ℝ) ≤ ∑ i, ((univ.filter (fun j => medAt φ P j < vote P i j)).card : ℝ) := by
    calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => by exact_mod_cast hex i)
  have hle : ∑ j, ((univ.filter (fun i => medAt φ P j < vote P i j)).card : ℝ) ≤
      ∑ j, (n : ℝ) * medAt φ P j :=
    Finset.sum_le_sum (fun j _ => votes_above_le hn φ P j hφ hφ0)
  rw [← Finset.mul_sum] at hle
  nlinarith
end MP1
open MP1 in
theorem exists_normalizationTime {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) (f : ℕ → ℝ → ℝ)
    (hf : IsPhantomSystem n f) (P : Profile n m) : ∃ t, IsNormalizationTime f P t := by
  obtain ⟨hmono, hcont, hmaps, h0, h1, hord⟩ := hf
  set S : ℝ → ℝ := fun t => ∑ j, phantomMedian f P t j with hS
  have hSc : ContinuousOn S (Set.Icc 0 1) :=
    continuousOn_finsetSum _ (fun j _ => continuousOn_phantomMedian f hcont P j)
  have hS0 : S 0 = 0 := by
    simp only [hS]
    apply Finset.sum_eq_zero
    intro j _
    rw [phantomMedian_eq_medAt]
    apply le_antisymm
    · exact medAt_le_zero _ P j (fun k hk => by rw [h0 k hk])
    · exact medAt_nonneg _ P j (fun k hk => by rw [h0 k hk])
  have hS1 : 1 ≤ S 1 := by
    simp only [hS, phantomMedian_eq_medAt]
    exact sum_medAt_ge_one hn _ P (fun k hk => h1 k hk)
      (fun k hk => (hmaps k hk (Set.right_mem_Icc.2 zero_le_one)).1)
  have hmem : (1 : ℝ) ∈ Set.Icc (S 0) (S 1) := ⟨by rw [hS0]; norm_num, hS1⟩
  obtain ⟨t, ht, hSt⟩ := intermediate_value_Icc zero_le_one hSc hmem
  exact ⟨t, ht, hSt⟩
open MP1 in
theorem MP1.phantomMedian_mono_t {n m : ℕ} (f : ℕ → ℝ → ℝ) (hf : IsPhantomSystem n f) (P : Profile n m)
    {t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ht' : t' ∈ Set.Icc (0 : ℝ) 1) (htt : t ≤ t') (j : Fin m) :
    phantomMedian f P t j ≤ phantomMedian f P t' j := by
  rw [phantomMedian_eq_medAt, phantomMedian_eq_medAt]
  exact medAt_mono _ _ P j (fun k hk => hf.1 k hk ht ht' htt)
theorem mpOutput_unique {n m : ℕ} (f : ℕ → ℝ → ℝ) (hf : IsPhantomSystem n f) (P : Profile n m)
    {a b : Fin m → ℝ} (ha : IsMPOutput f P a) (hb : IsMPOutput f P b) : a = b := by
  have key : ∀ t t', IsNormalizationTime f P t → IsNormalizationTime f P t' → t ≤ t' →
      (fun j => phantomMedian f P t j) = (fun j => phantomMedian f P t' j) := by
    intro t t' ht ht' htt
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin m)), phantomMedian f P t j ≤ phantomMedian f P t' j :=
      fun j _ => MP1.phantomMedian_mono_t f hf P ht.1 ht'.1 htt j
    have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (by rw [ht.2, ht'.2])
    funext j; exact heq j (Finset.mem_univ j)
  obtain ⟨t, ht, rfl⟩ := ha
  obtain ⟨t', ht', rfl⟩ := hb
  rcases le_total t t' with h | h
  · exact key t t' ht ht' h
  · exact (key t' t ht' ht h).symm
theorem movingPhantom_isMPOutput {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) (F : ℕ → ℕ → ℝ → ℝ)
    (hF : IsPhantomSystem n (F n)) (P : Profile n m) :
    IsMPOutput (F n) P (movingPhantom F P) := by
  have h := exists_normalizationTime hn hm (F n) hF P
  unfold movingPhantom
  rw [dif_pos h]
  exact ⟨_, Classical.choose_spec h, rfl⟩
namespace MP1
open Finset
theorem anti_of_step {n : ℕ} (φ : ℕ → ℝ) (h : ∀ k < n, φ (k + 1) ≤ φ k) :
    ∀ k k', k ≤ k' → k' ≤ n → φ k' ≤ φ k := by
  intro k k' hkk' hk'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk'
  induction d with
  | zero => simp
  | succ d ih =>
    have := h (k + d) (by omega)
    have := ih (by omega) (by omega)
    rw [← add_assoc]; linarith
theorem claim1 {n m : ℕ} (P : Profile n m) (φ ψ : ℕ → ℝ) (j : Fin m)
    (hφa : ∀ k < n, φ (k + 1) ≤ φ k) (hψa : ∀ k < n, ψ (k + 1) ≤ ψ k)
    (s : ℕ) (hhi : ∀ k, s ≤ k → k ≤ n → φ k ≤ ψ k)
    (hBA : medAt ψ P j < medAt φ P j) :
    n + 1 ≤ s + (univ.filter (fun i => medAt φ P j ≤ vote P i j)).card := by
  by_contra hcon
  push Not at hcon
  set A := medAt φ P j with hA
  set c := (Finset.univ.filter (fun i => A ≤ vote P i j)).card with hc
  have hcn : c ≤ n := by
    calc c ≤ (univ : Finset (Fin n)).card := card_filter_le _ _
      _ = n := by simp
  have h1 := (le_medAt_iff φ P j A).1 le_rfl
  rw [← hc] at h1
  have hφ : A ≤ φ (n - c) := by
    by_contra hlt
    push Not at hlt
    have hsub : (range (n + 1)).filter (fun k => A ≤ φ k) ⊆ range (n - c) := by
      intro k hk
      simp only [mem_filter, mem_range] at hk ⊢
      by_contra hge
      push Not at hge
      have := anti_of_step φ hφa (n - c) k hge (by omega)
      linarith [hk.2]
    have := card_le_card hsub
    simp at this
    omega
  have hψ : A ≤ ψ (n - c) := le_trans hφ (hhi (n - c) (by omega) (by omega))
  have hsub2 : range (n - c + 1) ⊆ (range (n + 1)).filter (fun k => A ≤ ψ k) := by
    intro k hk
    simp only [mem_filter, mem_range] at hk ⊢
    exact ⟨by omega, le_trans hψ (anti_of_step ψ hψa k (n - c) (by omega) (by omega))⟩
  have h2 := card_le_card hsub2
  simp only [card_range] at h2
  have : A ≤ medAt ψ P j := by
    rw [le_medAt_iff, ← hc]; omega
  linarith
theorem claim2 {n m : ℕ} (P : Profile n m) (φ ψ : ℕ → ℝ) (j : Fin m)
    (hφa : ∀ k < n, φ (k + 1) ≤ φ k) (hψa : ∀ k < n, ψ (k + 1) ≤ ψ k)
    (s : ℕ) (hlo : ∀ k < s, ψ k ≤ φ k)
    (hAB : medAt φ P j < medAt ψ P j) :
    (univ.filter (fun i => medAt φ P j < vote P i j)).card + s ≤ n := by
  by_contra hcon
  push Not at hcon
  set A := medAt φ P j with hA
  set c := (Finset.univ.filter (fun i => A < vote P i j)).card with hc
  have hcn : c ≤ n := by
    calc c ≤ (univ : Finset (Fin n)).card := card_filter_le _ _
      _ = n := by simp
  have h1 : ¬ A < medAt φ P j := lt_irrefl _
  rw [lt_medAt_iff, ← hc] at h1
  push Not at h1
  have hφ : φ (n - c) ≤ A := by
    by_contra hlt
    push Not at hlt
    have hsub : range (n - c + 1) ⊆ (range (n + 1)).filter (fun k => A < φ k) := by
      intro k hk
      simp only [mem_filter, mem_range] at hk ⊢
      exact ⟨by omega, lt_of_lt_of_le hlt (anti_of_step φ hφa k (n - c) (by omega) (by omega))⟩
    have := card_le_card hsub
    simp only [card_range] at this
    omega
  have hψ : ψ (n - c) ≤ A := le_trans (hlo (n - c) (by omega)) hφ
  have hsub2 : Ico (n - c) (n + 1) ⊆ (range (n + 1)).filter (fun k => ψ k ≤ A) := by
    intro k hk
    simp only [mem_filter, mem_range, mem_Ico] at hk ⊢
    exact ⟨by omega, le_trans (anti_of_step ψ hψa (n - c) k hk.1 (by omega)) hψ⟩
  have h2 := card_le_card hsub2
  simp only [Nat.card_Ico] at h2
  have hcomp : (univ.filter (fun i => A < vote P i j)).card +
      (univ.filter (fun i => ¬ A < vote P i j)).card = n := by
    rw [card_filter_add_card_filter_not]; simp
  have hcomp' : (univ.filter (fun i => ¬ A < vote P i j)).card =
      (univ.filter (fun i => vote P i j ≤ A)).card := by
    congr 1; ext i; simp
  have : medAt ψ P j ≤ A := by
    rw [medAt_le_iff]; omega
  linarith
theorem welfare_eq_sum {n m : ℕ} (P : Profile n m) (a : Fin m → ℝ) :
    welfare P a = ∑ j, ∑ i, min (vote P i j) (a j) := by
  unfold welfare utility overlap
  exact Finset.sum_comm
end MP1
open MP1 in
theorem lemma4_welfare_le {n m : ℕ} (hn : 1 ≤ n) (P : Profile n m) (φ ψ : ℕ → ℝ)
    (hφa : ∀ k < n, φ (k + 1) ≤ φ k) (hψa : ∀ k < n, ψ (k + 1) ≤ ψ k)
    (hφ01 : ∀ k ≤ n, φ k ∈ Set.Icc (0 : ℝ) 1) (hψ01 : ∀ k ≤ n, ψ k ∈ Set.Icc (0 : ℝ) 1)
    (hφn : ∑ j, medAt φ P j = 1) (hψn : ∑ j, medAt ψ P j = 1)
    (s : ℕ) (hs : s ≤ n + 1) (hlo : ∀ k < s, ψ k ≤ φ k) (hhi : ∀ k, s ≤ k → k ≤ n → φ k ≤ ψ k) :
    welfare P (fun j => medAt ψ P j) ≤ welfare P (fun j => medAt φ P j) := by
  set K : ℝ := (n : ℝ) + 1 - s with hK
  have hcol : ∀ j, K * (medAt φ P j - medAt ψ P j) ≤
      ∑ i, (min (vote P i j) (medAt φ P j) - min (vote P i j) (medAt ψ P j)) := by
    intro j
    set A := medAt φ P j with hA
    set B := medAt ψ P j with hB
    rcases lt_trichotomy B A with hBA | hEq | hAB
    · have hc := claim1 P φ ψ j hφa hψa s hhi hBA
      rw [← hA] at hc
      set c := (Finset.univ.filter (fun i => A ≤ vote P i j)).card with hcdef
      have hKc : K ≤ c := by
        have : ((n : ℝ) + 1) ≤ s + c := by exact_mod_cast hc
        linarith
      have hpt : ∀ i, (if A ≤ vote P i j then A - B else 0) ≤
          min (vote P i j) A - min (vote P i j) B := by
        intro i
        split_ifs with h
        · rw [min_eq_right h, min_eq_right (by linarith)]
        · have : min (vote P i j) B ≤ min (vote P i j) A := min_le_min_left _ hBA.le
          linarith
      calc K * (A - B) ≤ c * (A - B) := mul_le_mul_of_nonneg_right hKc (by linarith)
        _ = ∑ i, (if A ≤ vote P i j then A - B else 0) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => hpt i)
    · rw [hEq]; simp
    · have hc := claim2 P φ ψ j hφa hψa s hlo hAB
      rw [← hA] at hc
      set c := (Finset.univ.filter (fun i => A < vote P i j)).card with hcdef
      have hKc : (c : ℝ) ≤ K := by
        have : (c : ℝ) + s ≤ n := by exact_mod_cast hc
        linarith
      have hpt : ∀ i, (if A < vote P i j then A - B else 0) ≤
          min (vote P i j) A - min (vote P i j) B := by
        intro i
        split_ifs with h
        · rw [min_eq_right h.le]
          linarith [min_le_right (vote P i j) B]
        · push Not at h
          rw [min_eq_left h, min_eq_left (by linarith)]; simp
      calc K * (A - B) ≤ c * (A - B) := by nlinarith
        _ = ∑ i, (if A < vote P i j then A - B else 0) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => hpt i)
  have htot : 0 ≤ welfare P (fun j => medAt φ P j) - welfare P (fun j => medAt ψ P j) := by
    rw [welfare_eq_sum, welfare_eq_sum, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    calc (0 : ℝ) = K * (∑ j, medAt φ P j - ∑ j, medAt ψ P j) := by rw [hφn, hψn]; ring
      _ = ∑ j, K * (medAt φ P j - medAt ψ P j) := by rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum (fun j _ => hcol j)
  linarith
end BudgetWelfare
namespace BudgetWelfare
theorem lemma_4_single_crossing_welfare' (n m : ℕ) (hn : 1 ≤ n) (hm : 2 ≤ m) (P : Profile n m)
    (f g : ℕ → ℝ → ℝ) (hf : IsPhantomSystem n f) (hg : IsPhantomSystem n g) (t s : ℝ)
    (ht : IsNormalizationTime f P t) (hs : IsNormalizationTime g P s)
    (kstar : ℤ) (hk₁ : -1 ≤ kstar) (hk₂ : kstar ≤ n)
    (habove : ∀ i : ℕ, i ≤ n → (i : ℤ) ≤ kstar → g i s ≤ f i t)
    (hbelow : ∀ i : ℕ, i ≤ n → kstar < (i : ℤ) → f i t ≤ g i s) :
    welfare P (fun j => phantomMedian g P s j) ≤ welfare P (fun j => phantomMedian f P t j) := by
  obtain ⟨-, -, hf3, -, -, hf6⟩ := hf
  obtain ⟨-, -, hg3, -, -, hg6⟩ := hg
  have key := lemma4_welfare_le hn P (fun k => f k t) (fun k => g k s)
    (fun k hk => hf6 k hk t ht.1) (fun k hk => hg6 k hk s hs.1)
    (fun k hk => hf3 k hk ht.1) (fun k hk => hg3 k hk hs.1)
    ht.2 hs.2 (kstar + 1).toNat (by omega)
    (fun k hk => by
      by_cases hkn : k ≤ n
      · exact habove k hkn (by omega)
      · 
        omega)
    (fun k hk hkn => hbelow k hkn (by omega))
  simpa [phantomMedian_eq_medAt] using key
end BudgetWelfare
open BudgetWelfare in
theorem solution (n m : ℕ) (hn : 1 ≤ n) (hm : 2 ≤ m) (P : Profile n m)
    (f g : ℕ → ℝ → ℝ) (hf : IsPhantomSystem n f) (hg : IsPhantomSystem n g) (t s : ℝ)
    (ht : IsNormalizationTime f P t) (hs : IsNormalizationTime g P s)
    (kstar : ℤ) (hk₁ : -1 ≤ kstar) (hk₂ : kstar ≤ n)
    (habove : ∀ i : ℕ, i ≤ n → (i : ℤ) ≤ kstar → g i s ≤ f i t)
    (hbelow : ∀ i : ℕ, i ≤ n → kstar < (i : ℤ) → f i t ≤ g i s) :
    welfare P (fun j => phantomMedian g P s j) ≤ welfare P (fun j => phantomMedian f P t j) :=
  lemma_4_single_crossing_welfare' n m hn hm P f g hf hg t s ht hs kstar hk₁ hk₂ habove hbelow
