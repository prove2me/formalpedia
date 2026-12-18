-- Prove2me | solution 1 for BudgetWelfare.theorem_2_price_of_proportionality_m
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:23:10.590657+00:00
-- url     : https://prove2.me/submissions/205ab3ed-70fc-429f-8008-f3dff281eafb

import Mathlib
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare
import Definitions.hex_2c.hex_95.Def_BudgetWelfare_MovingPhantom
import Definitions.hex_43.hex_1b.Def_BudgetWelfare_AlphaBeta
import Definitions.hex_a6.hex_3f.Def_BudgetWelfare_PropSpending
import Definitions.hex_38.hex_cc.Def_BudgetWelfare_PropUpperBounds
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
namespace BudgetWelfare.T2
open Finset BudgetWelfare
theorem sum_ge_mul_card {ι : Type*} [Fintype ι] (g : ι → ℝ) (p : ι → Prop) [DecidablePred p]
    (c : ℝ) (hg : ∀ i, 0 ≤ g i) (hc : ∀ i, p i → c ≤ g i) :
    c * ((univ.filter p).card : ℝ) ≤ ∑ i, g i := by
  calc c * ((univ.filter p).card : ℝ) = ∑ i ∈ univ.filter p, c := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ univ.filter p, g i := sum_le_sum (fun i hi => hc i (mem_filter.1 hi).2)
    _ ≤ ∑ i, g i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hg i)
theorem sum_le_mul_card {ι : Type*} [Fintype ι] (g : ι → ℝ) (p : ι → Prop) [DecidablePred p]
    (c : ℝ) (hg : ∀ i, ¬ p i → g i ≤ 0) (hc : ∀ i, p i → g i ≤ c) :
    ∑ i, g i ≤ c * ((univ.filter p).card : ℝ) := by
  rw [← sum_filter_add_sum_filter_not univ p]
  have h1 : ∑ i ∈ univ.filter p, g i ≤ ∑ i ∈ univ.filter p, c :=
    sum_le_sum (fun i hi => hc i (mem_filter.1 hi).2)
  have h2 : ∑ i ∈ univ.filter (fun i => ¬ p i), g i ≤ 0 :=
    sum_nonpos (fun i hi => hg i (mem_filter.1 hi).2)
  rw [sum_const, nsmul_eq_mul] at h1
  linarith
theorem welfare_eq_sum {n m : ℕ} (P : Profile n m) (a : Fin m → ℝ) :
    welfare P a = ∑ j, ∑ i, min (vote P i j) (a j) := by
  unfold welfare utility overlap
  exact sum_comm
theorem sub_max_eq {a b μ x : ℝ} (hx : x = max 0 (a - max b μ)) : a - x = min a (max b μ) := by
  rw [hx]
  rcases le_total a (max b μ) with h | h
  · rw [max_eq_left (by linarith), min_eq_left h]; ring
  · rw [max_eq_right (by linarith), min_eq_right h]; ring
theorem alt_bound {n : ℕ} (p : Fin n → ℝ) (a b μ L x : ℝ) (ha : 0 ≤ a)
    (hμ : 0 ≤ μ) (hx : x = max 0 (a - max b μ))
    (hcnt1 : ((univ.filter fun i => a < p i).card : ℝ) ≤ L)
    (hcnt2 : L ≤ ((univ.filter fun i => μ ≤ p i).card : ℝ)) :
    ∑ i, min (p i) b - ∑ i, min (p i) a ≤
      L * (b - a) + L * x - ((univ.filter fun i => a ≤ p i).card : ℝ) * x := by
  rcases le_or_gt a b with hab | hab
  · have hx0 : x = 0 := by
      rw [hx]; apply max_eq_left; have := le_max_left b μ; linarith
    rw [hx0, ← sum_sub_distrib]
    have := sum_le_mul_card (fun i => min (p i) b - min (p i) a) (fun i => a < p i) (b - a)
      (fun i hi => by
        push Not at hi
        rw [min_eq_left hi, min_eq_left (le_trans hi hab)]; simp)
      (fun i hi => by
        rw [min_eq_right hi.le]; have := min_le_right (p i) b; linarith)
    have h2 : (b - a) * ((univ.filter fun i => a < p i).card : ℝ) ≤ (b - a) * L :=
      mul_le_mul_of_nonneg_left hcnt1 (by linarith)
    linarith
  · set y := a - x with hydef
    have hy : y = min a (max b μ) := sub_max_eq hx
    have hx0 : 0 ≤ x := by rw [hx]; exact le_max_left _ _
    have hya : y ≤ a := by linarith
    have hyb : b ≤ y := by rw [hy]; exact le_min hab.le (le_max_left _ _)
    have S1 := sum_ge_mul_card (fun i => min (p i) a - min (p i) y) (fun i => a ≤ p i) x
      (fun i => by have := min_le_min_left (p i) hya; linarith)
      (fun i hi => by
        rw [min_eq_right hi, min_eq_right (le_trans hya hi)]; linarith)
    have S2 := sum_ge_mul_card (fun i => min (p i) y - min (p i) b) (fun i => μ ≤ p i) (y - b)
      (fun i => by have := min_le_min_left (p i) hyb; linarith)
      (fun i hi => by
        have hyle : y ≤ b ∨ y ≤ μ := by rw [hy]; exact le_max_iff.1 (min_le_right _ _)
        rcases hyle with h1 | h1
        · have : y = b := le_antisymm h1 hyb
          rw [this]; simp
        · rw [min_eq_right (le_trans h1 hi)]
          have := min_le_right (p i) b; linarith)
    have h3 : (y - b) * L ≤ (y - b) * ((univ.filter fun i => μ ≤ p i).card : ℝ) :=
      mul_le_mul_of_nonneg_left hcnt2 (by linarith)
    have e1 : ∑ i, (min (p i) a - min (p i) y) + ∑ i, (min (p i) y - min (p i) b) =
        ∑ i, min (p i) a - ∑ i, min (p i) b := by
      rw [← sum_add_distrib, ← sum_sub_distrib]; congr 1; ext i; ring
    nlinarith
theorem alt_lower {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (a b μ L x : ℝ) (ha : 0 ≤ a)
    (hμ : 0 ≤ μ) (hx : x = max 0 (a - max b μ))
    (hcnt2 : L ≤ ((univ.filter fun i => μ ≤ p i).card : ℝ)) :
    L * min a μ + ((univ.filter fun i => a ≤ p i).card : ℝ) * x ≤ ∑ i, min (p i) a := by
  set y := a - x with hydef
  have hy : y = min a (max b μ) := sub_max_eq hx
  have hx0 : 0 ≤ x := by rw [hx]; exact le_max_left _ _
  have hya : y ≤ a := by linarith
  have hmy : min a μ ≤ y := by rw [hy]; exact min_le_min_left a (le_max_right _ _)
  have hm0 : 0 ≤ min a μ := le_min ha hμ
  have S1 := sum_ge_mul_card (fun i => min (p i) a - min (p i) y) (fun i => a ≤ p i) x
    (fun i => by have := min_le_min_left (p i) hya; linarith)
    (fun i hi => by
      rw [min_eq_right hi, min_eq_right (le_trans hya hi)]; linarith)
  have S2 := sum_ge_mul_card (fun i => min (p i) y) (fun i => μ ≤ p i) (min a μ)
    (fun i => le_min (hp i) (le_trans hm0 hmy))
    (fun i hi => le_min (le_trans (min_le_right _ _) hi) hmy)
  have h3 : min a μ * L ≤ min a μ * ((univ.filter fun i => μ ≤ p i).card : ℝ) :=
    mul_le_mul_of_nonneg_left hcnt2 hm0
  have e1 : ∑ i, (min (p i) a - min (p i) y) + ∑ i, min (p i) y = ∑ i, min (p i) a := by
    rw [← sum_add_distrib]; congr 1; ext i; ring
  nlinarith
theorem filter_lt_card_eq {n : ℕ} (p : Fin n → ℝ) (v : ℝ) :
    (univ.filter fun i => v < p i).card + (univ.filter fun i => p i ≤ v).card = n := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => p i ≤ v)
  have e : (univ.filter fun i => ¬ p i ≤ v) = univ.filter fun i => v < p i := by
    ext i; simp [not_le]
  rw [e, card_univ, Fintype.card_fin] at h
  omega
theorem filter_le_card_eq {n : ℕ} (p : Fin n → ℝ) (v : ℝ) :
    (univ.filter fun i => v ≤ p i).card + (univ.filter fun i => p i < v).card = n := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => v ≤ p i)
  have e : (univ.filter fun i => ¬ v ≤ p i) = univ.filter fun i => p i < v := by
    ext i; simp [not_le]
  rw [e, card_univ, Fintype.card_fin] at h
  omega
theorem main (n m : ℕ) (hn : 1 ≤ n) (hm : 2 ≤ m)
    (P : Profile n m) (a : Fin m → ℝ) (ha : a ∈ stdSimplex ℝ (Fin m))
    (hps : PropSpendingAt P a) (hpub : PropUpperBoundsAt P a) :
    ∀ b ∈ stdSimplex ℝ (Fin m), welfare P b ≤ betaStar m * welfare P a := by
  classical
  intro b hb
  have ha0 : ∀ j, 0 ≤ a j := ha.1
  have ha1 : ∑ j, a j = 1 := ha.2
  have hb0 : ∀ j, 0 ≤ b j := hb.1
  have hb1 : ∑ j, b j = 1 := hb.2
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hex : ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((n : ℝ) - k + 1) / n ≤ ∑ j, mu P k j := by
    refine ⟨n, hn, le_rfl, ?_⟩
    have h1 := one_le_sum_mu_n hn P
    have : ((n : ℝ) - n + 1) / n ≤ 1 := by
      rw [div_le_one hN]; simp; exact_mod_cast hn
    linarith
  set ks := Nat.find hex with hksdef
  have hks := Nat.find_spec hex
  rw [← hksdef] at hks
  obtain ⟨hks1, hksn, hkssum⟩ := hks
  obtain ⟨k0, hk0⟩ : ∃ k0, ks = k0 + 1 := ⟨ks - 1, by omega⟩
  set L : ℝ := (n : ℝ) - k0 with hLdef
  have hLeq : (n : ℝ) - ks + 1 = L := by rw [hk0]; push_cast; ring
  have hL1 : 1 ≤ L := by
    have : (ks : ℝ) ≤ n := by exact_mod_cast hksn
    rw [hk0] at this; push_cast at this; rw [hLdef]; linarith
  have hF3 : L / n ≤ ∑ j, min (a j) (mu P ks j) := by
    have h := hps ks hks1 hksn
    rw [hLeq] at h hkssum
    rw [min_eq_left hkssum] at h
    exact h
  have hF1 : ∀ j, ((univ.filter fun i => a j < vote P i j).card : ℝ) ≤ L := by
    intro j
    have hc := filter_lt_card_eq (fun i => vote P i j) (a j)
    rcases Nat.eq_zero_or_pos k0 with h0 | h0
    · rw [hLdef, h0]; push_cast
      have : ((univ.filter fun i => a j < vote P i j).card : ℝ) +
          ((univ.filter fun i => vote P i j ≤ a j).card : ℝ) = n := by exact_mod_cast hc
      have : (0 : ℝ) ≤ ((univ.filter fun i => vote P i j ≤ a j).card : ℝ) := Nat.cast_nonneg _
      linarith
    · have hk0n : k0 ≤ n := by omega
      have hnot := Nat.find_min hex (show k0 < Nat.find hex by rw [← hksdef]; omega)
      have hlt : ∑ j, mu P k0 j < ((n : ℝ) - k0 + 1) / n := by
        by_contra hc'; push Not at hc'; exact hnot ⟨h0, hk0n, hc'⟩
      have h := hps k0 h0 hk0n
      rw [min_eq_right hlt.le] at h
      have hle : ∀ j ∈ univ, min (a j) (mu P k0 j) ≤ mu P k0 j := fun j _ => min_le_right _ _
      have heq := (sum_eq_sum_iff_of_le hle).1 (le_antisymm (sum_le_sum hle) h)
      have hmu : mu P k0 j ≤ a j := by
        have := heq j (mem_univ _); rw [← this]; exact min_le_left _ _
      have hcnt := (mu_le_iff P h0 hk0n j (a j)).1 hmu
      have : (univ.filter fun i => a j < vote P i j).card + k0 ≤ n := by omega
      have : ((univ.filter fun i => a j < vote P i j).card : ℝ) + k0 ≤ n := by exact_mod_cast this
      rw [hLdef]; linarith
  have hF2 : ∀ j, L ≤ ((univ.filter fun i => mu P ks j ≤ vote P i j).card : ℝ) := by
    intro j
    have hc := filter_le_card_eq (fun i => vote P i j) (mu P ks j)
    have hS : (univ.filter fun i => vote P i j < mu P ks j).card ≤ k0 := by
      by_contra hcon
      push Not at hcon
      have hne : (univ.filter fun i => vote P i j < mu P ks j).Nonempty := by
        rw [← card_pos]; omega
      obtain ⟨i0, hi0, hmax⟩ := exists_max_image _ (fun i => vote P i j) hne
      have hsub : (univ.filter fun i => vote P i j < mu P ks j) ⊆
          univ.filter fun i => vote P i j ≤ vote P i0 j := by
        intro i hi; simp only [mem_filter, mem_univ, true_and]; exact hmax i hi
      have hcard := card_le_card hsub
      have hle := (mu_le_iff P hks1 hksn j (vote P i0 j)).2 (by omega)
      have := (mem_filter.1 hi0).2
      linarith
    have : (n : ℕ) ≤ (univ.filter fun i => mu P ks j ≤ vote P i j).card + k0 := by omega
    have : (n : ℝ) ≤ ((univ.filter fun i => mu P ks j ≤ vote P i j).card : ℝ) + k0 := by
      exact_mod_cast this
    rw [hLdef]; linarith
  set x : Fin m → ℝ := fun j => max 0 (a j - max (b j) (mu P ks j)) with hxdef
  set q : Fin m → ℝ := fun j => ((univ.filter fun i => a j ≤ vote P i j).card : ℝ) with hqdef
  have hx0 : ∀ j, 0 ≤ x j := fun j => le_max_left _ _
  have hxa : ∀ j, x j ≤ a j := by
    intro j
    simp only [hxdef]
    apply max_le (ha0 j)
    have : 0 ≤ max (b j) (mu P ks j) := le_trans (mu_nonneg P ks j) (le_max_right _ _)
    linarith
  have hper : ∀ j, ∑ i, min (vote P i j) (b j) - ∑ i, min (vote P i j) (a j) ≤
      L * (b j - a j) + L * x j - q j * x j := fun j =>
    alt_bound (fun i => vote P i j) (a j) (b j) (mu P ks j) L (x j) (ha0 j)
      (mu_nonneg P ks j) rfl (hF1 j) (hF2 j)
  have hX : welfare P b - welfare P a ≤ L * ∑ j, x j - ∑ j, q j * x j := by
    rw [welfare_eq_sum, welfare_eq_sum, ← sum_sub_distrib]
    have h := sum_le_sum (fun j (_ : j ∈ univ) => hper j)
    have e : ∑ j, (L * (b j - a j) + L * x j - q j * x j) =
        L * (∑ j, b j - ∑ j, a j) + L * ∑ j, x j - ∑ j, q j * x j := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rw [e, ha1, hb1] at h
    linarith
  have hW : L * (L / n) + ∑ j, q j * x j ≤ welfare P a := by
    rw [welfare_eq_sum]
    have h := sum_le_sum (fun j (_ : j ∈ univ) => alt_lower (fun i => vote P i j)
      (fun i => vote_nonneg P i j) (a j) (b j) (mu P ks j) L (x j) (ha0 j)
      (mu_nonneg P ks j) rfl (hF2 j))
    rw [sum_add_distrib, ← mul_sum] at h
    have : L * (L / n) ≤ L * ∑ j, min (a j) (mu P ks j) :=
      mul_le_mul_of_nonneg_left hF3 (by linarith)
    linarith
  set S2 := ∑ j, x j ^ 2 with hS2
  set X := ∑ j, x j with hXdef
  set Q := ∑ j, q j * x j with hQdef
  have hQ : (n : ℝ) * S2 ≤ Q := by
    rw [hS2, hQdef, mul_sum]
    apply sum_le_sum
    intro j _
    have h1 : (n : ℝ) * a j ≤ q j := by
      have := hpub j
      rw [le_div_iff₀ hN] at this; simp only [hqdef]; linarith
    have h2 : (n : ℝ) * x j ≤ q j := le_trans (mul_le_mul_of_nonneg_left (hxa j) hN.le) h1
    have := mul_le_mul_of_nonneg_right h2 (hx0 j)
    nlinarith
  set M1 : ℝ := (m : ℝ) - 1 with hM1
  have hM1pos : 1 ≤ M1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hCS : X ^ 2 ≤ M1 * S2 := by
    obtain ⟨j0, hj0⟩ : ∃ j0, a j0 ≤ b j0 := by
      by_contra hc
      push Not at hc
      haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
      have : ∑ j, b j < ∑ j, a j :=
        sum_lt_sum_of_nonempty univ_nonempty (fun j _ => hc j)
      linarith
    have hxj0 : x j0 = 0 := by
      simp only [hxdef]; apply max_eq_left
      have := le_max_left (b j0) (mu P ks j0); linarith
    have e1 : ∑ j ∈ univ.erase j0, x j = X := sum_erase univ hxj0
    have e2 : ∑ j ∈ univ.erase j0, x j ^ 2 = S2 := sum_erase univ (by rw [hxj0]; ring)
    have hcs := sq_sum_le_card_mul_sum_sq (s := univ.erase j0) (f := x)
    rw [e1, e2, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hcs
    have : ((m - 1 : ℕ) : ℝ) = M1 := by rw [hM1]; push_cast [show 1 ≤ m by omega]; ring
    rw [this] at hcs
    exact hcs
  have hXnn : 0 ≤ X := sum_nonneg (fun j _ => hx0 j)
  set s := Real.sqrt m with hsdef
  have hs2 : s ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
  have hs1 : 1 ≤ s := by
    rw [hsdef]
    have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt m := Real.sqrt_le_sqrt this
  have hβ : betaStar m = (s + 1) / 2 := rfl
  rw [hβ]
  set wa := welfare P a
  set wb := welfare P b
  set β : ℝ := (s + 1) / 2 with hβdef
  have hβ1 : 1 ≤ β := by rw [hβdef]; linarith
  have h1 : (β - 1) * (L * (L / n)) + β * Q - L * X ≤ β * wa - wb := by
    have := mul_le_mul_of_nonneg_left hW (show 0 ≤ β - 1 by linarith)
    nlinarith
  have hMQ : (n : ℝ) * X ^ 2 ≤ M1 * Q := by
    calc (n : ℝ) * X ^ 2 ≤ n * (M1 * S2) := mul_le_mul_of_nonneg_left hCS hN.le
      _ = M1 * (n * S2) := by ring
      _ ≤ M1 * Q := mul_le_mul_of_nonneg_left hQ (by linarith)
  have e1 : (n : ℝ) * M1 * ((β - 1) * (L * (L / n)) + β * Q - L * X) =
      M1 * (β - 1) * L ^ 2 + β * n * (M1 * Q) - L * (n * X) * M1 := by
    field_simp
  have h2 : β * n * (n * X ^ 2) ≤ β * n * (M1 * Q) :=
    mul_le_mul_of_nonneg_left hMQ (by positivity)
  have hE : M1 * (β - 1) * L ^ 2 + β * n * (n * X ^ 2) - L * (n * X) * M1 =
      (s + 1) / 2 * ((s - 1) * L - n * X) ^ 2 := by
    rw [hM1, hβdef]
    linear_combination (-((s - 1) * L ^ 2 / 2 - L * (n * X))) * hs2
  have hE0 : 0 ≤ (s + 1) / 2 * ((s - 1) * L - n * X) ^ 2 := by positivity
  have hpos : (0 : ℝ) < n * M1 := by positivity
  have h3 : 0 ≤ (n : ℝ) * M1 * ((β - 1) * (L * (L / n)) + β * Q - L * X) := by
    rw [e1]; linarith
  have h4 := (mul_nonneg_iff_of_pos_left hpos).1 h3
  linarith
end BudgetWelfare.T2
open BudgetWelfare in
theorem solution (n m : ℕ) (hn : 1 ≤ n) (hm : 2 ≤ m)
    (P : Profile n m) (a : Fin m → ℝ) (ha : a ∈ stdSimplex ℝ (Fin m))
    (hps : PropSpendingAt P a) (hpub : PropUpperBoundsAt P a) :
    ∀ b ∈ stdSimplex ℝ (Fin m), welfare P b ≤ betaStar m * welfare P a :=
  BudgetWelfare.T2.main n m hn hm P a ha hps hpub
