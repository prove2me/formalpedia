-- Prove2me | solution 1 for BudgetWelfare.theorem_1_price_of_proportionality_n
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:23:10.662062+00:00
-- url     : https://prove2.me/submissions/5639eeba-a5a0-4f1d-bc92-f2b0fc95619c

import Mathlib
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare
import Definitions.hex_2c.hex_95.Def_BudgetWelfare_MovingPhantom
import Definitions.hex_43.hex_1b.Def_BudgetWelfare_AlphaBeta
import Definitions.hex_36.hex_16.Def_BudgetWelfare_UpperRangeRespect
import Definitions.hex_a6.hex_3f.Def_BudgetWelfare_PropSpending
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
namespace BudgetWelfare.T1
open Finset
theorem alphaStar_ge {n : ℕ} (hn : 1 ≤ n) {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (n : ℝ) * l / ((n : ℝ) + (l : ℝ) * ((l : ℝ) - 1)) ≤ alphaStar n := by
  have hne : (Finset.Icc 1 n).Nonempty := ⟨1, by simp [hn]⟩
  unfold alphaStar
  rw [dif_pos hne]
  exact Finset.le_sup' (f := fun ℓ : ℕ => (n : ℝ) * ℓ / ((n : ℝ) + (ℓ : ℝ) * ((ℓ : ℝ) - 1)))
    (by simp [hl1, hln])
theorem one_le_alphaStar {n : ℕ} (hn : 1 ≤ n) : 1 ≤ alphaStar n := by
  have h := alphaStar_ge hn le_rfl hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have : (n:ℝ) * ((1:ℕ):ℝ) / ((n:ℝ) + ((1:ℕ):ℝ) * (((1:ℕ):ℝ) - 1)) = 1 := by
    push_cast; rw [sub_self, mul_zero, add_zero, mul_one, div_self hn'.ne']
  linarith
theorem main (n m : ℕ) (hn : 1 ≤ n) (hm : 2 ≤ m)
    (P : Profile n m) (a : Fin m → ℝ) (ha : a ∈ stdSimplex ℝ (Fin m))
    (hurr : UpperRangeRespectAt P a) (hps : PropSpendingAt P a) :
    ∀ b ∈ stdSimplex ℝ (Fin m), welfare P b ≤ alphaStar n * welfare P a := by
  intro b hb
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hex : ∃ k, 1 ≤ k ∧ k ≤ n ∧ ((n:ℝ) - k + 1) / n ≤ ∑ j, mu P k j := by
    refine ⟨n, hn, le_rfl, ?_⟩
    have h1 := one_le_sum_mu_n hn P
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have : ((n:ℝ) - n + 1) / n ≤ 1 := by
      rw [sub_self, zero_add]; exact div_le_one_of_le₀ hn1 (by linarith)
    linarith
  obtain ⟨ks, hks⟩ : ∃ ks, ks = Nat.find hex := ⟨_, rfl⟩
  have hspec := Nat.find_spec hex
  rw [← hks] at hspec
  obtain ⟨hk1, hkn, hkspec⟩ := hspec
  have hmin : ∀ k, 1 ≤ k → k < ks → ∑ j, mu P k j < ((n:ℝ) - k + 1) / n := by
    intro k hk1' hk
    have := Nat.find_min hex (hks ▸ hk)
    by_contra hc
    exact this ⟨hk1', by omega, not_lt.1 hc⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (n:ℝ) - ks + 1 := ⟨_, rfl⟩
  have hLge : 1 ≤ L := by
    have : (ks:ℝ) ≤ n := by exact_mod_cast hkn
    linarith
  let Lf : ℕ → ℝ := fun k => (if k < ks then ∑ j, mu P k j else 0) +
    (if ks ≤ k ∧ k < n then L / n else 0) + (if k = n then 1 else 0)
  let Uf : ℕ → ℝ := fun k => (if k < ks then ∑ j, mu P k j else 0) + (if ks ≤ k then 1 else 0)
  have hlow : ∀ k ∈ Icc 1 n, Lf k ≤ overlap a (fun j => mu P k j) := by
    intro k hk
    rw [mem_Icc] at hk
    by_cases h1 : k < ks
    · have e : Lf k = ∑ j, mu P k j := by
        simp only [Lf, if_pos h1]
        rw [if_neg (by omega), if_neg (by omega)]; ring
      rw [e]
      have := hps k hk.1 hk.2
      rwa [min_eq_right (le_of_lt (hmin k hk.1 h1))] at this
    · by_cases h2 : k < n
      · have e : Lf k = L / n := by
          simp only [Lf, if_neg h1]
          rw [if_pos ⟨by omega, h2⟩, if_neg (by omega)]; ring
        rw [e]
        have h3 := hps ks hk1 hkn
        rw [min_eq_left hkspec, ← hL] at h3
        refine h3.trans ?_
        unfold overlap
        exact sum_le_sum fun j _ => min_le_min le_rfl (mu_mono P j (by omega) hk.2)
      · have hkn' : k = n := by omega
        have e : Lf k = 1 := by
          simp only [Lf, if_neg h1]
          rw [if_neg (by omega), if_pos hkn']; ring
        rw [e]
        subst hkn'
        unfold overlap
        have : ∀ j, min (a j) (mu P k j) = a j := by
          intro j
          obtain ⟨i, hi⟩ := hurr j
          exact min_eq_left (hi.trans (vote_le_mu_n P i j))
        simp only [this]
        rw [ha.2]
  have hup : ∀ k ∈ Icc 1 n, overlap b (fun j => mu P k j) ≤ Uf k := by
    intro k hk
    by_cases h1 : k < ks
    · simp only [Uf, if_pos h1]
      rw [if_neg (by omega), add_zero]
      exact sum_le_sum fun j _ => min_le_right _ _
    · simp only [Uf, if_neg h1]
      rw [if_pos (by omega), zero_add, ← hb.2]
      exact sum_le_sum fun j _ => min_le_left _ _
  set S := ∑ k ∈ Icc 1 n, (if k < ks then ∑ j, mu P k j else 0) with hS
  have hS0 : 0 ≤ S := sum_nonneg fun k _ => by
    split_ifs
    · exact sum_nonneg fun j _ => mu_nonneg P k j
    · exact le_rfl
  have hsumL : ∑ k ∈ Icc 1 n, Lf k = S + ((n:ℝ) - ks) * L / n + 1 := by
    have e1 : (Icc 1 n).filter (fun k => ks ≤ k ∧ k < n) = Ico ks n := by
      ext k; simp only [mem_filter, mem_Icc, mem_Ico]; omega
    have i1 : ∑ k ∈ Icc 1 n, (if ks ≤ k ∧ k < n then L / n else 0) = ((n:ℝ) - ks) * L / n := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, e1, Nat.card_Ico, Nat.cast_sub hkn]; ring
    have i2 : ∑ k ∈ Icc 1 n, (if k = n then (1:ℝ) else 0) = 1 := by
      rw [sum_ite_eq']; simp [hn]
    simp only [Lf, sum_add_distrib, i1, i2]
    rw [hS]
  have hsumU : ∑ k ∈ Icc 1 n, Uf k = S + L := by
    have e1 : (Icc 1 n).filter (fun k => ks ≤ k) = Icc ks n := by
      ext k; simp only [mem_filter, mem_Icc]; omega
    have i1 : ∑ k ∈ Icc 1 n, (if ks ≤ k then (1:ℝ) else 0) = L := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, e1, Nat.card_Icc, hL]
      have : ks ≤ n + 1 := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    simp only [Uf, sum_add_distrib, i1]
    rw [hS]
  have hwa : S + ((n:ℝ) - ks) * L / n + 1 ≤ welfare P a := by
    rw [welfare_eq_sum_layers, ← hsumL]; exact sum_le_sum hlow
  have hwb : welfare P b ≤ S + L := by
    rw [welfare_eq_sum_layers, ← hsumU]; exact sum_le_sum hup
  have hlN1 : 1 ≤ n + 1 - ks := by omega
  have hlNn : n + 1 - ks ≤ n := by omega
  have hα := alphaStar_ge hn hlN1 hlNn
  have hcast : (((n + 1 - ks : ℕ)) : ℝ) = L := by
    rw [Nat.cast_sub (by omega), hL]; push_cast; ring
  rw [hcast] at hα
  have hα1 := one_le_alphaStar hn
  have hD : 0 < (n:ℝ) + L * (L - 1) := by nlinarith
  have h1 : (n:ℝ) * L ≤ alphaStar n * ((n:ℝ) + L * (L - 1)) := (div_le_iff₀ hD).1 hα
  have key : L ≤ alphaStar n * (((n:ℝ) - ks) * L / n + 1) := by
    have e : ((n:ℝ) - ks) * L / n + 1 = ((n:ℝ) + L * (L - 1)) / n := by
      rw [show (n:ℝ) - ks = L - 1 by linarith]; field_simp; ring
    rw [e, mul_div_assoc', le_div_iff₀ hn']; linarith
  have hSα : S ≤ alphaStar n * S := by nlinarith
  have hαpos : 0 ≤ alphaStar n := by linarith
  calc welfare P b ≤ S + L := hwb
    _ ≤ alphaStar n * S + alphaStar n * (((n:ℝ) - ks) * L / n + 1) := by linarith
    _ = alphaStar n * (S + ((n:ℝ) - ks) * L / n + 1) := by ring
    _ ≤ alphaStar n * welfare P a := mul_le_mul_of_nonneg_left hwa hαpos
end BudgetWelfare.T1
open BudgetWelfare in
theorem solution (n m : ℕ) (hn : 1 ≤ n) (hm : 2 ≤ m)
    (P : Profile n m) (a : Fin m → ℝ) (ha : a ∈ stdSimplex ℝ (Fin m))
    (hurr : UpperRangeRespectAt P a) (hps : PropSpendingAt P a) :
    ∀ b ∈ stdSimplex ℝ (Fin m), welfare P b ≤ alphaStar n * welfare P a :=
  BudgetWelfare.T1.main n m hn hm P a ha hurr hps
