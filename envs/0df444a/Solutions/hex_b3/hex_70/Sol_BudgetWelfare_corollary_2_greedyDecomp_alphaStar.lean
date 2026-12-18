-- Prove2me | solution 1 for BudgetWelfare.corollary_2_greedyDecomp_alphaStar
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:51:05.290932+00:00
-- url     : https://prove2.me/submissions/5943ed5c-c767-449e-b1c4-a79544f9cef8

import Mathlib
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare
import Definitions.hex_2c.hex_95.Def_BudgetWelfare_MovingPhantom
import Definitions.hex_2d.hex_3f.Def_BudgetWelfare_GreedyDecomp
import Definitions.hex_36.hex_16.Def_BudgetWelfare_UpperRangeRespect
import Definitions.hex_43.hex_1b.Def_BudgetWelfare_AlphaBeta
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
namespace BudgetWelfare
namespace GD
open Finset
variable {n m : ℕ} (P : Profile n m)
lemma pay_nonneg (k : ℕ) (s : GreedyState n m) (τ : ℝ) (i : Fin n) (j : Fin m) :
    0 ≤ greedyPayment P k s τ i j := by
  unfold greedyPayment; split_ifs <;> simp
lemma pay_eq_zero_of_b (k : ℕ) (s : GreedyState n m) (τ : ℝ) (i : Fin n) (j : Fin m)
    (hb : s.b i ≤ 0) : greedyPayment P k s τ i j = 0 := by
  unfold greedyPayment
  rw [if_neg]
  intro h
  simp only [greedyNplus, greedyEligible, Finset.mem_filter, Finset.mem_univ, true_and] at h
  linarith [h.1.1]
lemma pay_eq_zero_of_le (k : ℕ) (s : GreedyState n m) (τ : ℝ) (i : Fin n) (j : Fin m)
    (hτ : τ ≤ s.a j) : greedyPayment P k s τ i j = 0 := by
  unfold greedyPayment
  split_ifs
  · apply max_eq_left
    apply div_nonpos_of_nonpos_of_nonneg
    · linarith [min_le_right (mu P k j) τ]
    · positivity
  · rfl
lemma pay_continuous (k : ℕ) (s : GreedyState n m) (i : Fin n) (j : Fin m) :
    Continuous (fun τ => greedyPayment P k s τ i j) := by
  unfold greedyPayment; split_ifs <;> fun_prop
def feas (k : ℕ) (s : GreedyState n m) : Set ℝ :=
  {τ : ℝ | τ ≤ 1 ∧ ∀ i, ∑ j, greedyPayment P k s τ i j ≤ s.b i}
lemma tau_eq (k : ℕ) (s : GreedyState n m) : greedyTauStar P k s = sSup (feas P k s) := rfl
lemma feas_closed (k : ℕ) (s : GreedyState n m) : IsClosed (feas P k s) := by
  have : feas P k s = {τ : ℝ | τ ≤ 1} ∩ ⋂ i, {τ : ℝ | ∑ j, greedyPayment P k s τ i j ≤ s.b i} := by
    ext τ; simp [feas]
  rw [this]
  exact (isClosed_le continuous_id continuous_const).inter
    (isClosed_iInter fun i => isClosed_le
      (continuous_finsetSum _ fun j _ => pay_continuous P k s i j) continuous_const)
lemma feas_bdd (k : ℕ) (s : GreedyState n m) : BddAbove (feas P k s) := ⟨1, fun _ hx => hx.1⟩
lemma zero_mem_feas (k : ℕ) (s : GreedyState n m) (ha : ∀ j, 0 ≤ s.a j) (hb : ∀ i, 0 ≤ s.b i) :
    (0 : ℝ) ∈ feas P k s := by
  refine ⟨by norm_num, fun i => ?_⟩
  rw [Finset.sum_eq_zero (fun j _ => pay_eq_zero_of_le P k s 0 i j (ha j))]
  exact hb i
lemma tau_mem (k : ℕ) (s : GreedyState n m) (ha : ∀ j, 0 ≤ s.a j) (hb : ∀ i, 0 ≤ s.b i) :
    greedyTauStar P k s ∈ feas P k s :=
  (feas_closed P k s).csSup_mem ⟨0, zero_mem_feas P k s ha hb⟩ (feas_bdd P k s)
lemma tau_le_one (k : ℕ) (s : GreedyState n m) (ha : ∀ j, 0 ≤ s.a j) (hb : ∀ i, 0 ≤ s.b i) :
    greedyTauStar P k s ≤ 1 := (tau_mem P k s ha hb).1
lemma progress (k : ℕ) (s : GreedyState n m) (ha : ∀ j, 0 ≤ s.a j) (hb : ∀ i, 0 ≤ s.b i)
    (hτ : greedyTauStar P k s < 1) :
    ∃ i, 0 < s.b i ∧ ∑ j, greedyPayment P k s (greedyTauStar P k s) i j = s.b i := by
  by_contra hcon
  push Not at hcon
  have hmem := tau_mem P k s ha hb
  obtain ⟨τs, hτs⟩ : ∃ τs, τs = greedyTauStar P k s := ⟨_, rfl⟩
  rw [← hτs] at hmem hτ hcon
  set F := univ.filter (fun i => 0 < s.b i) with hF
  let U : Set ℝ := ⋂ i ∈ F, {τ : ℝ | ∑ j, greedyPayment P k s τ i j < s.b i}
  have hU : IsOpen U := isOpen_biInter_finset fun i _ =>
    isOpen_lt (continuous_finsetSum _ fun j _ => pay_continuous P k s i j) continuous_const
  have hτU : τs ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq]
    intro i hi
    have hi' : 0 < s.b i := by simpa [hF] using hi
    exact lt_of_le_of_ne (hmem.2 i) (hcon i hi')
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU τs hτU
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min (ε / 2) ((1 - τs) / 2) := ⟨_, rfl⟩
  have hδ1 : δ ≤ ε / 2 := hδdef ▸ min_le_left _ _
  have hδ2 : δ ≤ (1 - τs) / 2 := hδdef ▸ min_le_right _ _
  have hδ : 0 < δ := by rw [hδdef]; exact lt_min (by linarith) (by linarith)
  have hmemδ : τs + δ ∈ feas P k s := by
    refine ⟨by linarith, fun i => ?_⟩
    by_cases hbi : 0 < s.b i
    · have hin : τs + δ ∈ U := hball (by
        rw [Metric.mem_ball, Real.dist_eq, show τs + δ - τs = δ by ring, abs_of_pos hδ]
        linarith)
      simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hin
      exact (hin i (by simpa [hF] using hbi)).le
    · have h0 : s.b i = 0 := le_antisymm (not_lt.mp hbi) (hb i)
      rw [Finset.sum_eq_zero (fun j _ => pay_eq_zero_of_b P k s _ i j h0.le), h0]
  have := le_csSup (feas_bdd P k s) hmemδ
  rw [← tau_eq, ← hτs] at this
  linarith
lemma sum_pay_i (k : ℕ) (s : GreedyState n m) (τ : ℝ) (j : Fin m) :
    ∑ i, greedyPayment P k s τ i j =
      if (greedyNplus P s j).Nonempty then max 0 (min (mu P k j) τ - s.a j) else 0 := by
  unfold greedyPayment
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  split_ifs with h
  · have hc : (0 : ℝ) < (greedyNplus P s j).card := by exact_mod_cast h.card_pos
    rw [mul_max_of_nonneg _ _ hc.le, mul_zero, mul_div_cancel₀ _ hc.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp
lemma sum_pay_i_le (k : ℕ) (s : GreedyState n m) (τ : ℝ) (j : Fin m) :
    ∑ i, greedyPayment P k s τ i j ≤ max 0 (min (mu P k j) τ - s.a j) := by
  rw [sum_pay_i]; split_ifs
  · exact le_rfl
  · exact le_max_left _ _
lemma step_a (k : ℕ) (s : GreedyState n m) (j : Fin m) : (greedyInnerStep P k s).a j =
    s.a j + ∑ i, greedyPayment P k s (greedyTauStar P k s) i j := rfl
lemma step_b (k : ℕ) (s : GreedyState n m) (i : Fin n) : (greedyInnerStep P k s).b i =
    s.b i - ∑ j, greedyPayment P k s (greedyTauStar P k s) i j := rfl
lemma step_a_ge (k : ℕ) (s : GreedyState n m) (j : Fin m) : s.a j ≤ (greedyInnerStep P k s).a j := by
  rw [step_a]; linarith [Finset.sum_nonneg fun i (_ : i ∈ univ) =>
    pay_nonneg P k s (greedyTauStar P k s) i j]
lemma step_b_le (k : ℕ) (s : GreedyState n m) (i : Fin n) : (greedyInnerStep P k s).b i ≤ s.b i := by
  rw [step_b]; linarith [Finset.sum_nonneg fun j (_ : j ∈ univ) =>
    pay_nonneg P k s (greedyTauStar P k s) i j]
lemma step_b_zero (k : ℕ) (s : GreedyState n m) (i : Fin n) (h : s.b i = 0) :
    (greedyInnerStep P k s).b i = 0 := by
  rw [step_b, Finset.sum_eq_zero (fun j _ => pay_eq_zero_of_b P k s _ i j h.le), h]; simp
structure Inv (P : Profile n m) (k : ℕ) (s : GreedyState n m) : Prop where
  a_nonneg : ∀ j, 0 ≤ s.a j
  a_le : ∀ j, s.a j ≤ mu P k j
  b_nonneg : ∀ i, 0 ≤ s.b i
  b_le : ∀ i, s.b i ≤ 1 / (n : ℝ)
  total : ∑ j, s.a j + ∑ i, s.b i = 1
lemma step_inv {k : ℕ} {s : GreedyState n m} (h : Inv P k s) : Inv P k (greedyInnerStep P k s) := by
  have hmem := tau_mem P k s h.a_nonneg h.b_nonneg
  refine ⟨fun j => (h.a_nonneg j).trans (step_a_ge P k s j), fun j => ?_, fun i => ?_,
    fun i => (step_b_le P k s i).trans (h.b_le i), ?_⟩
  · rw [step_a]
    have h1 := sum_pay_i_le P k s (greedyTauStar P k s) j
    have h2 : max 0 (min (mu P k j) (greedyTauStar P k s) - s.a j) ≤ mu P k j - s.a j :=
      max_le (by linarith [h.a_le j]) (by linarith [min_le_left (mu P k j) (greedyTauStar P k s)])
    linarith
  · rw [step_b]; linarith [hmem.2 i]
  · have := h.total
    simp only [step_a, step_b, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun j i => greedyPayment P k s (greedyTauStar P k s) i j)]
    linarith
lemma iter_inv {k : ℕ} {s : GreedyState n m} (h : Inv P k s) (r : ℕ) :
    Inv P k (greedyInnerIter P k s r) := by
  induction r with
  | zero => exact h
  | succ r ih => exact step_inv P ih
lemma iter_a_ge (k : ℕ) (s : GreedyState n m) (r : ℕ) (j : Fin m) :
    s.a j ≤ (greedyInnerIter P k s r).a j := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact ih.trans (step_a_ge P k _ j)
lemma iter_b_zero (k : ℕ) (s : GreedyState n m) (r : ℕ) (i : Fin n) (h : s.b i = 0) :
    (greedyInnerIter P k s r).b i = 0 := by
  induction r with
  | zero => exact h
  | succ r ih => exact step_b_zero P k _ i ih
lemma terminates {k : ℕ} {s : GreedyState n m} (h : Inv P k s) : GreedyInnerTerminates P k s := by
  by_contra hnt
  unfold GreedyInnerTerminates at hnt
  push Not at hnt
  have hlt : ∀ r, greedyTauStar P k (greedyInnerIter P k s r) < 1 := fun r =>
    lt_of_le_of_ne (tau_le_one P k _ (iter_inv P h r).a_nonneg (iter_inv P h r).b_nonneg) (hnt r)
  have hcard : ∀ r, r ≤ (univ.filter (fun i => (greedyInnerIter P k s r).b i = 0)).card := by
    intro r
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      obtain ⟨i0, hpos, heq⟩ := progress P k _ (iter_inv P h r).a_nonneg
        (iter_inv P h r).b_nonneg (hlt r)
      have hnot : i0 ∉ univ.filter (fun i => (greedyInnerIter P k s r).b i = 0) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hpos.ne'
      have hsub : insert i0 (univ.filter (fun i => (greedyInnerIter P k s r).b i = 0)) ⊆
          univ.filter (fun i => (greedyInnerIter P k s (r + 1)).b i = 0) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        show (greedyInnerStep P k (greedyInnerIter P k s r)).b x = 0
        rcases hx with rfl | hx
        · rw [step_b, heq]; ring
        · exact step_b_zero P k _ x hx
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at this
      omega
  have h1 := hcard (n + 1)
  have h2 := Finset.card_le_univ (univ.filter (fun i => (greedyInnerIter P k s (n + 1)).b i = 0))
  simp only [Fintype.card_fin] at h2
  omega
lemma loop_spec {k : ℕ} {s : GreedyState n m} (h : Inv P k s) :
    ∃ s0, Inv P k s0 ∧ greedyTauStar P k s0 = 1 ∧
      greedyInnerLoop P k s = greedyInnerStep P k s0 := by
  have ht := terminates P h
  refine ⟨greedyInnerIter P k s (Nat.find ht), iter_inv P h _, Nat.find_spec ht, ?_⟩
  unfold greedyInnerLoop
  rw [dif_pos ht]
lemma loop_inv {k : ℕ} {s : GreedyState n m} (h : Inv P k s) : Inv P k (greedyInnerLoop P k s) := by
  obtain ⟨s0, h0, -, heq⟩ := loop_spec P h
  rw [heq]; exact step_inv P h0
lemma loop_a_ge (k : ℕ) (s : GreedyState n m) (j : Fin m) : s.a j ≤ (greedyInnerLoop P k s).a j := by
  unfold greedyInnerLoop
  split_ifs
  · exact (iter_a_ge P k s _ j).trans (step_a_ge P k _ j)
  · exact le_rfl
lemma loop_b_zero (k : ℕ) (s : GreedyState n m) (i : Fin n) (h : s.b i = 0) :
    (greedyInnerLoop P k s).b i = 0 := by
  unfold greedyInnerLoop
  split_ifs
  · exact step_b_zero P k _ i (iter_b_zero P k s _ i h)
  · exact h
lemma inv_mono {k k' : ℕ} {s : GreedyState n m} (h : Inv P k s) (hkk' : k ≤ k') (hk' : k' ≤ n) :
    Inv P k' s :=
  ⟨h.a_nonneg, fun j => (h.a_le j).trans (mu_mono P j hkk' hk'), h.b_nonneg, h.b_le, h.total⟩
lemma outer_succ (k : ℕ) : greedyOuter P (k + 1) = greedyInnerLoop P (k + 1) (greedyOuter P k) := rfl
lemma outer_inv (hn : 1 ≤ n) : ∀ k ≤ n, Inv P k (greedyOuter P k) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun j => le_rfl, fun j => by simp [greedyOuter, greedyInit, mu_zero],
      fun i => by simp [greedyOuter, greedyInit], fun i => le_rfl, ?_⟩
    simp only [greedyOuter, greedyInit, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, zero_add]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  | succ k ih =>
    intro hk
    rw [outer_succ]
    exact loop_inv P (inv_mono P (ih (by omega)) (by omega) hk)
lemma outer_a_mono {k k' : ℕ} (hkk' : k ≤ k') (j : Fin m) :
    (greedyOuter P k).a j ≤ (greedyOuter P k').a j := by
  induction k', hkk' using Nat.le_induction with
  | base => exact le_rfl
  | succ k' _ ih => rw [outer_succ]; exact ih.trans (loop_a_ge P _ _ j)
lemma outer_b_zero {k k' : ℕ} (hkk' : k ≤ k') (i : Fin n) (h : (greedyOuter P k).b i = 0) :
    (greedyOuter P k').b i = 0 := by
  induction k', hkk' using Nat.le_induction with
  | base => exact h
  | succ k' _ ih => rw [outer_succ]; exact loop_b_zero P _ _ i ih
lemma outer_end (hn : 1 ≤ n) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (j : Fin m) :
    (greedyOuter P k).a j = mu P k j ∨
      ∀ i, (greedyOuter P k).a j < vote P i j → (greedyOuter P k).b i = 0 := by
  obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
  have hinv := inv_mono P (outer_inv P hn k0 (by omega)) (Nat.le_succ k0) hkn
  obtain ⟨s0, h0, hτ, heq⟩ := loop_spec P hinv
  rw [outer_succ, heq]
  by_cases hN : (greedyNplus P s0 j).Nonempty
  · left
    rw [step_a, sum_pay_i, if_pos hN, hτ, min_eq_left (mu_le_one P _ j),
      max_eq_right (by linarith [h0.a_le j])]
    ring
  · right
    intro i hi
    apply step_b_zero
    have hlt : s0.a j < vote P i j := lt_of_le_of_lt (step_a_ge P _ s0 j) hi
    by_contra hb
    have hbpos : 0 < s0.b i := lt_of_le_of_ne (h0.b_nonneg i) (Ne.symm hb)
    have hel : i ∈ greedyEligible P s0 j := by
      simp only [greedyEligible, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hbpos, hlt⟩
    obtain ⟨i', hi', hmax⟩ := Finset.exists_max_image (greedyEligible P s0 j) (fun i => vote P i j)
      ⟨i, hel⟩
    apply hN
    exact ⟨i', by simp only [greedyNplus, Finset.mem_filter]; exact ⟨hi', hmax⟩⟩
lemma final_b_zero (hn : 1 ≤ n) (i : Fin n) : (greedyOuter P n).b i = 0 := by
  have hinv := outer_inv P hn n le_rfl
  by_contra hb
  have hbpos : 0 < (greedyOuter P n).b i := lt_of_le_of_ne (hinv.b_nonneg i) (Ne.symm hb)
  have hsb : (greedyOuter P n).b i ≤ ∑ i', (greedyOuter P n).b i' :=
    Finset.single_le_sum (fun i' _ => hinv.b_nonneg i') (Finset.mem_univ i)
  have hsum : ∑ j, (greedyOuter P n).a j < ∑ j, vote P i j := by
    rw [sum_vote]; linarith [hinv.total]
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt hsum
  rcases outer_end P hn n hn le_rfl j with h | h
  · linarith [vote_le_mu_n P i j]
  · exact hb (h i hj)
end GD
open Finset in
theorem greedyDecomp_cert {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) (P : Profile n m) :
    (greedyDecomp P : Fin m → ℝ) ∈ stdSimplex ℝ (Fin m) ∧
    UpperRangeRespectAt P (greedyDecomp P) ∧
    ∃ K : Fin n → ℕ, (∀ i, 1 ≤ K i ∧ K i ≤ n) ∧
      (∀ k, 1 ≤ k → k ≤ n →
        ((univ.filter (fun i => K i ≤ k)).card : ℝ) / n ≤
          overlap (greedyDecomp P) (fun j => mu P k j)) ∧
      (∀ (i : Fin n) (j : Fin m) (k : ℕ), 1 ≤ k → k ≤ n →
        (greedyDecomp P : Fin m → ℝ) j < mu P k j →
        (greedyDecomp P : Fin m → ℝ) j < vote P i j → K i ≤ k) := by
  have hgd : (greedyDecomp P : Fin m → ℝ) = (greedyOuter P n).a := rfl
  rw [hgd]
  have hinv := GD.outer_inv P hn n le_rfl
  have hex : ∀ i, ∃ k, 1 ≤ k ∧ k ≤ n ∧ (greedyOuter P k).b i = 0 :=
    fun i => ⟨n, hn, le_rfl, GD.final_b_zero P hn i⟩
  classical
  refine ⟨⟨hinv.a_nonneg, ?_⟩, fun j => ?_, fun i => Nat.find (hex i), fun i => ?_, ?_, ?_⟩
  · have := hinv.total
    rw [Finset.sum_eq_zero (fun i _ => GD.final_b_zero P hn i)] at this
    linarith
  · obtain ⟨i, hi⟩ := exists_vote_eq_mu P hn le_rfl j
    exact ⟨i, hi ▸ hinv.a_le j⟩
  · obtain ⟨h1, h2, -⟩ := Nat.find_spec (hex i)
    exact ⟨h1, h2⟩
  · intro k hk1 hkn
    have hk := GD.outer_inv P hn k hkn
    have hzero : ∀ i, Nat.find (hex i) ≤ k → (greedyOuter P k).b i = 0 := by
      intro i hi
      obtain ⟨-, -, h0⟩ := Nat.find_spec (hex i)
      exact GD.outer_b_zero P hi i h0
    have hb_le : ∑ i, (greedyOuter P k).b i ≤
        ∑ i, (if Nat.find (hex i) ≤ k then (0 : ℝ) else 1 / (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with h
      · rw [hzero i h]
      · exact hk.b_le i
    rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul, zero_add] at hb_le
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n))) (fun i => Nat.find (hex i) ≤ k)
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hov : ∑ j, (greedyOuter P k).a j ≤ overlap (greedyOuter P n).a (fun j => mu P k j) := by
      unfold overlap
      apply Finset.sum_le_sum
      intro j _
      exact le_min (GD.outer_a_mono P hkn j) (hk.a_le j)
    have htot := hk.total
    have hcR : ((univ.filter (fun i => Nat.find (hex i) ≤ k)).card : ℝ) +
        ((univ.filter (fun i => ¬ Nat.find (hex i) ≤ k)).card : ℝ) = n := by exact_mod_cast hcard
    rw [div_le_iff₀ hnR]
    have : ((univ.filter (fun i => ¬ Nat.find (hex i) ≤ k)).card : ℝ) * (1 / (n : ℝ)) * n =
        ((univ.filter (fun i => ¬ Nat.find (hex i) ≤ k)).card : ℝ) := by field_simp
    nlinarith
  · intro i j k hk1 hkn hlt hv
    have hle := GD.outer_a_mono P hkn j
    rcases GD.outer_end P hn k hk1 hkn j with h | h
    · linarith
    · exact Nat.find_min' (hex i) ⟨hk1, hkn, h i (lt_of_le_of_lt hle hv)⟩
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
namespace BudgetWelfare
open Finset
theorem greedyDecomp_propSpendingAt {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) (P : Profile n m) :
    PropSpendingAt P (greedyDecomp P) := by
  classical
  obtain ⟨-, -, K, hK, hA, hB⟩ := greedyDecomp_cert hn hm P
  intro k hk hkn
  set a : Fin m → ℝ := greedyDecomp P
  by_cases hall : ∀ j, mu P k j ≤ a j
  · have : overlap a (fun j => mu P k j) = ∑ j, mu P k j := by
      unfold overlap
      exact Finset.sum_congr rfl (fun j _ => min_eq_right (hall j))
    rw [this]; exact min_le_right _ _
  · push Not at hall
    obtain ⟨j0, hj0⟩ := hall
    have hcnt := (lt_mu_iff P hk hkn j0 (a j0)).1 hj0
    have hsub : univ.filter (fun i => a j0 < vote P i j0) ⊆ univ.filter (fun i => K i ≤ k) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact hB i j0 k hk hkn hj0 hi
    have hc := (hcnt.trans (card_le_card hsub))
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hcR : ((n : ℝ) - k + 1) ≤ ((univ.filter (fun i => K i ≤ k)).card : ℝ) := by
      have : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) - k + 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← this]; exact_mod_cast hc
    calc min (((n : ℝ) - k + 1) / n) (∑ j, mu P k j) ≤ ((n : ℝ) - k + 1) / n := min_le_left _ _
      _ ≤ ((univ.filter (fun i => K i ≤ k)).card : ℝ) / n :=
          div_le_div_of_nonneg_right hcR hn'.le
      _ ≤ overlap a (fun j => mu P k j) := hA k hk hkn
theorem lemma_3_greedyDecomp_prop_spending' : PropSpending greedyDecomp :=
  fun _ _ hn hm P => greedyDecomp_propSpendingAt hn hm P
end BudgetWelfare
namespace BudgetWelfare
theorem corollary_2_greedyDecomp_alphaStar' :
    AttainsApprox greedyDecomp (fun n _ => alphaStar n) := by
  intro n m hn hm P b hb
  obtain ⟨hs, hu, -⟩ := greedyDecomp_cert hn hm P
  exact T1.main n m hn hm P _ hs hu (greedyDecomp_propSpendingAt hn hm P) b hb
end BudgetWelfare
open BudgetWelfare in
theorem solution :
    AttainsApprox greedyDecomp (fun n _ => alphaStar n) := corollary_2_greedyDecomp_alphaStar'
