-- Prove2me | solution 1 for CorrKClust.BalancedPivot.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:14:57.922474+00:00
-- url     : https://prove2.me/submissions/3bf0f1f5-034c-4c2f-adc7-9be9389389ef

import Definitions.hex_46.hex_6a.Def_CorrKClust_BalancedPivot_Analysis

open Classical

namespace CorrKClust.BalancedPivot.L31

/-- Ordered-pair disagreement indicator. -/
noncomputable def dis {V L : Type*} (G : SimpleGraph V) (f : V → L) (x w : V) : ℤ :=
  if x ≠ w ∧ ((G.Adj x w ∧ f x ≠ f w) ∨ (¬ G.Adj x w ∧ f x = f w)) then 1 else 0

lemma rel_symm {V L : Type*} (G : SimpleGraph V) (f : V → L) (x w : V)
    (h : x ≠ w ∧ ((G.Adj x w ∧ f x ≠ f w) ∨ (¬ G.Adj x w ∧ f x = f w))) :
    w ≠ x ∧ ((G.Adj w x ∧ f w ≠ f x) ∨ (¬ G.Adj w x ∧ f w = f x)) := by
  refine ⟨Ne.symm h.1, ?_⟩
  rw [G.adj_comm]
  rcases h.2 with h | h
  · exact Or.inl ⟨h.1, Ne.symm h.2⟩
  · exact Or.inr ⟨h.1, h.2.symm⟩

lemma dis_symm {V L : Type*} (G : SimpleGraph V) (f : V → L) (x w : V) :
    dis G f x w = dis G f w x := by
  unfold dis
  congr 1
  exact propext ⟨rel_symm G f x w, rel_symm G f w x⟩

lemma two_cost {V L : Type*} [Fintype V] (G : SimpleGraph V) (f : V → L) :
    2 * (cost G f : ℤ) = ∑ x, ∑ w, dis G f x w := by
  let H : SimpleGraph V :=
    { Adj := fun x w => x ≠ w ∧ ((G.Adj x w ∧ f x ≠ f w) ∨ (¬ G.Adj x w ∧ f x = f w))
      symm := ⟨fun x w h => rel_symm G f x w h⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have hdeg := H.sum_degrees_eq_twice_card_edges
  have hE : cost G f = H.edgeFinset.card := by
    unfold cost pairCount
    congr 1
    ext e
    induction e using Sym2.ind with
    | h x w =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨u, v, he, huv, hP⟩
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨huv, hP⟩
        · exact H.adj_symm ⟨huv, hP⟩
      · rintro h
        exact ⟨x, w, rfl, h⟩
  rw [hE, show (2 * (H.edgeFinset.card : ℤ)) = ((2 * H.edgeFinset.card : ℕ) : ℤ) by push_cast; ring,
    ← hdeg]
  push_cast
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  unfold dis
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  simp
  rfl

lemma two_cost_update {V L : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f : V → L) (u : V) (c : L) :
    2 * (cost G (Function.update f u c) : ℤ) - 2 * cost G f =
      2 * ∑ w, (dis G (Function.update f u c) u w - dis G f u w) := by
  rw [two_cost, two_cost, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have key : ∀ x w, dis G (Function.update f u c) x w - dis G f x w =
      (if x = u then dis G (Function.update f u c) u w - dis G f u w else 0) +
      (if w = u then dis G (Function.update f u c) u x - dis G f u x else 0) := by
    intro x w
    by_cases hx : x = u
    · subst hx
      by_cases hw : w = x
      · subst hw; simp [dis]
      · simp [hw]
    · by_cases hw : w = u
      · subst hw; simp [hx, dis_symm G _ x w]
      · simp only [hx, hw, if_false, add_zero]
        unfold dis
        rw [Function.update_of_ne hx, Function.update_of_ne hw]
        simp
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun w _ => key x w))]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring

end CorrKClust.BalancedPivot.L31

open CorrKClust.BalancedPivot CorrKClust.BalancedPivot.L31 in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ} (hk : 0 < k)
    (Q : V → V) (hQ : IsCliquePartition G Q) :
    ∃ f : V → Fin k, cost G f = optK G k ∧
      ∀ u v, Q u = Q v → f u = f v := by
  have hne : {a : ℕ | ∃ f : V → Fin k, cost G f = a}.Nonempty :=
    ⟨_, fun _ => ⟨0, hk⟩, rfl⟩
  obtain ⟨f, hf⟩ := Nat.sInf_mem hne
  have hle : ∀ g : V → Fin k, optK G k ≤ cost G g := fun g => Nat.sInf_le ⟨g, rfl⟩
  refine ⟨f, hf, fun u v huv => ?_⟩
  by_contra hfuv
  have huv' : u ≠ v := by rintro rfl; exact hfuv rfl
  have h1 := two_cost_update G f u (f v)
  have h2 := two_cost_update G f v (f u)
  have hsum : ∑ w, ((dis G (Function.update f u (f v)) u w - dis G f u w) + (dis G (Function.update f v (f u)) v w - dis G f v w)) = -2 := by
    have hpt : ∀ w, (dis G (Function.update f u (f v)) u w - dis G f u w) + (dis G (Function.update f v (f u)) v w - dis G f v w) =
        (if w = u then -1 else 0) + (if w = v then -1 else 0) := by
      intro w
      have hadj : G.Adj u v := (hQ u v huv').2 huv
      by_cases hwu : w = u
      · subst hwu
        simp [dis, huv', Ne.symm huv', Ne.symm hfuv, hadj.symm]
      by_cases hwv : w = v
      · subst hwv
        simp [dis, huv', Ne.symm huv', hfuv, hadj]
      have e1 : G.Adj u w ↔ Q u = Q w := hQ u w (Ne.symm hwu)
      have e2 : G.Adj v w ↔ Q v = Q w := hQ v w (Ne.symm hwv)
      simp only [dis, Function.update_self, Function.update_of_ne hwu, Function.update_of_ne hwv,
        hwu, hwv, if_false, e1, e2, huv, ne_eq, Ne.symm hwu, Ne.symm hwv, not_false_eq_true,
        true_and]
      by_cases hq : Q v = Q w <;> simp [hq]
    simp_rw [hpt, Finset.sum_add_distrib]
    simp
  rw [Finset.sum_add_distrib] at hsum
  have c1 := hle (Function.update f u (f v))
  have c2 := hle (Function.update f v (f u))
  have hf' : cost G f = optK G k := hf
  rw [← hf'] at c1 c2
  have : (cost G f : ℤ) ≤ cost G (Function.update f u (f v)) := by exact_mod_cast c1
  have : (cost G f : ℤ) ≤ cost G (Function.update f v (f u)) := by exact_mod_cast c2
  omega
