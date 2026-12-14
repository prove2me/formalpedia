-- Prove2me | solution 1 for SingleOrSample.supporting_prices
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:14:05.666548+00:00
-- url     : https://prove2.me/submissions/70eca608-e071-4671-aba3-39bc446118a3

import Mathlib
import Definitions.hex_a0.hex_62.Def_SubsamplingSM_Offline_IsSubmodular
import Definitions.hex_0a.hex_a5.Def_SingleOrSample_IsValuation
import Definitions.hex_91.hex_fc.Def_SingleOrSample_chainPrice

open SingleOrSample

private lemma prefix_append_last {m : ℕ} (l : List (Fin m)) (x e : Fin m)
    (he : e ∈ l ++ [x]) :
    (l ++ [x]).takeWhile (· ≠ e) = l.takeWhile (· ≠ e) := by
  induction l with
  | nil =>
    simp at he
    simp [he]
  | cons a l ih =>
    by_cases h : a = e
    · simp [h]
    · have he' : e ∈ l ++ [x] := (List.mem_cons.mp he).resolve_left (Ne.symm h)
      simpa [h] using ih he'

private lemma marginal_sums {m : ℕ} (v : Finset (Fin m) → ℝ) (hv : IsValuation v)
    (hsub : SubsamplingSM.Offline.IsSubmodular v) (l : List (Fin m)) (hd : l.Nodup) :
    (∑ e ∈ l.toFinset, chainMarginal v l e) = v l.toFinset ∧
    ∀ Q ⊆ l.toFinset, ∑ e ∈ Q, chainMarginal v l e ≤ v Q := by
  induction l using List.reverseRecOn with
  | nil => simp [hv.2]
  | append_singleton l x ih =>
    have hnd : x ∉ l ∧ l.Nodup := by simpa using List.nodup_append_comm.mp hd
    have hx : x ∉ l.toFinset := by simpa using hnd.1
    obtain ⟨htotal, hbound⟩ := ih hnd.2
    have hset : (l ++ [x]).toFinset = insert x l.toFinset := by
      simp [Finset.union_singleton]
    have hsum (Q : Finset (Fin m)) (hQ : Q ⊆ insert x l.toFinset) :
        ∑ e ∈ Q, chainMarginal v (l ++ [x]) e = ∑ e ∈ Q, chainMarginal v l e := by
      refine Finset.sum_congr rfl fun e he => ?_
      have hm : e ∈ l ++ [x] := List.mem_toFinset.mp (hset.symm ▸ hQ he)
      unfold chainMarginal
      rw [prefix_append_last l x e hm]
    have hprefix : l.takeWhile (· ≠ x) = l := by
      apply List.takeWhile_eq_self_iff.mpr
      intro y hy
      exact decide_eq_true (show y ≠ x from fun h => hnd.1 (h ▸ hy))
    have hlast : chainMarginal v l x = v (insert x l.toFinset) - v l.toFinset := by
      rw [chainMarginal, hprefix, Finset.union_singleton]
    rw [hset]
    constructor
    · rw [hsum _ (Finset.Subset.refl _), Finset.sum_insert hx, hlast, htotal, sub_add_cancel]
    · intro Q hQ
      rw [hsum Q hQ]
      by_cases hxQ : x ∈ Q
      · have herase := Finset.subset_insert_iff.mp hQ
        have hstep := hsub _ _ x herase hx
        rw [Finset.insert_erase hxQ] at hstep
        rw [← Finset.add_sum_erase _ _ hxQ, hlast]
        exact (add_le_add hstep (hbound _ herase)).trans_eq (sub_add_cancel _ _)
      · exact hbound Q ((Finset.subset_insert_iff_of_notMem hxQ).mp hQ)

theorem solution {m n : ℕ} (v : Finset (Fin m) → ℝ) (hv : IsValuation v)
    (hsub : SubsamplingSM.Offline.IsSubmodular v) (P : Fin m → Fin n)
    (hP : ∀ b, 1 ≤ v (bundle P b)) (order : Fin n → List (Fin m))
    (hnodup : ∀ b, (order b).Nodup) (hmem : ∀ b e, e ∈ order b ↔ P e = b) (b : Fin n) :
    ∑ e ∈ bundle P b, chainPrice v P order e = 1 ∧
    (∀ e ∈ bundle P b, 0 ≤ chainPrice v P order e ∧ chainPrice v P order e ≤ 1) ∧
    ∀ Q ⊆ bundle P b, ∑ e ∈ Q, chainPrice v P order e ≤ v Q := by
  have hb : (order b).toFinset = bundle P b := by
    ext e
    simp [bundle, hmem]
  have hm := marginal_sums v hv hsub (order b) (hnodup b)
  rw [hb] at hm
  have hpos : 0 < v (bundle P b) := zero_lt_one.trans_le (hP b)
  have hprice (Q : Finset (Fin m)) (hQ : Q ⊆ bundle P b) :
      ∑ e ∈ Q, chainPrice v P order e =
        (∑ e ∈ Q, chainMarginal v (order b) e) / v (bundle P b) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun e he => ?_
    have he' : P e = b := (Finset.mem_filter.mp (hQ he)).2
    rw [chainPrice, he']
  have hone : ∑ e ∈ bundle P b, chainPrice v P order e = 1 := by
    rw [hprice _ (Finset.Subset.refl _), hm.1, div_self hpos.ne']
  have hnonneg (e : Fin m) (_ : e ∈ bundle P b) : 0 ≤ chainPrice v P order e := by
    unfold chainPrice chainMarginal
    exact div_nonneg (sub_nonneg.mpr (hv.1 _ _ Finset.subset_union_left))
      (zero_le_one.trans (hP _))
  refine ⟨hone, fun e he => ⟨hnonneg e he, ?_⟩, ?_⟩
  · exact (Finset.single_le_sum hnonneg he).trans_eq hone
  · intro Q hQ
    rw [hprice Q hQ, div_le_iff₀ hpos]
    have hQ0 : 0 ≤ v Q := hv.2 ▸ hv.1 ∅ Q (Finset.empty_subset _)
    exact (hm.2 Q hQ).trans (le_mul_of_one_le_right hQ0 (hP b))
