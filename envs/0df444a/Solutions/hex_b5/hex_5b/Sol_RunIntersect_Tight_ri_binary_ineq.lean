-- Prove2me | solution 1 for RunIntersect.Tight.ri_binary_ineq
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-19T14:12:36.200972+00:00
-- url     : https://prove2.me/submissions/5becb573-c425-444d-8953-319deef48548

import Mathlib
import Definitions.hex_6f.hex_83.Def_RunIntersect_Tight_Setting
set_option autoImplicit false
open RunIntersect.Tight
private lemma union_fold_witness {α : Type*} [DecidableEq α] (v : α)
    (l : List (Finset α)) (h : v ∈ l.foldr (· ∪ ·) ∅) :
    ∃ s ∈ l, v ∈ s := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.foldr_cons, Finset.mem_union] at h
    rcases h with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨s,hs,hv⟩ := ih h
      exact ⟨s, by simp [hs], hv⟩
private lemma prefix_witness {α : Type*} [DecidableEq α] (v : α)
    (l : List (Finset α)) (k : ℕ) (h : v ∈ prefixUnion l k) :
    ∃ j < k, j < l.length ∧ v ∈ l.getD j ∅ := by
  obtain ⟨s,hs,hv⟩ := union_fold_witness v (l.take k) h
  obtain ⟨j,hj,hjs⟩ := List.mem_iff_getElem.mp hs
  have hj' : j < l.length := by simp only [List.length_take] at hj; omega
  have hjk : j < k := by simp only [List.length_take] at hj; omega
  refine ⟨j, hjk, hj', ?_⟩
  rw [List.getD_eq_getElem _ _ hj']
  rw [List.getElem_take] at hjs
  rwa [hjs]
private lemma bit_prod {α : Type*} (s : Finset α) (x : α → ℝ)
    (hx : ∀ v ∈ s, x v = 0 ∨ x v = 1) :
    (∏ v ∈ s, x v) = 0 ∨ (∏ v ∈ s, x v) = 1 := by
  classical
  by_cases h : ∃ v ∈ s, x v = 0
  · obtain ⟨v,hv,hz⟩ := h
    exact Or.inl (Finset.prod_eq_zero hv hz)
  · exact Or.inr (Finset.prod_eq_one fun v hv => (hx v hv).resolve_left fun hz => h ⟨v,hv,hz⟩)

theorem solution {α : Type*} [DecidableEq α] (e0 : Finset α)
    (l : List (Finset α)) (hsub : ∀ A ∈ l, A ⊆ e0) (hne : ∀ A ∈ l, A.Nonempty) (hri : IsRIOrder l)
    (u : ℕ → α) (hu : ∀ k < l.length, (Nset l k).Nonempty → u k ∈ Nset l k)
    (x : α → ℝ) (hx : ∀ v ∈ e0, x v = 0 ∨ x v = 1) :
    -(∑ k ∈ (Finset.range l.length).filter (fun k => (Nset l k).Nonempty), x (u k)) +
      (∑ v ∈ e0 \ prefixUnion l l.length, x v) +
      (∑ k ∈ Finset.range l.length, ∏ v ∈ l.getD k ∅, x v) - ∏ v ∈ e0, x v ≤
    (((Finset.range l.length).filter (fun k => Nset l k = ∅)).card : ℝ) +
      ((e0 \ prefixUnion l l.length).card : ℝ) - 1 := by
  classical
  let K := Finset.range l.length
  let U := e0 \ prefixUnion l l.length
  let P := fun k : ℕ => ∏ v ∈ l.getD k ∅, x v
  let q := fun k : ℕ => if (Nset l k).Nonempty then x (u k) else 1
  let d := fun k : ℕ => q k - P k
  let z := fun v : α => 1 - x v
  have hsub' (k : ℕ) (hk : k < l.length) : l.getD k ∅ ⊆ e0 := by
    apply hsub
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  have hP k (hk : k < l.length) : P k = 0 ∨ P k = 1 :=
    bit_prod _ _ (fun v hv => hx v (hsub' k hk hv))
  have hOld k (hk : k < l.length) (h : (Nset l k).Nonempty) :
      u k ∈ l.getD k ∅ ∧ u k ∈ prefixUnion l k :=
    Finset.mem_inter.mp (hu k hk h)
  have hd k (hk : k ∈ K) : 0 ≤ d k := by
    have hk' : k < l.length := Finset.mem_range.mp hk
    change 0 ≤ q k - P k
    by_cases h : (Nset l k).Nonempty
    · have hv := (hOld k hk' h).1
      rcases hx (u k) (hsub' k hk' hv) with hz | ho
      · have hzero : P k = 0 := Finset.prod_eq_zero hv hz
        simp [q,h,hz,hzero]
      · rcases hP k hk' with hp | hp <;> simp [q,h,ho,hp]
    · rcases hP k hk' with hp | hp <;> simp [q,h,hp]
  have hz v (hv : v ∈ U) : 0 ≤ z v := by
    rcases hx v (Finset.mem_sdiff.mp hv).1 with hh | hh <;> simp [z,hh]
  have hq : ∑ k ∈ K, q k =
      (∑ k ∈ K.filter (fun k => (Nset l k).Nonempty), x (u k)) +
      ((K.filter (fun k => Nset l k = ∅)).card : ℝ) := by
    have h1 : ∑ k ∈ K, (if Nset l k = ∅ then (1:ℝ) else 0) =
        ((K.filter (fun k => Nset l k = ∅)).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp
    rw [← h1, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : (Nset l k).Nonempty
    · simp [q, hk, hk.ne_empty]
    · have he := Finset.not_nonempty_iff_eq_empty.mp hk
      simp [q,hk,he]
  have hd_eq : ∑ k ∈ K, d k = (∑ k ∈ K, q k) - ∑ k ∈ K, P k :=
    Finset.sum_sub_distrib q P
  have hz_eq : ∑ v ∈ U, z v = (U.card : ℝ) - ∑ v ∈ U, x v := by
    simp [z,Finset.sum_sub_distrib]
  have hdef : 1 - (∏ v ∈ e0, x v) ≤ (∑ k ∈ K, d k) + ∑ v ∈ U, z v := by
    by_cases he : ∃ v ∈ e0, x v = 0
    · obtain ⟨v,hv,hv0⟩ := he
      rw [Finset.prod_eq_zero hv hv0, sub_zero]
      by_cases hvU : v ∈ U
      · have hvz : z v = 1 := by simp [z,hv0]
        have hsum := Finset.single_le_sum hz hvU
        linarith [Finset.sum_nonneg hd]
      · have hpref : v ∈ prefixUnion l l.length := by
          by_contra hn
          exact hvU (Finset.mem_sdiff.mpr ⟨hv,hn⟩)
        obtain ⟨j,_,hj,hvJ⟩ := prefix_witness v l l.length hpref
        let Q := fun k => k < l.length ∧ ∃ a ∈ l.getD k ∅, x a = 0
        have hex : ∃ k, Q k := ⟨j,hj,v,hvJ,hv0⟩
        let k := Nat.find hex
        obtain ⟨hk,a,ha,ha0⟩ : Q k := Nat.find_spec hex
        have hp : P k = 0 := Finset.prod_eq_zero ha ha0
        have hq1 : q k = 1 := by
          by_cases h : (Nset l k).Nonempty
          · rw [show q k = x (u k) by simp [q,h]]
            have hold := hOld k hk h
            rcases hx (u k) (hsub' k hk hold.1) with h0 | h1
            · obtain ⟨i,hi,hli,hui⟩ := prefix_witness (u k) l k hold.2
              exact (Nat.find_min hex hi ⟨hli,u k,hui,h0⟩).elim
            · exact h1
          · simp [q,h]
        have hdk : d k = 1 := by simp [d,hq1,hp]
        have hsum := Finset.single_le_sum hd (show k ∈ K from Finset.mem_range.mpr hk)
        linarith [Finset.sum_nonneg hz]
    · rw [Finset.prod_eq_one (fun v hv => (hx v hv).resolve_left (fun h => he ⟨v,hv,h⟩)), sub_self]
      exact add_nonneg (Finset.sum_nonneg hd) (Finset.sum_nonneg hz)
  change -(∑ k ∈ K.filter (fun k => (Nset l k).Nonempty), x (u k)) +
    (∑ v ∈ U, x v) + (∑ k ∈ K, P k) - ∏ v ∈ e0, x v ≤
    ((K.filter (fun k => Nset l k = ∅)).card : ℝ) + (U.card : ℝ) - 1
  rw [hd_eq, hz_eq, hq] at hdef
  linarith
