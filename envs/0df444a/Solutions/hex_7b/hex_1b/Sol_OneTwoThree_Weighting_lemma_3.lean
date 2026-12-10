-- Prove2me | solution 1 for OneTwoThree.Weighting.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T02:21:45.50392+00:00
-- url     : https://prove2.me/submissions/8088ddbe-0d4f-4e2f-9d64-737752e9a0a5

import Mathlib
import Definitions.hex_e6.hex_4f.Def_OneTwoThree_Weighting_Setting
import Definitions.hex_f4.hex_81.Def_OneTwoThree_Weighting_STFlow
import Definitions.hex_82.hex_bc.Def_OneTwoThree_Weighting_AuxNetwork

open Finset SimpleGraph OneTwoThree.Weighting

namespace OneTwoThreePortLem3

section MaxCutFlow

variable {N α : Type*} [DecidableEq N] [Fintype α]
variable (tail head : α → N) (cap : α → ℕ) (s t : N)

private def netOutflow (φ : α → ℕ) (x : N) : ℤ :=
  (∑ a ∈ univ.filter (fun a => tail a = x), (φ a : ℤ)) -
    ∑ a ∈ univ.filter (fun a => head a = x), (φ a : ℤ)

private lemma netOutflow_eq_zero_of_isSTFlow {φ : α → ℕ}
    (hφ : IsSTFlow tail head cap s t φ) {x : N} (hxs : x ≠ s) (hxt : x ≠ t) :
    netOutflow tail head φ x = 0 := by
  unfold netOutflow
  have hz : (∑ a ∈ univ.filter (fun a => head a = x), (φ a : ℤ)) =
      ∑ a ∈ univ.filter (fun a => tail a = x), (φ a : ℤ) := by
    exact_mod_cast hφ.2 x hxs hxt
  omega

private lemma flowValue_le_sum_cap {φ : α → ℕ} (hφ : IsSTFlow tail head cap s t φ) :
    flowValue tail head s φ ≤ ∑ a : α, (cap a : ℤ) := by
  unfold flowValue
  have h1 : ∑ a ∈ univ.filter (fun a => tail a = s), (φ a : ℤ) ≤ ∑ a : α, (cap a : ℤ) := by
    calc
      ∑ a ∈ univ.filter (fun a => tail a = s), (φ a : ℤ)
        ≤ ∑ a ∈ univ.filter (fun a => tail a = s), (cap a : ℤ) :=
            Finset.sum_le_sum fun a _ => by exact_mod_cast hφ.1 a
      _ ≤ ∑ a : α, (cap a : ℤ) :=
            Finset.sum_le_univ_sum_of_nonneg fun a => Int.natCast_nonneg _
  have h2 : (0 : ℤ) ≤ ∑ a ∈ univ.filter (fun a => head a = s), (φ a : ℤ) :=
    Finset.sum_nonneg fun a _ => Int.natCast_nonneg _
  omega

variable [Fintype N] [DecidableEq α]

omit [Fintype N] [DecidableEq α] in
private lemma sum_netOutflow_eq_cut (φ : α → ℕ) (X : Finset N) :
    ∑ x ∈ X, netOutflow tail head φ x =
      (∑ a ∈ univ.filter (fun a => tail a ∈ X ∧ head a ∉ X), (φ a : ℤ)) -
        ∑ a ∈ univ.filter (fun a => tail a ∉ X ∧ head a ∈ X), (φ a : ℤ) := by
  have h1 : ∀ x : N,
      (∑ a ∈ univ.filter (fun a => tail a = x), (φ a : ℤ)) =
        ∑ a : α, if tail a = x then (φ a : ℤ) else 0 := fun x => Finset.sum_filter _ _
  have h2 : ∀ x : N,
      (∑ a ∈ univ.filter (fun a => head a = x), (φ a : ℤ)) =
        ∑ a : α, if head a = x then (φ a : ℤ) else 0 := fun x => Finset.sum_filter _ _
  calc
    ∑ x ∈ X, netOutflow tail head φ x
      = ∑ x ∈ X, ((∑ a : α, if tail a = x then (φ a : ℤ) else 0) -
          ∑ a : α, if head a = x then (φ a : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_; rw [netOutflow, h1, h2]
    _ = (∑ x ∈ X, ∑ a : α, if tail a = x then (φ a : ℤ) else 0) -
          ∑ x ∈ X, ∑ a : α, if head a = x then (φ a : ℤ) else 0 := by rw [Finset.sum_sub_distrib]
    _ = (∑ a : α, ∑ x ∈ X, if tail a = x then (φ a : ℤ) else 0) -
          ∑ a : α, ∑ x ∈ X, if head a = x then (φ a : ℤ) else 0 := by
            rw [Finset.sum_comm, Finset.sum_comm (s := X)]
    _ = ∑ a : α, ((if tail a ∈ X then (φ a : ℤ) else 0) -
          if head a ∈ X then (φ a : ℤ) else 0) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
    _ = ∑ a : α, ((if tail a ∈ X ∧ head a ∉ X then (φ a : ℤ) else 0) -
          if tail a ∉ X ∧ head a ∈ X then (φ a : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ht : tail a ∈ X <;> by_cases hh : head a ∈ X <;> simp [ht, hh]
    _ = (∑ a ∈ univ.filter (fun a => tail a ∈ X ∧ head a ∉ X), (φ a : ℤ)) -
          ∑ a ∈ univ.filter (fun a => tail a ∉ X ∧ head a ∈ X), (φ a : ℤ) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]

private def resAdj (φ : α → ℕ) (u v : N) : Prop :=
  ∃ a : α, (tail a = u ∧ head a = v ∧ φ a < cap a) ∨ (head a = u ∧ tail a = v ∧ 0 < φ a)

omit [Fintype α] [Fintype N] [DecidableEq α] in
private lemma exists_nodup_res_chain (φ : α → ℕ) {u v : N}
    (h : Relation.ReflTransGen (resAdj tail head cap φ) u v) :
    ∃ l : List N, l.Nodup ∧ l.IsChain (resAdj tail head cap φ) ∧
      l.head? = some u ∧ l.getLast? = some v := by
  have hex : ∃ n : ℕ, ∃ l : List N, l.length = n ∧ l.IsChain (resAdj tail head cap φ) ∧
      l.head? = some u ∧ l.getLast? = some v := by
    induction h with
    | refl => exact ⟨1, [u], rfl, List.isChain_singleton u, rfl, rfl⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨n, l, _, hch, hhd, hlast⟩
      refine ⟨(l ++ [c]).length, l ++ [c], rfl, ?_, ?_, ?_⟩
      · cases l with
        | nil => simp at hlast
        | cons x xs =>
          rw [List.isChain_append]
          refine ⟨hch, List.isChain_singleton c, ?_⟩
          intro y hy z hz
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
          subst hz
          have hyb : y = b := by
            rw [Option.mem_def] at hy; rw [hy] at hlast; exact Option.some.inj hlast
          exact hyb ▸ hbc
      · cases l with
        | nil => simp at hhd
        | cons x xs => simpa using hhd
      · simp
  classical
  obtain ⟨l, hlen, hch, hhd, hlast⟩ := Nat.find_spec hex
  have hmin : ∀ l' : List N, l'.IsChain (resAdj tail head cap φ) →
      l'.head? = some u → l'.getLast? = some v → l.length ≤ l'.length := fun l' hch' hhd' hlast' => by
    rw [hlen]; exact Nat.find_min' hex ⟨l', rfl, hch', hhd', hlast'⟩
  refine ⟨l, ?_, hch, hhd, hlast⟩
  by_contra hnd
  rw [List.nodup_iff_injective_getElem] at hnd
  unfold Function.Injective at hnd
  push Not at hnd
  obtain ⟨i, j, heq, hne⟩ := hnd
  wlog hij : i.1 < j.1 generalizing i j
  · exact this j i heq.symm hne.symm (by have : i.1 ≠ j.1 := fun h => hne (Fin.ext h); omega)
  let l' : List N := l.take i.1 ++ l.drop j.1
  have hl'_len : l'.length < l.length := by
    simp only [l', List.length_append, List.length_take, List.length_drop]
    have := i.2; have := j.2; omega
  have hl'_hd : l'.head? = some u := by
    by_cases hi0 : i.1 = 0
    · have htake : l.take i.1 = [] := by simp [hi0]
      simp only [l', htake, List.nil_append]
      rw [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem j.2, ← heq]
      have h0lt : 0 < l.length := by omega
      have hhd0 : l[0] = u := by
        have := List.head?_eq_getElem? (l := l)
        rw [List.getElem?_eq_getElem h0lt, hhd] at this
        exact (Option.some.inj this).symm
      have hi_eq : l[i.1] = l[0] := by congr 1
      rw [hi_eq, hhd0]
    · have htake_ne : l.take i.1 ≠ [] := by
        intro h0; have := congr_arg List.length h0; simp at this; omega
      rw [List.head?_append_of_ne_nil _ htake_ne, List.head?_take]; simp [hi0, hhd]
  have hl'_last : l'.getLast? = some v := by
    have hdrop_ne : l.drop j.1 ≠ [] := by
      intro h0; have := congr_arg List.length h0; simp at this; have := j.2; omega
    rw [List.getLast?_append_of_ne_nil _ hdrop_ne, List.getLast?_drop]
    simp [Nat.not_le.mpr j.2, hlast]
  have hl'_ch : l'.IsChain (resAdj tail head cap φ) := by
    rw [List.isChain_append]
    refine ⟨hch.take i.1, hch.drop j.1, ?_⟩
    intro x hx y hy
    have hi_pos : 0 < i.1 := by
      by_contra h0
      have hi0 : i.1 = 0 := by omega
      simp [hi0] at hx
    have hx_eq : x = l[i.1 - 1]'(by omega) := by
      rw [List.getLast?_take] at hx
      rw [List.getElem?_eq_getElem (by omega)] at hx
      simp [show i.1 ≠ 0 by omega] at hx; exact hx.symm
    have hy_eq : y = l[j.1]'j.2 := by
      rw [List.head?_drop, List.getElem?_eq_getElem j.2] at hy; exact (Option.some.inj hy).symm
    rw [hx_eq, hy_eq, ← heq]
    have hrel := List.isChain_iff_getElem.mp hch (i.1 - 1) (by omega)
    have hidx : i.1 - 1 + 1 = i.1 := by omega
    simpa [hidx] using hrel
  exact absurd (hmin l' hl'_ch hl'_hd hl'_last) (Nat.not_le.mpr hl'_len)

omit [Fintype N] in
private lemma aug_one_step (φ : α → ℕ) (hφ : ∀ e, φ e ≤ cap e) (u v : N) (a : α) (b : Bool)
    (hstep : (b = true ∧ tail a = u ∧ head a = v ∧ φ a < cap a) ∨
             (b = false ∧ head a = u ∧ tail a = v ∧ 0 < φ a)) :
    let φ' : α → ℕ := fun e => if e = a then (if b then φ a + 1 else φ a - 1) else φ e
    (∀ e, φ' e ≤ cap e) ∧
    (∀ e, e ≠ a → φ' e = φ e) ∧
    (∀ x, netOutflow tail head φ' x =
      netOutflow tail head φ x + (if u = x then 1 else 0) - (if v = x then 1 else 0)) := by
  intro φ'
  have hdiff : ∀ e : α, (φ' e : ℤ) - (φ e : ℤ) =
      if e = a then (if b then (1 : ℤ) else -1) else 0 := by
    intro e; dsimp only [φ']; split_ifs with he hb
    · subst he; omega
    · subst he; rcases hstep with ⟨ht, _, _, _⟩ | ⟨_, _, _, hpos⟩
      · simp [hb] at ht
      · omega
    · simp
  refine ⟨?_, fun e he => by simp [φ', he], ?_⟩
  · intro e; dsimp only [φ']; split_ifs with he hb
    · subst he; rcases hstep with ⟨_, _, _, hlt⟩ | ⟨hf, _, _, _⟩
      · omega
      · simp [hb] at hf
    · subst he; have := hφ e; omega
    · exact hφ e
  · intro x
    have hsum_tail :
        (∑ e ∈ univ.filter (fun e => tail e = x), (φ' e : ℤ)) -
          (∑ e ∈ univ.filter (fun e => tail e = x), (φ e : ℤ)) =
        if tail a = x then (if b then (1 : ℤ) else -1) else 0 := by
      rw [← Finset.sum_sub_distrib]; simp_rw [hdiff]; rw [Finset.sum_filter]
      have hpoint : ∀ e : α,
          (if tail e = x then if e = a then if b then (1 : ℤ) else -1 else 0 else 0) =
          if e = a then (if tail a = x then if b then (1 : ℤ) else -1 else 0) else 0 := fun e => by
        by_cases he : e = a
        · subst he; simp
        · simp [he]
      simp_rw [hpoint]; simp
    have hsum_head :
        (∑ e ∈ univ.filter (fun e => head e = x), (φ' e : ℤ)) -
          (∑ e ∈ univ.filter (fun e => head e = x), (φ e : ℤ)) =
        if head a = x then (if b then (1 : ℤ) else -1) else 0 := by
      rw [← Finset.sum_sub_distrib]; simp_rw [hdiff]; rw [Finset.sum_filter]
      have hpoint : ∀ e : α,
          (if head e = x then if e = a then if b then (1 : ℤ) else -1 else 0 else 0) =
          if e = a then (if head a = x then if b then (1 : ℤ) else -1 else 0) else 0 := fun e => by
        by_cases he : e = a
        · subst he; simp
        · simp [he]
      simp_rw [hpoint]; simp
    have hnet : netOutflow tail head φ' x - netOutflow tail head φ x =
        (if tail a = x then (if b then (1 : ℤ) else -1) else 0) -
        (if head a = x then (if b then (1 : ℤ) else -1) else 0) := by
      unfold netOutflow; linarith [hsum_tail, hsum_head]
    rcases hstep with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩
    · simp only [↓reduceIte] at hnet; linarith
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnet
      by_cases h1 : tail a = x <;> by_cases h2 : head a = x <;> simp [h1, h2] at hnet ⊢ <;> omega

omit [Fintype N] in
private lemma exists_aug_of_nodup_chain (φ : α → ℕ) (hφ : ∀ e, φ e ≤ cap e) :
    ∀ (l : List N), l.Nodup → l.IsChain (resAdj tail head cap φ) →
      ∀ u v : N, l.head? = some u → l.getLast? = some v →
      ∃ φ' : α → ℕ, (∀ e, φ' e ≤ cap e) ∧
        (∀ e, (tail e ∉ l ∨ head e ∉ l) → φ' e = φ e) ∧
        (∀ x, netOutflow tail head φ' x =
          netOutflow tail head φ x + (if u = x then 1 else 0) - (if v = x then 1 else 0)) := by
  intro l; induction l with
  | nil => intro _ _ _ _ hhd; simp at hhd
  | cons a tl ih =>
    intro hnd hch u v hhd hlast
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
      exact ⟨φ, hφ, fun _ _ => rfl, fun x => by ring⟩
    | cons w rest =>
      rw [List.nodup_cons] at hnd; rw [List.isChain_cons_cons] at hch
      have hlast_tl : (w :: rest).getLast? = some v := by simpa [List.getLast?_cons_cons] using hlast
      obtain ⟨φ₁, hφ₁_cap, hφ₁_eq, hφ₁_net⟩ := ih hnd.2 hch.2 w v rfl hlast_tl
      rcases hch.1 with ⟨e₀, ⟨ht, hh, hlt⟩ | ⟨hh, ht, hpos⟩⟩
      · have he₀_eq : φ₁ e₀ = φ e₀ := hφ₁_eq e₀ (Or.inl (ht ▸ hnd.1))
        obtain ⟨hcap', heq', hnet'⟩ := aug_one_step tail head cap φ₁ hφ₁_cap a w e₀ true
          (Or.inl ⟨rfl, ht, hh, he₀_eq.symm ▸ hlt⟩)
        refine ⟨_, hcap', fun e he => ?_, fun x => ?_⟩
        · have he_ne : e ≠ e₀ := by
            intro h; subst h; rcases he with h1 | h2
            · exact h1 (ht ▸ List.mem_cons_self)
            · exact h2 (hh ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          have he_tl : tail e ∉ w :: rest ∨ head e ∉ w :: rest := by
            rcases he with h1 | h2
            · exact Or.inl fun hm => h1 (List.mem_cons_of_mem _ hm)
            · exact Or.inr fun hm => h2 (List.mem_cons_of_mem _ hm)
          exact (heq' e he_ne).trans (hφ₁_eq e he_tl)
        · rw [hnet' x, hφ₁_net x]; ring
      · have he₀_eq : φ₁ e₀ = φ e₀ := hφ₁_eq e₀ (Or.inr (hh ▸ hnd.1))
        obtain ⟨hcap', heq', hnet'⟩ := aug_one_step tail head cap φ₁ hφ₁_cap a w e₀ false
          (Or.inr ⟨rfl, hh, ht, he₀_eq.symm ▸ hpos⟩)
        refine ⟨_, hcap', fun e he => ?_, fun x => ?_⟩
        · have he_ne : e ≠ e₀ := by
            intro h; subst h; rcases he with h1 | h2
            · exact h1 (ht ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            · exact h2 (hh ▸ List.mem_cons_self)
          have he_tl : tail e ∉ w :: rest ∨ head e ∉ w :: rest := by
            rcases he with h1 | h2
            · exact Or.inl fun hm => h1 (List.mem_cons_of_mem _ hm)
            · exact Or.inr fun hm => h2 (List.mem_cons_of_mem _ hm)
          exact (heq' e he_ne).trans (hφ₁_eq e he_tl)
        · rw [hnet' x, hφ₁_net x]; ring

private theorem exists_maxFlow_minCut (hst : s ≠ t) :
    ∃ (φ : α → ℕ) (X : Finset N),
      IsSTFlow tail head cap s t φ ∧ s ∈ X ∧ t ∉ X ∧
      flowValue tail head s φ =
        ∑ a ∈ univ.filter (fun a => tail a ∈ X ∧ head a ∉ X), (cap a : ℤ) := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ φ : α → ℕ, IsSTFlow tail head cap s t φ ∧ flowValue tail head s φ = (k : ℤ)
  let M : ℕ := ∑ a : α, cap a
  have hP0 : P 0 := ⟨fun _ => 0, ⟨fun _ => Nat.zero_le _, fun _ _ _ => by simp⟩, by simp [flowValue]⟩
  let kmax : ℕ := Nat.findGreatest P M
  obtain ⟨φ, hφ, hφ_val⟩ := Nat.findGreatest_spec (Nat.zero_le M) hP0
  let X : Finset N := univ.filter fun v => Relation.ReflTransGen (resAdj tail head cap φ) s v
  have hsX : s ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have htX : t ∉ X := by
    intro htmem
    obtain ⟨l, hnd, hch, hhd, hlast⟩ := exists_nodup_res_chain tail head cap φ (mem_filter.mp htmem).2
    obtain ⟨φ', hφ'_cap, _, hφ'_net⟩ := exists_aug_of_nodup_chain tail head cap φ hφ.1 l hnd hch s t hhd hlast
    have hφ'_flow : IsSTFlow tail head cap s t φ' := by
      refine ⟨hφ'_cap, fun x hxs hxt => ?_⟩
      have hnet0 := hφ'_net x
      rw [netOutflow_eq_zero_of_isSTFlow tail head cap s t hφ hxs hxt] at hnet0
      simp only [hxs.symm, hxt.symm, ↓reduceIte, add_zero, sub_zero] at hnet0
      unfold netOutflow at hnet0
      have hz : (∑ a ∈ univ.filter (fun a => head a = x), (φ' a : ℤ)) =
          ∑ a ∈ univ.filter (fun a => tail a = x), (φ' a : ℤ) := by omega
      exact_mod_cast hz
    have hφ'_val : flowValue tail head s φ' = ((kmax + 1 : ℕ) : ℤ) := by
      have hns := hφ'_net s
      change flowValue tail head s φ' = flowValue tail head s φ +
        (if s = s then 1 else 0) - (if t = s then 1 else 0) at hns
      simp only [↓reduceIte, hst.symm] at hns; omega
    have hleM : kmax + 1 ≤ M := by
      have h1 := flowValue_le_sum_cap tail head cap s t hφ'_flow
      rw [hφ'_val] at h1
      have hM : (M : ℤ) = ∑ a : α, (cap a : ℤ) := by simp [M]
      omega
    have hge : kmax + 1 ≤ kmax := Nat.le_findGreatest hleM ⟨φ', hφ'_flow, hφ'_val⟩
    omega
  refine ⟨φ, X, hφ, hsX, htX, ?_⟩
  have hsum_lhs : ∑ x ∈ X, netOutflow tail head φ x = flowValue tail head s φ := by
    rw [Finset.sum_eq_single s]
    · rfl
    · intro x hx hxs; exact netOutflow_eq_zero_of_isSTFlow tail head cap s t hφ hxs (fun h => htX (h ▸ hx))
    · intro hnot; exact absurd hsX hnot
  have hcut := sum_netOutflow_eq_cut tail head φ X
  rw [hsum_lhs] at hcut
  have hfwd : ∑ a ∈ univ.filter (fun a => tail a ∈ X ∧ head a ∉ X), (φ a : ℤ) =
      ∑ a ∈ univ.filter (fun a => tail a ∈ X ∧ head a ∉ X), (cap a : ℤ) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_filter] at ha
    have hle := hφ.1 a
    have hnotlt : ¬ φ a < cap a := by
      intro hlt
      exact ha.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp ha.2.1).2.tail ⟨a, Or.inl ⟨rfl, rfl, hlt⟩⟩⟩)
    exact_mod_cast (by omega : φ a = cap a)
  have hbwd : ∑ a ∈ univ.filter (fun a => tail a ∉ X ∧ head a ∈ X), (φ a : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.mem_filter] at ha
    have hnotpos : ¬ 0 < φ a := by
      intro hpos
      exact ha.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp ha.2.2).2.tail ⟨a, Or.inr ⟨rfl, rfl, hpos⟩⟩⟩)
    exact_mod_cast (by omega : φ a = 0)
  rw [hcut, hfwd, hbwd, sub_zero]

end MaxCutFlow

section AuxMaxCut

variable {V : Type*} [Fintype V] [DecidableEq V]

private def crossCount (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  #(univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∈ B)

private lemma crossCount_comm (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossCount G A B = crossCount G B A := by
  unfold crossCount
  refine Finset.card_bij (fun p _ => p.swap) ?_ (fun _ _ _ _ h => Prod.swap_injective h) ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨hp.1.symm, hp.2.2, hp.2.1⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨q.swap, by simp [hq.1.symm, hq.2.1, hq.2.2], Prod.swap_swap q⟩

private lemma crossCount_union_left (G : SimpleGraph V) [DecidableRel G.Adj]
    {A₁ A₂ B : Finset V} (hdisj : Disjoint A₁ A₂) :
    crossCount G (A₁ ∪ A₂) B = crossCount G A₁ B + crossCount G A₂ B := by
  unfold crossCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; tauto
  · refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Finset.disjoint_left.mp hdisj h1.2.1 h2.2.1

private lemma crossCount_union_right (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B₁ B₂ : Finset V} (hdisj : Disjoint B₁ B₂) :
    crossCount G A (B₁ ∪ B₂) = crossCount G A B₁ + crossCount G A B₂ := by
  rw [crossCount_comm, crossCount_union_left G hdisj, crossCount_comm G B₁ A, crossCount_comm G B₂ A]

private lemma cutSize_eq_crossCount (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutSize G S = crossCount G S Sᶜ := by
  unfold cutSize crossCount; congr 1; ext p; simp

private lemma cutSize_sub_symmDiff (G : SimpleGraph V) [DecidableRel G.Adj] (S U : Finset V) :
    (cutSize G S : ℤ) - (cutSize G (symmDiff S U) : ℤ) =
      ((crossCount G (S ∩ U) (Sᶜ \ U) : ℤ) + (crossCount G (Sᶜ ∩ U) (S \ U) : ℤ)) -
      ((crossCount G (S ∩ U) (S \ U) : ℤ) + (crossCount G (Sᶜ ∩ U) (Sᶜ \ U) : ℤ)) := by
  rw [cutSize_eq_crossCount, cutSize_eq_crossCount]
  have hS : S = (S ∩ U) ∪ (S \ U) := by ext v; simp; tauto
  have hSc : Sᶜ = (Sᶜ ∩ U) ∪ (Sᶜ \ U) := by ext v; simp; tauto
  have hSU : symmDiff S U = (S \ U) ∪ (Sᶜ ∩ U) := by ext v; simp [Finset.mem_symmDiff]; tauto
  have hSUc : (symmDiff S U)ᶜ = (S ∩ U) ∪ (Sᶜ \ U) := by ext v; simp; tauto
  have hd1 : Disjoint (S ∩ U) (S \ U) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hd2 : Disjoint (Sᶜ ∩ U) (Sᶜ \ U) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hd3 : Disjoint (S \ U) (Sᶜ ∩ U) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hd4 : Disjoint (S ∩ U) (Sᶜ \ U) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have h1 : crossCount G S Sᶜ =
      crossCount G (S ∩ U) (Sᶜ ∩ U) + crossCount G (S ∩ U) (Sᶜ \ U) +
      crossCount G (S \ U) (Sᶜ ∩ U) + crossCount G (S \ U) (Sᶜ \ U) := by
    conv_lhs => rw [hSc]
    conv_lhs => arg 2; rw [hS]
    rw [crossCount_union_left G hd1, crossCount_union_right G hd2, crossCount_union_right G hd2]; omega
  have h2 : crossCount G (symmDiff S U) (symmDiff S U)ᶜ =
      crossCount G (S \ U) (S ∩ U) + crossCount G (S \ U) (Sᶜ \ U) +
      crossCount G (Sᶜ ∩ U) (S ∩ U) + crossCount G (Sᶜ ∩ U) (Sᶜ \ U) := by
    conv_lhs => rw [hSUc]
    conv_lhs => arg 2; rw [hSU]
    rw [crossCount_union_left G hd3, crossCount_union_right G hd4, crossCount_union_right G hd4]; omega
  have hc1 := crossCount_comm G (S \ U) (Sᶜ ∩ U)
  have hc2 := crossCount_comm G (S \ U) (S ∩ U)
  have hc3 := crossCount_comm G (Sᶜ ∩ U) (S ∩ U)
  omega

private lemma exists_saturated_aux_flow (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS : IsMaxCut G S) (σ : Finset (V × V)) (hσ : IsSideOrientation G S σ) :
    ∃ φ : AuxArc G S σ → ℕ,
      IsSTFlow (auxTail G S σ) (auxHead G S σ) (fun _ => 1) Node.src Node.snk φ ∧
      (∀ p : ↥σ, φ (Sum.inr (Sum.inl p)) = 1) ∧
      (∀ p : ↥σ, φ (Sum.inr (Sum.inr p)) = 1) := by
  classical
  let _instNode : Fintype (Node V) :=
    Fintype.ofEquiv (V ⊕ Bool)
      { toFun := fun | Sum.inl v => Node.vert v | Sum.inr false => Node.src | Sum.inr true => Node.snk
        invFun := fun | Node.vert v => Sum.inl v | Node.src => Sum.inr false | Node.snk => Sum.inr true
        left_inv := fun | Sum.inl _ => rfl | Sum.inr false => rfl | Sum.inr true => rfl
        right_inv := fun | Node.vert _ => rfl | Node.src => rfl | Node.snk => rfl }
  have hst : (Node.src : Node V) ≠ Node.snk := fun h => by cases h
  obtain ⟨φ, X, hφ, hsrcX, hsnkX, hval_eq⟩ :=
    exists_maxFlow_minCut (auxTail G S σ) (auxHead G S σ) (fun _ => 1) Node.src Node.snk hst
  -- Upper bound
  have hsrc_sum_eq :
      flowValue (auxTail G S σ) (auxHead G S σ) Node.src φ =
        ∑ p : ↥σ, (φ (Sum.inr (Sum.inl p)) : ℤ) := by
    unfold flowValue
    have hno_in : (univ.filter fun a : AuxArc G S σ => auxHead G S σ a = Node.src) = ∅ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rcases a with d | p | p <;> simp [auxHead]
    rw [hno_in, Finset.sum_empty, sub_zero, Finset.sum_filter]
    change (∑ a : {d : V × V // G.Adj d.1 d.2 ∧ (d.1 ∈ S ↔ d.2 ∉ S)} ⊕ (↥σ ⊕ ↥σ),
      if auxTail G S σ a = Node.src then (φ a : ℤ) else 0) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [auxTail]
  have hsnk_sum_eq :
      flowValue (auxTail G S σ) (auxHead G S σ) Node.src φ =
        ∑ p : ↥σ, (φ (Sum.inr (Sum.inr p)) : ℤ) := by
    let Y : Finset (Node V) := univ.erase Node.snk
    have hsrcY : Node.src ∈ Y := Finset.mem_erase.mpr ⟨hst, Finset.mem_univ _⟩
    have hsnkY : Node.snk ∉ Y := Finset.notMem_erase _ _
    have hsumY : ∑ x ∈ Y, netOutflow (auxTail G S σ) (auxHead G S σ) φ x =
        flowValue (auxTail G S σ) (auxHead G S σ) Node.src φ := by
      rw [Finset.sum_eq_single Node.src]
      · rfl
      · intro x hx hxs
        exact netOutflow_eq_zero_of_isSTFlow (auxTail G S σ) (auxHead G S σ) (fun _ => 1)
          Node.src Node.snk hφ hxs (Finset.mem_erase.mp hx).1
      · intro hnot; exact absurd hsrcY hnot
    have hcutY := sum_netOutflow_eq_cut (auxTail G S σ) (auxHead G S σ) φ Y
    rw [hsumY] at hcutY
    have hbwd0 : ∑ a ∈ univ.filter (fun a : AuxArc G S σ => auxTail G S σ a ∉ Y ∧ auxHead G S σ a ∈ Y),
        (φ a : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [Finset.mem_filter] at ha
      have ht_snk : auxTail G S σ a = Node.snk := by
        by_contra hne; exact ha.2.1 (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
      rcases a with d | p | p <;> simp [auxTail] at ht_snk
    rw [hcutY, hbwd0, sub_zero, Finset.sum_filter]
    change (∑ a : {d : V × V // G.Adj d.1 d.2 ∧ (d.1 ∈ S ↔ d.2 ∉ S)} ⊕ (↥σ ⊕ ↥σ),
      if auxTail G S σ a ∈ Y ∧ auxHead G S σ a ∉ Y then (φ a : ℤ) else 0) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : ∀ d : {d : V × V // G.Adj d.1 d.2 ∧ (d.1 ∈ S ↔ d.2 ∉ S)},
        auxHead G S σ (Sum.inl d) ∈ Y := fun d =>
      Finset.mem_erase.mpr ⟨by simp [auxHead], Finset.mem_univ _⟩
    have h2 : ∀ p : ↥σ, auxHead G S σ (Sum.inr (Sum.inl p)) ∈ Y := fun p =>
      Finset.mem_erase.mpr ⟨by simp [auxHead], Finset.mem_univ _⟩
    have h3 : ∀ p : ↥σ, auxTail G S σ (Sum.inr (Sum.inr p)) ∈ Y := fun p =>
      Finset.mem_erase.mpr ⟨by simp [auxTail], Finset.mem_univ _⟩
    have h4 : ∀ p : ↥σ, auxHead G S σ (Sum.inr (Sum.inr p)) ∉ Y := fun p => by
      simp [auxHead, hsnkY]
    simp only [h1, h2, h3, h4, not_true_eq_false, not_false_eq_true, and_false, and_true,
      ↓reduceIte, Finset.sum_const_zero, zero_add]
  have hle : flowValue (auxTail G S σ) (auxHead G S σ) Node.src φ ≤ (#σ : ℤ) := by
    rw [hsrc_sum_eq]
    calc
      ∑ p : ↥σ, (φ (Sum.inr (Sum.inl p)) : ℤ) ≤ ∑ _p : ↥σ, (1 : ℤ) :=
        Finset.sum_le_sum fun p _ => by exact_mod_cast hφ.1 (Sum.inr (Sum.inl p))
      _ = (#σ : ℤ) := by simp
  -- Lower bound via cut-flipping
  let U : Finset V := univ.filter fun v => Node.vert v ∈ X
  have hU : ∀ v : V, v ∈ U ↔ Node.vert v ∈ X := fun v => by simp [U]
  have hcut_cap :
      ∑ a ∈ univ.filter (fun a : AuxArc G S σ => auxTail G S σ a ∈ X ∧ auxHead G S σ a ∉ X), (1 : ℤ) =
        (crossCount G (S ∩ U) (Sᶜ \ U) : ℤ) + (crossCount G (Sᶜ ∩ U) (S \ U) : ℤ) +
        (∑ p ∈ σ, ((if p.1 ∉ U then (1 : ℤ) else 0) + (if p.2 ∈ U then 1 else 0))) := by
    rw [Finset.sum_const, nsmul_one]
    have hcard_eq :
        (#(univ.filter fun a : AuxArc G S σ => auxTail G S σ a ∈ X ∧ auxHead G S σ a ∉ X) : ℤ) =
        ∑ a : AuxArc G S σ, if auxTail G S σ a ∈ X ∧ auxHead G S σ a ∉ X then (1 : ℤ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]; simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hcard_eq]
    change (∑ a : {d : V × V // G.Adj d.1 d.2 ∧ (d.1 ∈ S ↔ d.2 ∉ S)} ⊕ (↥σ ⊕ ↥σ),
      if auxTail G S σ a ∈ X ∧ auxHead G S σ a ∉ X then (1 : ℤ) else 0) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hsrc_part :
        (∑ p : ↥σ, if auxTail G S σ (Sum.inr (Sum.inl p)) ∈ X ∧
            auxHead G S σ (Sum.inr (Sum.inl p)) ∉ X then (1 : ℤ) else 0) =
        ∑ p ∈ σ, if p.1 ∉ U then (1 : ℤ) else 0 := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach σ (fun p => if p.1 ∉ U then (1 : ℤ) else 0)]
      refine Finset.sum_congr rfl fun p _ => by simp [auxTail, auxHead, hsrcX, hU]
    have hsnk_part :
        (∑ p : ↥σ, if auxTail G S σ (Sum.inr (Sum.inr p)) ∈ X ∧
            auxHead G S σ (Sum.inr (Sum.inr p)) ∉ X then (1 : ℤ) else 0) =
        ∑ p ∈ σ, if p.2 ∈ U then (1 : ℤ) else 0 := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach σ (fun p => if p.2 ∈ U then (1 : ℤ) else 0)]
      refine Finset.sum_congr rfl fun p _ => by simp [auxTail, auxHead, hsnkX, hU]
    have hmid_part :
        (∑ d : {d : V × V // G.Adj d.1 d.2 ∧ (d.1 ∈ S ↔ d.2 ∉ S)},
          if auxTail G S σ (Sum.inl d) ∈ X ∧ auxHead G S σ (Sum.inl d) ∉ X then (1 : ℤ) else 0) =
        (crossCount G (S ∩ U) (Sᶜ \ U) : ℤ) + (crossCount G (Sᶜ ∩ U) (S \ U) : ℤ) := by
      have hcast :
          (∑ d : {d : V × V // G.Adj d.1 d.2 ∧ (d.1 ∈ S ↔ d.2 ∉ S)},
            if auxTail G S σ (Sum.inl d) ∈ X ∧ auxHead G S σ (Sum.inl d) ∉ X then (1 : ℤ) else 0) =
          (#(univ.filter fun p : V × V =>
            (G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∉ S)) ∧ p.1 ∈ U ∧ p.2 ∉ U) : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]; congr 1
        refine Finset.card_bij (fun d _ => d.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro d hd
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, auxTail, auxHead, ← hU] at hd ⊢
          exact ⟨d.2, hd⟩
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨⟨p, hp.1⟩, by simp [auxTail, auxHead, ← hU, hp.2], rfl⟩
      rw [hcast]; unfold crossCount; norm_cast; rw [← Finset.card_union_of_disjoint]
      · congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
          Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl]; tauto
      · refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_compl] at h1 h2
        exact h2.2.1.1 h1.2.1.1
    rw [hmid_part, hsrc_part, hsnk_part, Finset.sum_add_distrib]
  have hdiff := cutSize_sub_symmDiff G S U
  have hmax_le : (cutSize G (symmDiff S U) : ℤ) ≤ (cutSize G S : ℤ) := by exact_mod_cast hS (symmDiff S U)
  have hcross_le :
      (#(σ.filter fun p : V × V => p.1 ∈ U ∧ p.2 ∉ U) : ℤ) ≤
        (crossCount G (S ∩ U) (S \ U) : ℤ) + (crossCount G (Sᶜ ∩ U) (Sᶜ \ U) : ℤ) := by
    unfold crossCount; norm_cast; rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun p hp => ?_
      rw [Finset.mem_filter] at hp; have hpG := hσ.1 p hp.1
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl]
      by_cases h1 : p.1 ∈ S
      · exact Or.inl ⟨hpG.1, ⟨h1, hp.2.1⟩, ⟨hpG.2.mp h1, hp.2.2⟩⟩
      · exact Or.inr ⟨hpG.1, ⟨h1, hp.2.1⟩, ⟨fun h2 => h1 (hpG.2.mpr h2), hp.2.2⟩⟩
    · refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
        Finset.mem_compl] at h1 h2
      exact h2.2.1.1 h1.2.1.1
  have hsum_le :
      (#σ : ℤ) - (#(σ.filter fun p : V × V => p.1 ∈ U ∧ p.2 ∉ U) : ℤ) ≤
        ∑ p ∈ σ, ((if p.1 ∉ U then (1 : ℤ) else 0) + (if p.2 ∈ U then 1 else 0)) := by
    calc
      (#σ : ℤ) - (#(σ.filter fun p : V × V => p.1 ∈ U ∧ p.2 ∉ U) : ℤ)
        = ∑ p ∈ σ, ((1 : ℤ) - if p.1 ∈ U ∧ p.2 ∉ U then 1 else 0) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_one, Finset.card_filter, Nat.cast_sum]
            simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      _ ≤ _ := Finset.sum_le_sum fun p _ => by
            by_cases h1 : p.1 ∈ U <;> by_cases h2 : p.2 ∈ U <;> simp [h1, h2]
  have hge : (#σ : ℤ) ≤ flowValue (auxTail G S σ) (auxHead G S σ) Node.src φ := by
    rw [hval_eq]
    have hval_cap :
        (∑ a ∈ univ.filter (fun a : AuxArc G S σ => auxTail G S σ a ∈ X ∧ auxHead G S σ a ∉ X),
          ((fun _ => (1 : ℕ)) a : ℤ)) =
        ∑ a ∈ univ.filter (fun a : AuxArc G S σ => auxTail G S σ a ∈ X ∧ auxHead G S σ a ∉ X),
          (1 : ℤ) := by simp
    rw [hval_cap, hcut_cap]; linarith [hdiff, hmax_le, hcross_le, hsum_le]
  have hval : flowValue (auxTail G S σ) (auxHead G S σ) Node.src φ = (#σ : ℤ) := le_antisymm hle hge
  refine ⟨φ, hφ, ?_, ?_⟩
  · have hsum_one : ∑ p : ↥σ, (1 - (φ (Sum.inr (Sum.inl p)) : ℤ)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_one,
        ← hsrc_sum_eq, hval, sub_self]
    intro p
    have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
      sub_nonneg.mpr (by exact_mod_cast hφ.1 (Sum.inr (Sum.inl q)))).mp hsum_one p (Finset.mem_univ p)
    omega
  · have hsum_one : ∑ p : ↥σ, (1 - (φ (Sum.inr (Sum.inr p)) : ℤ)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_one,
        ← hsnk_sum_eq, hval, sub_self]
    intro p
    have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
      sub_nonneg.mpr (by exact_mod_cast hφ.1 (Sum.inr (Sum.inr q)))).mp hsum_one p (Finset.mem_univ p)
    omega

end AuxMaxCut

section DesignatedColoring

private lemma exists_isMaxCut_iso_in_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ S : Finset V, IsMaxCut G S ∧ ∀ v : V, G.degree v = 0 → v ∈ S := by
  obtain ⟨S₀, _, hmax₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V))
    (cutSize G) Finset.univ_nonempty
  let I : Finset V := univ.filter fun v => G.degree v = 0
  let S : Finset V := S₀ ∪ I
  have hpos_of_adj : ∀ a b : V, G.Adj a b → G.degree a ≠ 0 := fun a b hab => by
    have : 0 < G.degree a := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset a b).mpr hab⟩
    omega
  have hcut_eq : cutSize G S = cutSize G S₀ := by
    unfold cutSize; congr 1; ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, I, Finset.mem_union]
    constructor
    · rintro ⟨hadj, hu, hv⟩
      exact ⟨hadj, hu.resolve_right (hpos_of_adj u v hadj), fun h => hv (Or.inl h)⟩
    · rintro ⟨hadj, hu, hv⟩
      exact ⟨hadj, Or.inl hu, fun h => h.elim hv (hpos_of_adj v u hadj.symm)⟩
  refine ⟨S, fun S' => hcut_eq ▸ hmax₀ S' (Finset.mem_univ S'),
    fun v hv => Finset.mem_union_right _ (by simp [I, hv])⟩

private lemma two_mul_same_side_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hmax : IsMaxCut G S) (v : V) :
    2 * #((G.neighborFinset v).filter fun u => u ∈ S ↔ v ∈ S) ≤ G.degree v := by
  have hdiff := cutSize_sub_symmDiff G S {v}
  have hmax_le : (cutSize G (symmDiff S {v}) : ℤ) ≤ (cutSize G S : ℤ) := by
    exact_mod_cast hmax (symmDiff S {v})
  have hdeg_split :
      #((G.neighborFinset v).filter fun u => u ∈ S ↔ v ∈ S) +
      #((G.neighborFinset v).filter fun u => ¬ (u ∈ S ↔ v ∈ S)) = G.degree v := by
    have hdisj : Disjoint ((G.neighborFinset v).filter fun u => u ∈ S ↔ v ∈ S)
        ((G.neighborFinset v).filter fun u => ¬ (u ∈ S ↔ v ∈ S)) :=
      Finset.disjoint_left.mpr fun u h1 h2 =>
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hdisj, ← G.card_neighborFinset_eq_degree]
    congr 1; ext u; simp; tauto
  by_cases hvS : v ∈ S
  · have h1 : crossCount G (S ∩ {v}) (Sᶜ \ {v}) =
        #((G.neighborFinset v).filter fun u => ¬ (u ∈ S ↔ v ∈ S)) := by
      unfold crossCount
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_compl] at hp
        rcases hp with ⟨hadj, ⟨_, hp1⟩, hp2, _⟩
        rw [hp1] at hadj
        exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v p.2).mpr hadj, by simp [hvS, hp2]⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_singleton] at hp₁ hp₂
        exact Prod.ext (hp₁.2.1.2.trans hp₂.2.1.2.symm) heq
      · intro u hu
        simp only [Finset.mem_filter, G.mem_neighborFinset, hvS, iff_true] at hu
        refine ⟨(v, u), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_compl]
        exact ⟨hu.1, ⟨hvS, trivial⟩, hu.2, hu.1.ne.symm⟩
    have h2 : crossCount G (Sᶜ ∩ {v}) (S \ {v}) = 0 := by
      unfold crossCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ h; simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_singleton] at h
      exact h.2.1.1 (h.2.1.2 ▸ hvS)
    have h3 : crossCount G (S ∩ {v}) (S \ {v}) =
        #((G.neighborFinset v).filter fun u => u ∈ S ↔ v ∈ S) := by
      unfold crossCount
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_singleton, Finset.mem_sdiff] at hp
        rcases hp with ⟨hadj, ⟨_, hp1⟩, hp2, _⟩
        rw [hp1] at hadj
        exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v p.2).mpr hadj, by simp [hvS, hp2]⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_singleton] at hp₁ hp₂
        exact Prod.ext (hp₁.2.1.2.trans hp₂.2.1.2.symm) heq
      · intro u hu
        simp only [Finset.mem_filter, G.mem_neighborFinset, hvS, iff_true] at hu
        refine ⟨(v, u), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_singleton, Finset.mem_sdiff]
        exact ⟨hu.1, ⟨hvS, trivial⟩, hu.2, hu.1.ne.symm⟩
    have h4 : crossCount G (Sᶜ ∩ {v}) (Sᶜ \ {v}) = 0 := by
      unfold crossCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ h; simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_singleton] at h
      exact h.2.1.1 (h.2.1.2 ▸ hvS)
    omega
  · have h1 : crossCount G (S ∩ {v}) (Sᶜ \ {v}) = 0 := by
      unfold crossCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ h; simp only [Finset.mem_inter, Finset.mem_singleton] at h
      exact hvS (h.2.1.2 ▸ h.2.1.1)
    have h2 : crossCount G (Sᶜ ∩ {v}) (S \ {v}) =
        #((G.neighborFinset v).filter fun u => ¬ (u ∈ S ↔ v ∈ S)) := by
      unfold crossCount
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_compl] at hp
        rcases hp with ⟨hadj, ⟨_, hp1⟩, hp2, _⟩
        rw [hp1] at hadj
        exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v p.2).mpr hadj, by simp [hvS, hp2]⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_singleton] at hp₁ hp₂
        exact Prod.ext (hp₁.2.1.2.trans hp₂.2.1.2.symm) heq
      · intro u hu
        simp only [Finset.mem_filter, G.mem_neighborFinset, hvS, iff_false, not_not] at hu
        refine ⟨(v, u), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_compl]
        exact ⟨hu.1, ⟨hvS, trivial⟩, hu.2, hu.1.ne.symm⟩
    have h3 : crossCount G (S ∩ {v}) (S \ {v}) = 0 := by
      unfold crossCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ h; simp only [Finset.mem_inter, Finset.mem_singleton] at h
      exact hvS (h.2.1.2 ▸ h.2.1.1)
    have h4 : crossCount G (Sᶜ ∩ {v}) (Sᶜ \ {v}) =
        #((G.neighborFinset v).filter fun u => u ∈ S ↔ v ∈ S) := by
      unfold crossCount
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_compl] at hp
        rcases hp with ⟨hadj, ⟨_, hp1⟩, hp2, _⟩
        rw [hp1] at hadj
        exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v p.2).mpr hadj, by simp [hvS, hp2]⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_singleton] at hp₁ hp₂
        exact Prod.ext (hp₁.2.1.2.trans hp₂.2.1.2.symm) heq
      · intro u hu
        simp only [Finset.mem_filter, G.mem_neighborFinset, hvS, iff_false] at hu
        refine ⟨(v, u), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_compl]
        exact ⟨hu.1, ⟨hvS, trivial⟩, hu.2, hu.1.ne.symm⟩
    omega

private def admCandidates (s k : ℕ) (r : ℤ) : Finset ℤ :=
  ((Finset.range (2 * k + 2)).image (fun t : ℕ => (s : ℤ) - 2 * (k : ℤ) - 1 + 2 * (t : ℤ))).filter
    fun c => c % 4 = r

private lemma card_admCandidates (s k : ℕ) (hs : Even s) {r : ℤ} (hr : r = 1 ∨ r = 3) :
    (admCandidates s k r).card = k + 1 := by
  let a : ℤ := (s : ℤ) - 2 * (k : ℤ) - 1
  obtain ⟨m, hm⟩ := hs
  let shift : ℤ := if a % 4 = r then 0 else 2
  have hcard_eq : (admCandidates s k r).card =
      ((Finset.range (k + 1)).image fun j : ℕ => a + 4 * (j : ℤ) + shift).card := by
    congr 1; ext c
    simp only [admCandidates, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hmod⟩
      refine ⟨t / 2, by omega, ?_⟩
      dsimp [a, shift] at hmod ⊢; rcases hr with rfl | rfl <;> split_ifs <;> omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨2 * j + (if a % 4 = r then 0 else 1), by split_ifs <;> omega, ?_⟩, ?_⟩ <;>
        (dsimp [a, shift]; rcases hr with rfl | rfl <;> split_ifs <;> omega)
  rw [hcard_eq, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]

private lemma mem_admCandidates_bounds {s k : ℕ} {r c : ℤ} (hc : c ∈ admCandidates s k r) :
    c % 4 = r ∧ |c - (s : ℤ)| ≤ 2 * (k : ℤ) + 1 := by
  simp only [admCandidates, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hc
  rcases hc with ⟨⟨t, ht, rfl⟩, hmod⟩
  exact ⟨hmod, by rw [abs_le]; omega⟩

private lemma mem_admCandidates_pos {s k d : ℕ} (hs : s ≥ 2 * d) (hk : 2 * k ≤ d)
    {r c : ℤ} (hr : r = 1 ∨ r = 3) (hd0 : d = 0 → r = 1) (hc : c ∈ admCandidates s k r) :
    1 ≤ c := by
  simp only [admCandidates, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hc
  rcases hc with ⟨⟨t, ht, rfl⟩, hmod⟩
  by_cases hd : d = 0
  · have hr1 := hd0 hd
    subst hr1
    have hk0 : k = 0 := by omega
    subst hk0
    omega
  · omega

private lemma exists_greedy_odd_coloring {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S : Finset (Fin n)} (hmax : IsMaxCut G S) (hiso : ∀ v : Fin n, G.degree v = 0 → v ∈ S)
    (h : Fin n → ℕ) (hh : ∀ v, Even (h v)) :
    ∃ f : Fin n → ℕ,
      (∀ v, Odd (f v)) ∧
      (∀ u v, G.Adj u v → f u ≠ f v) ∧
      (∀ v, |(f v : ℤ) - ((h v : ℤ) + 2 * (G.degree v : ℤ))| ≤
        2 * (#(univ.filter fun u : Fin n => u < v ∧ G.Adj v u ∧ (v ∈ S ↔ u ∈ S)) : ℤ) + 1) := by
  let samePrev : Fin n → Finset (Fin n) := fun v =>
    univ.filter fun u : Fin n => u < v ∧ G.Adj v u ∧ (v ∈ S ↔ u ∈ S)
  let res : Fin n → ℤ := fun v => if v ∈ S then 1 else 3
  have hprefix : ∀ m : ℕ, m ≤ n →
      ∃ f : ∀ i : Fin n, i.1 < m → ℕ,
        (∀ i (hi : i.1 < m), (f i hi : ℤ) ∈
          admCandidates (h i + 2 * G.degree i) (samePrev i).card (res i)) ∧
        (∀ i (hi : i.1 < m) j (hj : j.1 < m), G.Adj i j → f i hi ≠ f j hj) := by
    intro m; induction m with
    | zero =>
      intro _
      exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hmn
      obtain ⟨f, hf_adm, hf_adj⟩ := ih (Nat.le_of_succ_le hmn)
      let v : Fin n := ⟨m, hmn⟩
      let s : ℕ := h v + 2 * G.degree v
      let k : ℕ := (samePrev v).card
      have hres_13 : res v = 1 ∨ res v = 3 := by dsimp [res]; split_ifs <;> simp
      have hcard_cand : (admCandidates s k (res v)).card = k + 1 :=
        card_admCandidates s k ((hh v).add (even_two_mul (G.degree v))) hres_13
      let forb : Finset ℤ :=
        (samePrev v).attach.image fun u => (f u.1 (Finset.mem_filter.mp u.2).2.1 : ℤ)
      have hforb_card : forb.card ≤ k := (Finset.card_image_le).trans (by simp [k])
      obtain ⟨c, hc_mem, hc_not_forb⟩ : ∃ c ∈ admCandidates s k (res v), c ∉ forb := by
        by_contra hnone; push Not at hnone
        have := Finset.card_le_card (show admCandidates s k (res v) ⊆ forb from hnone); omega
      have hk_deg : 2 * k ≤ G.degree v := by
        have hsub : samePrev v ⊆ (G.neighborFinset v).filter fun u => u ∈ S ↔ v ∈ S := fun u hu => by
          rw [Finset.mem_filter] at hu ⊢
          exact ⟨(G.mem_neighborFinset v u).mpr hu.2.2.1, hu.2.2.2.symm⟩
        have h1 : k ≤ #((G.neighborFinset v).filter fun u => u ∈ S ↔ v ∈ S) := Finset.card_le_card hsub
        have h2 := two_mul_same_side_le_degree G hmax v
        omega
      have hc_pos : 1 ≤ c := mem_admCandidates_pos (d := G.degree v) (by omega) hk_deg hres_13
        (fun hd0 => by simp [res, hiso v hd0]) hc_mem
      let cNat : ℕ := c.toNat
      have hcNat_cast : (cNat : ℤ) = c := Int.toNat_of_nonneg (by omega)
      have hne_prev : ∀ u (hu : u.1 < m), G.Adj u v → f u hu ≠ cNat := fun u hu hadj heq => by
        have hcast : (f u hu : ℤ) = c := by rw [← hcNat_cast, ← heq]
        have hu_mod := (mem_admCandidates_bounds (hf_adm u hu)).1
        have hc_mod := (mem_admCandidates_bounds hc_mem).1
        by_cases hsame : v ∈ S ↔ u ∈ S
        · have hu_mem : u ∈ samePrev v := by
            simp only [samePrev, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hu, hadj.symm, hsame⟩
          exact hc_not_forb
            (hcast ▸ Finset.mem_image.mpr ⟨⟨u, hu_mem⟩, Finset.mem_attach _ _, rfl⟩)
        · have hmod_ne : res u ≠ res v := by
            dsimp [res]; by_cases hvS : v ∈ S <;> by_cases huS : u ∈ S <;> simp [hvS, huS] at hsame ⊢
          exact hmod_ne ((hcast ▸ hu_mod).symm.trans hc_mod)
      let f' : ∀ i : Fin n, i.1 < m + 1 → ℕ := fun i _ =>
        if hlt : i.1 < m then f i hlt else cNat
      refine ⟨f', fun i hi => ?_, fun i hi j hj hadj => ?_⟩
      · dsimp [f']; split_ifs with hlt
        · exact hf_adm i hlt
        · have hiv : i = v := Fin.ext (by dsimp [v]; omega); subst hiv; rwa [hcNat_cast]
      · dsimp [f']
        by_cases hilt : i.1 < m <;> by_cases hjlt : j.1 < m
        · simp only [hilt, hjlt, ↓reduceDIte]; exact hf_adj i hilt j hjlt hadj
        · simp only [hilt, hjlt, ↓reduceDIte]
          have hjv : j = v := Fin.ext (by dsimp [v]; omega); subst hjv; exact hne_prev i hilt hadj
        · simp only [hilt, hjlt, ↓reduceDIte]
          have hiv : i = v := Fin.ext (by dsimp [v]; omega); subst hiv; exact (hne_prev j hjlt hadj.symm).symm
        · have hij : i = j := Fin.ext (by omega); subst hij; exact absurd hadj G.irrefl
  obtain ⟨f, hf_adm, hf_adj⟩ := hprefix n le_rfl
  refine ⟨fun i => f i i.2, fun i => ?_, fun u v hadj => hf_adj u u.2 v v.2 hadj, fun i => ?_⟩
  · have hmod := (mem_admCandidates_bounds (hf_adm i i.2)).1
    have hres_13 : res i = 1 ∨ res i = 3 := by dsimp [res]; split_ifs <;> simp
    rw [Nat.odd_iff]
    change (f i i.2) % 2 = 1
    rcases hres_13 with hr | hr <;> (rw [hr] at hmod; omega)
  · have hb := (mem_admCandidates_bounds (hf_adm i i.2)).2
    push_cast at hb; exact hb

private def orientOutDeg {V : Type*} [DecidableEq V] (σ : Finset (V × V)) (v : V) : ℕ :=
  #(σ.filter fun p => p.1 = v)

private def orientInDeg {V : Type*} [DecidableEq V] (σ : Finset (V × V)) (v : V) : ℕ :=
  #(σ.filter fun p => p.2 = v)

private lemma preliminary_weight_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (g : Fin n → ℤ) (N : Fin n → Finset (Fin n))
    (hN_card : ∀ v, (N v).card = (g v).natAbs)
    (hN_lt : ∀ v u, u ∈ N v → u < v)
    (hN_adj : ∀ v u, u ∈ N v → G.Adj v u)
    (hN_same : ∀ v u, u ∈ N v → (v ∈ S ↔ u ∈ S))
    {σ : Finset (Fin n × Fin n)} (hσ : IsSideOrientation G S σ)
    (hmem_σ : ∀ a b : Fin n, (a, b) ∈ σ ↔
      (b ∈ N a ∧ ((a ∈ S ∧ 0 < g a) ∨ (a ∉ S ∧ g a < 0))) ∨
      (a ∈ N b ∧ ((b ∈ S ∧ g b < 0) ∨ (b ∉ S ∧ 0 < g b))))
    (v : Fin n) :
    (∑ w ∈ G.neighborFinset v,
        (if w ∈ N v then (if 0 < g v then (1 : ℤ) else -1)
         else if v ∈ N w then (if 0 < g w then 1 else -1) else 0)) =
      2 * g v + if v ∈ S then (orientInDeg σ v : ℤ) - (orientOutDeg σ v : ℤ)
                else (orientOutDeg σ v : ℤ) - (orientInDeg σ v : ℤ) := by
  have hne0 : ∀ a b, b ∈ N a → g a ≠ 0 := fun a b hab h0 =>
    Finset.notMem_empty b (Finset.card_eq_zero.mp (by rw [hN_card a, h0]; rfl) ▸ hab)
  have hasym : ∀ a b, b ∈ N a → a ∉ N b := fun a b h1 h2 => lt_asymm (hN_lt a b h1) (hN_lt b a h2)
  have hout_eq : (orientOutDeg σ v : ℤ) =
      ∑ w ∈ G.neighborFinset v, if (v, w) ∈ σ then (1 : ℤ) else 0 := by
    rw [orientOutDeg, Finset.card_filter, Nat.cast_sum]
    simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ => p.2)
      (fun ⟨a, b⟩ hp => by
        rw [Finset.mem_filter] at hp ⊢; rcases hp with ⟨hm, rfl⟩
        exact ⟨(G.mem_neighborFinset a b).mpr (hσ.1 (a, b) hm).1, hm⟩)
      (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq => by
        rw [Finset.mem_filter] at h₁ h₂; exact Prod.ext (h₁.2.trans h₂.2.symm) heq)
      (fun w hw => by rw [Finset.mem_filter] at hw; exact ⟨(v, w), Finset.mem_filter.mpr ⟨hw.2, rfl⟩, rfl⟩)
      (fun _ _ => rfl)
  have hin_eq : (orientInDeg σ v : ℤ) =
      ∑ w ∈ G.neighborFinset v, if (w, v) ∈ σ then (1 : ℤ) else 0 := by
    rw [orientInDeg, Finset.card_filter, Nat.cast_sum]
    simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ => p.1)
      (fun ⟨a, b⟩ hp => by
        rw [Finset.mem_filter] at hp ⊢; rcases hp with ⟨hm, rfl⟩
        exact ⟨(G.mem_neighborFinset b a).mpr (hσ.1 (a, b) hm).1.symm, hm⟩)
      (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq => by
        rw [Finset.mem_filter] at h₁ h₂; exact Prod.ext heq (h₁.2.trans h₂.2.symm))
      (fun w hw => by rw [Finset.mem_filter] at hw; exact ⟨(w, v), Finset.mem_filter.mpr ⟨hw.2, rfl⟩, rfl⟩)
      (fun _ _ => rfl)
  have hg_eq : g v =
      ∑ w ∈ G.neighborFinset v, if w ∈ N v then (if 0 < g v then (1 : ℤ) else -1) else 0 := by
    rw [← Finset.sum_filter]
    have hfilt : (G.neighborFinset v).filter (fun w => w ∈ N v) = N v := by
      ext w; simp only [Finset.mem_filter, G.mem_neighborFinset]
      exact ⟨fun h => h.2, fun h => ⟨hN_adj v w h, h⟩⟩
    rw [hfilt, Finset.sum_const, hN_card v]
    by_cases hpos : 0 < g v
    · simp only [hpos, ↓reduceIte, nsmul_one]; omega
    · simp only [hpos, ↓reduceIte, nsmul_eq_mul, mul_neg_one]; omega
  rw [hout_eq, hin_eq]
  conv_rhs => rw [hg_eq]
  by_cases hvS : v ∈ S
  · simp only [hvS, ↓reduceIte]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp_rw [hmem_σ w v, hmem_σ v w]
    by_cases hvw : w ∈ N v
    · have hwv := hasym v w hvw; have hgv := hne0 v w hvw
      simp only [hvw, hwv, hvS, not_true_eq_false, true_and, false_and, or_false, false_or, ↓reduceIte]
      by_cases hpos : 0 < g v <;> simp [hpos] <;> omega
    · by_cases hwv : v ∈ N w
      · have hgw := hne0 w v hwv
        have hwS : w ∈ S := (hN_same w v hwv).mpr hvS
        simp only [hvw, hwv, hwS, not_true_eq_false, true_and, false_and, or_false, false_or, ↓reduceIte]
        by_cases hpos : 0 < g w <;> simp [hpos] <;> omega
      · simp [hvw, hwv]
  · simp only [hvS, ↓reduceIte]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp_rw [hmem_σ v w, hmem_σ w v]
    by_cases hvw : w ∈ N v
    · have hwv := hasym v w hvw; have hgv := hne0 v w hvw
      simp only [hvw, hwv, hvS, not_false_eq_true, true_and, false_and, or_false, false_or, ↓reduceIte]
      by_cases hpos : 0 < g v <;> simp [hpos] <;> omega
    · by_cases hwv : v ∈ N w
      · have hgw := hne0 w v hwv
        have hwS : w ∉ S := fun h => hvS ((hN_same w v hwv).mp h)
        simp only [hvw, hwv, hwS, not_false_eq_true, true_and, false_and, or_false, false_or, ↓reduceIte]
        by_cases hpos : 0 < g w <;> simp [hpos] <;> omega
      · simp [hvw, hwv]

private lemma flow_adjustment_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (σ : Finset (Fin n × Fin n))
    (φ : AuxArc G S σ → ℕ)
    (hφ : IsSTFlow (auxTail G S σ) (auxHead G S σ) (fun _ => 1) Node.src Node.snk φ)
    (hφsrc : ∀ p : ↥σ, φ (Sum.inr (Sum.inl p)) = 1)
    (hφsnk : ∀ p : ↥σ, φ (Sum.inr (Sum.inr p)) = 1)
    (v : Fin n) :
    let flowArc : ∀ u w : Fin n, G.Adj u w → (u ∈ S ↔ w ∉ S) → ℤ :=
      fun u w hadj hcross => (φ (Sum.inl ⟨(u, w), hadj, hcross⟩) : ℤ)
    let δ₁ : Fin n → Fin n → ℤ := fun u w =>
      if h1 : G.Adj u w ∧ u ∈ S ∧ w ∉ S then
        flowArc u w h1.1 (by simp [h1.2.1, h1.2.2]) -
          flowArc w u h1.1.symm (by simp [h1.2.1, h1.2.2])
      else if h2 : G.Adj u w ∧ u ∉ S ∧ w ∈ S then
        flowArc w u h2.1.symm (by simp [h2.2.1, h2.2.2]) -
          flowArc u w h2.1 (by simp [h2.2.1, h2.2.2])
      else 0
    (∑ w ∈ G.neighborFinset v, δ₁ v w) =
      if v ∈ S then (orientOutDeg σ v : ℤ) - (orientInDeg σ v : ℤ)
      else (orientInDeg σ v : ℤ) - (orientOutDeg σ v : ℤ) := by
  classical
  intro flowArc δ₁
  have hcons := hφ.2 (Node.vert v) (by intro h; cases h) (by intro h; cases h)
  have hconsZ : (∑ a ∈ univ.filter (fun a : AuxArc G S σ => auxHead G S σ a = Node.vert v), (φ a : ℤ)) =
      ∑ a ∈ univ.filter (fun a : AuxArc G S σ => auxTail G S σ a = Node.vert v), (φ a : ℤ) := by
    exact_mod_cast hcons
  rw [Finset.sum_filter, Finset.sum_filter] at hconsZ
  change (∑ a : {d : Fin n × Fin n // G.Adj d.1 d.2 ∧ (d.1 ∈ S ↔ d.2 ∉ S)} ⊕ (↥σ ⊕ ↥σ),
    if auxHead G S σ a = Node.vert v then (φ a : ℤ) else 0) =
    (∑ a : {d : Fin n × Fin n // G.Adj d.1 d.2 ∧ (d.1 ∈ S ↔ d.2 ∉ S)} ⊕ (↥σ ⊕ ↥σ),
    if auxTail G S σ a = Node.vert v then (φ a : ℤ) else 0) at hconsZ
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at hconsZ
  have hsrc_in :
      (∑ p : ↥σ, if auxHead G S σ (Sum.inr (Sum.inl p)) = Node.vert v then
        (φ (Sum.inr (Sum.inl p)) : ℤ) else 0) = (orientOutDeg σ v : ℤ) := by
    simp only [auxHead, Node.vert.injEq]
    simp_rw [hφsrc, Nat.cast_one]
    rw [Finset.univ_eq_attach, Finset.sum_attach σ (fun p => if p.1 = v then (1 : ℤ) else 0),
      orientOutDeg, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hsnk_out :
      (∑ p : ↥σ, if auxTail G S σ (Sum.inr (Sum.inr p)) = Node.vert v then
        (φ (Sum.inr (Sum.inr p)) : ℤ) else 0) = (orientInDeg σ v : ℤ) := by
    simp only [auxTail, Node.vert.injEq]
    simp_rw [hφsnk, Nat.cast_one]
    rw [Finset.univ_eq_attach, Finset.sum_attach σ (fun p => if p.2 = v then (1 : ℤ) else 0),
      orientInDeg, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hzero1 : (∑ p : ↥σ, if auxHead G S σ (Sum.inr (Sum.inr p)) = Node.vert v then
      (φ (Sum.inr (Sum.inr p)) : ℤ) else 0) = 0 := by simp [auxHead]
  have hzero2 : (∑ p : ↥σ, if auxTail G S σ (Sum.inr (Sum.inl p)) = Node.vert v then
      (φ (Sum.inr (Sum.inl p)) : ℤ) else 0) = 0 := by simp [auxTail]
  rw [hsrc_in, hsnk_out, hzero1, hzero2, add_zero, zero_add] at hconsZ
  have hmid_out :
      (∑ d : {d : Fin n × Fin n // G.Adj d.1 d.2 ∧ (d.1 ∈ S ↔ d.2 ∉ S)},
        if auxTail G S σ (Sum.inl d) = Node.vert v then (φ (Sum.inl d) : ℤ) else 0) =
      ∑ w ∈ G.neighborFinset v,
        if h : G.Adj v w ∧ (v ∈ S ↔ w ∉ S) then flowArc v w h.1 h.2 else 0 := by
    have hrhs :
        (∑ w ∈ G.neighborFinset v,
          if h : G.Adj v w ∧ (v ∈ S ↔ w ∉ S) then flowArc v w h.1 h.2 else 0) =
        ∑ w ∈ (G.neighborFinset v).filter (fun w => v ∈ S ↔ w ∉ S),
          if h : G.Adj v w ∧ (v ∈ S ↔ w ∉ S) then flowArc v w h.1 h.2 else 0 :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot => by
        have hnc : ¬ (v ∈ S ↔ w ∉ S) := fun hc => hnot (Finset.mem_filter.mpr ⟨hw, hc⟩)
        simp [hnc]).symm
    rw [← Finset.sum_filter, hrhs]
    refine Finset.sum_bij (fun d _ => d.1.2) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, auxTail, Node.vert.injEq] at hd ⊢
      have hadj : G.Adj v d.1.2 := hd ▸ d.2.1
      have hcr : v ∈ S ↔ d.1.2 ∉ S := hd ▸ d.2.2
      exact ⟨(G.mem_neighborFinset v d.1.2).mpr hadj, hcr⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, auxTail, Node.vert.injEq] at hd₁ hd₂
      exact Subtype.ext (Prod.ext (hd₁.trans hd₂.symm) heq)
    · intro w hw
      simp only [Finset.mem_filter, G.mem_neighborFinset] at hw
      exact ⟨⟨(v, w), hw.1, hw.2⟩, by simp [auxTail], rfl⟩
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, auxTail, Node.vert.injEq] at hd
      rcases d with ⟨⟨u, w⟩, hadj, hcr⟩
      dsimp only at hd; subst hd
      simp only [hadj, hcr, and_self, ↓reduceDIte]; rfl
  have hmid_in :
      (∑ d : {d : Fin n × Fin n // G.Adj d.1 d.2 ∧ (d.1 ∈ S ↔ d.2 ∉ S)},
        if auxHead G S σ (Sum.inl d) = Node.vert v then (φ (Sum.inl d) : ℤ) else 0) =
      ∑ w ∈ G.neighborFinset v,
        if h : G.Adj w v ∧ (w ∈ S ↔ v ∉ S) then flowArc w v h.1 h.2 else 0 := by
    have hrhs :
        (∑ w ∈ G.neighborFinset v,
          if h : G.Adj w v ∧ (w ∈ S ↔ v ∉ S) then flowArc w v h.1 h.2 else 0) =
        ∑ w ∈ (G.neighborFinset v).filter (fun w => w ∈ S ↔ v ∉ S),
          if h : G.Adj w v ∧ (w ∈ S ↔ v ∉ S) then flowArc w v h.1 h.2 else 0 :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot => by
        have hnc : ¬ (w ∈ S ↔ v ∉ S) := fun hc => hnot (Finset.mem_filter.mpr ⟨hw, hc⟩)
        simp [hnc]).symm
    rw [← Finset.sum_filter, hrhs]
    refine Finset.sum_bij (fun d _ => d.1.1) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, auxHead, Node.vert.injEq] at hd ⊢
      have hadj : G.Adj d.1.1 v := hd ▸ d.2.1
      have hcr : d.1.1 ∈ S ↔ v ∉ S := hd ▸ d.2.2
      exact ⟨(G.mem_neighborFinset v d.1.1).mpr hadj.symm, hcr⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, auxHead, Node.vert.injEq] at hd₁ hd₂
      exact Subtype.ext (Prod.ext heq (hd₁.trans hd₂.symm))
    · intro w hw
      simp only [Finset.mem_filter, G.mem_neighborFinset] at hw
      exact ⟨⟨(w, v), hw.1.symm, hw.2⟩, by simp [auxHead], rfl⟩
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, auxHead, Node.vert.injEq] at hd
      rcases d with ⟨⟨u, w⟩, hadj, hcr⟩
      dsimp only at hd; subst hd
      simp only [hadj, hcr, and_self, ↓reduceDIte]; rfl
  rw [hmid_in, hmid_out] at hconsZ
  have hbase_diff :
      (∑ w ∈ G.neighborFinset v,
        ((if h : G.Adj v w ∧ (v ∈ S ↔ w ∉ S) then flowArc v w h.1 h.2 else 0) -
         (if h : G.Adj w v ∧ (w ∈ S ↔ v ∉ S) then flowArc w v h.1 h.2 else 0))) =
      (orientOutDeg σ v : ℤ) - (orientInDeg σ v : ℤ) := by
    rw [Finset.sum_sub_distrib]; omega
  by_cases hvS : v ∈ S
  · simp only [hvS, ↓reduceIte]
    rw [← hbase_diff]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    by_cases hwS : w ∈ S
    · dsimp only [δ₁]
      simp [hadj, hvS, hwS]
    · dsimp only [δ₁]
      simp [hadj, hadj.symm, hvS, hwS]
  · simp only [hvS, ↓reduceIte]
    have hneg : (∑ w ∈ G.neighborFinset v, δ₁ v w) =
        -(∑ w ∈ G.neighborFinset v,
          ((if h : G.Adj v w ∧ (v ∈ S ↔ w ∉ S) then flowArc v w h.1 h.2 else 0) -
           (if h : G.Adj w v ∧ (w ∈ S ↔ v ∉ S) then flowArc w v h.1 h.2 else 0))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      by_cases hwS : w ∈ S
      · dsimp only [δ₁]
        simp [hadj, hadj.symm, hvS, hwS]
      · dsimp only [δ₁]
        simp [hadj, hvS, hwS]
    rw [hneg, hbase_diff]; omega

private lemma lemma_3_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : Fin n → ℕ) (hh : ∀ v, Even (h v)) :
    ∃ (ω : Sym2 (Fin n) → ℕ) (f : Fin n → ℕ), IsWeighting G 3 ω ∧ (∀ v, Odd (f v)) ∧
      (∀ v w, G.Adj v w → f v ≠ f w) ∧
      ∀ v, |(wdeg G ω v : ℤ) + (h v : ℤ) - (f v : ℤ)| = 1 := by
  classical
  obtain ⟨S, hmax, hiso⟩ := exists_isMaxCut_iso_in_left G
  obtain ⟨f, hf_odd, hf_adj, hf_win⟩ := exists_greedy_odd_coloring G hmax hiso h hh
  let samePrev : Fin n → Finset (Fin n) := fun v =>
    univ.filter fun u : Fin n => u < v ∧ G.Adj v u ∧ (v ∈ S ↔ u ∈ S)
  let s : Fin n → ℤ := fun v => (h v : ℤ) + 2 * (G.degree v : ℤ)
  let g : Fin n → ℤ := fun v =>
    if s v < (f v : ℤ) then ((f v : ℤ) - s v - 1) / 2 else ((f v : ℤ) - s v + 1) / 2
  have hg_props : ∀ v : Fin n,
      |2 * g v + s v - (f v : ℤ)| = 1 ∧ (g v).natAbs ≤ (samePrev v).card := fun v => by
    have hwin : |(f v : ℤ) - s v| ≤ 2 * ((samePrev v).card : ℤ) + 1 := hf_win v
    have hodd : (f v : ℤ) % 2 = 1 := by have := Nat.odd_iff.mp (hf_odd v); omega
    obtain ⟨m, hm⟩ := hh v
    have hs_even : s v % 2 = 0 := by dsimp [s]; omega
    rw [abs_le] at hwin
    dsimp only [g]
    split_ifs with hlt
    · exact ⟨by rw [abs_eq (by omega)]; right; omega, by omega⟩
    · exact ⟨by rw [abs_eq (by omega)]; left; omega, by omega⟩
  choose N hN_sub hN_card using fun v : Fin n => Finset.exists_subset_card_eq (hg_props v).2
  have hN_lt : ∀ v u, u ∈ N v → u < v := fun v u hu => (Finset.mem_filter.mp (hN_sub v hu)).2.1
  have hN_adj : ∀ v u, u ∈ N v → G.Adj v u := fun v u hu => (Finset.mem_filter.mp (hN_sub v hu)).2.2.1
  have hN_same : ∀ v u, u ∈ N v → (v ∈ S ↔ u ∈ S) := fun v u hu => (Finset.mem_filter.mp (hN_sub v hu)).2.2.2
  have hN_asym : ∀ v u, u ∈ N v → v ∉ N u := fun v u h1 h2 => lt_asymm (hN_lt v u h1) (hN_lt u v h2)
  have hg_ne0 : ∀ v u, u ∈ N v → g v ≠ 0 := fun v u hu h0 =>
    Finset.notMem_empty u (Finset.card_eq_zero.mp (by rw [hN_card v, h0]; rfl) ▸ hu)
  let orientPair : Fin n → Fin n → Fin n × Fin n := fun v u =>
    if (v ∈ S ∧ 0 < g v) ∨ (v ∉ S ∧ g v < 0) then (v, u) else (u, v)
  let σ : Finset (Fin n × Fin n) :=
    (univ : Finset (Fin n)).biUnion fun v => (N v).image fun u => orientPair v u
  have hmem_σ : ∀ a b : Fin n, (a, b) ∈ σ ↔
      (b ∈ N a ∧ ((a ∈ S ∧ 0 < g a) ∨ (a ∉ S ∧ g a < 0))) ∨
      (a ∈ N b ∧ ((b ∈ S ∧ g b < 0) ∨ (b ∉ S ∧ 0 < g b))) := fun a b => by
    simp only [σ, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨v, u, hu, heq⟩
      have hgv := hg_ne0 v u hu
      dsimp [orientPair] at heq; split_ifs at heq with hc
      · injection heq with h1 h2; subst h1; subst h2; exact Or.inl ⟨hu, hc⟩
      · injection heq with h1 h2; subst h1; subst h2
        by_cases hvS : v ∈ S
        · exact Or.inr ⟨hu, Or.inl ⟨hvS, by by_contra hge; exact hc (Or.inl ⟨hvS, by omega⟩)⟩⟩
        · exact Or.inr ⟨hu, Or.inr ⟨hvS, by by_contra hle; exact hc (Or.inr ⟨hvS, by omega⟩)⟩⟩
    · rintro (⟨hab, hc⟩ | ⟨hba, hc⟩)
      · exact ⟨a, b, hab, by simp only [orientPair, hc, ↓reduceIte]⟩
      · refine ⟨b, a, hba, ?_⟩
        have hnot : ¬ ((b ∈ S ∧ 0 < g b) ∨ (b ∉ S ∧ g b < 0)) := by
          rcases hc with ⟨hbS, hneg⟩ | ⟨hbNS, hpos⟩ <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> try exact absurd hbS h1
          all_goals try exact absurd h1 hbNS
          all_goals omega
        simp only [orientPair, hnot, ↓reduceIte]
  have hσ_side : IsSideOrientation G S σ := by
    refine ⟨fun ⟨a, b⟩ hab => ?_, fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq => ?_⟩
    · rcases (hmem_σ a b).mp hab with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact ⟨hN_adj a b h1, hN_same a b h1⟩
      · exact ⟨(hN_adj b a h2).symm, (hN_same b a h2).symm⟩
    · rw [Finset.mem_coe] at h₁ h₂
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exfalso
        rcases (hmem_σ a₁ b₁).mp h₁ with ⟨h1, hc1⟩ | ⟨h1, hc1⟩ <;>
          rcases (hmem_σ b₁ a₁).mp h₂ with ⟨h2, hc2⟩ | ⟨h2, hc2⟩
        · exact hN_asym a₁ b₁ h1 h2
        · rcases hc1 with ⟨haS, hp⟩ | ⟨haNS, hn⟩ <;> rcases hc2 with ⟨haS', hn'⟩ | ⟨haNS', hp'⟩
          all_goals try exact absurd haS haNS'
          all_goals try exact absurd haS' haNS
          all_goals omega
        · rcases hc1 with ⟨hbS, hn⟩ | ⟨hbNS, hp⟩ <;> rcases hc2 with ⟨hbS', hp'⟩ | ⟨hbNS', hn'⟩
          all_goals try exact absurd hbS hbNS'
          all_goals try exact absurd hbS' hbNS
          all_goals omega
        · exact hN_asym b₁ a₁ h1 h2
  obtain ⟨φ, hφ, hφsrc, hφsnk⟩ := exists_saturated_aux_flow G S hmax σ hσ_side
  let δ₀ : Fin n → Fin n → ℤ := fun u w =>
    if w ∈ N u then (if 0 < g u then 1 else -1)
    else if u ∈ N w then (if 0 < g w then 1 else -1) else 0
  let flowArc : ∀ u w : Fin n, G.Adj u w → (u ∈ S ↔ w ∉ S) → ℤ :=
    fun u w hadj hcross => (φ (Sum.inl ⟨(u, w), hadj, hcross⟩) : ℤ)
  let δ₁ : Fin n → Fin n → ℤ := fun u w =>
    if h1 : G.Adj u w ∧ u ∈ S ∧ w ∉ S then
      flowArc u w h1.1 (by simp [h1.2.1, h1.2.2]) -
        flowArc w u h1.1.symm (by simp [h1.2.1, h1.2.2])
    else if h2 : G.Adj u w ∧ u ∉ S ∧ w ∈ S then
      flowArc w u h2.1.symm (by simp [h2.2.1, h2.2.2]) -
        flowArc u w h2.1 (by simp [h2.2.1, h2.2.2])
    else 0
  have hδ₀_symm : ∀ u w, δ₀ u w = δ₀ w u := fun u w => by
    dsimp [δ₀]
    by_cases h1 : w ∈ N u
    · simp [h1, hN_asym u w h1]
    · by_cases h2 : u ∈ N w <;> simp [h1, h2]
  have hδ₁_symm : ∀ u w, δ₁ u w = δ₁ w u := fun u w => by
    dsimp [δ₁]
    by_cases h1 : G.Adj u w ∧ u ∈ S ∧ w ∉ S
    · have h2 : G.Adj w u ∧ w ∉ S ∧ u ∈ S := ⟨h1.1.symm, h1.2.2, h1.2.1⟩
      simp [h1, h2]
    · by_cases h2 : G.Adj u w ∧ u ∉ S ∧ w ∈ S
      · have h1' : G.Adj w u ∧ w ∈ S ∧ u ∉ S := ⟨h2.1.symm, h2.2.2, h2.2.1⟩
        simp [h2, h1']
      · have hn1' : ¬ (G.Adj w u ∧ w ∈ S ∧ u ∉ S) := fun h => h2 ⟨h.1.symm, h.2.2, h.2.1⟩
        have hn2' : ¬ (G.Adj w u ∧ w ∉ S ∧ u ∈ S) := fun h => h1 ⟨h.1.symm, h.2.2, h.2.1⟩
        simp [h1, h2, hn1', hn2']
  have hw_bounds : ∀ u w, -1 ≤ δ₀ u w + δ₁ u w ∧ δ₀ u w + δ₁ u w ≤ 1 := fun u w => by
    have hδ₀_b : -1 ≤ δ₀ u w ∧ δ₀ u w ≤ 1 := by dsimp [δ₀]; split_ifs <;> omega
    have hδ₁_b : -1 ≤ δ₁ u w ∧ δ₁ u w ≤ 1 := by
      dsimp [δ₁, flowArc]
      split_ifs with h1 h2
      · have a1 : φ (Sum.inl ⟨(u, w), h1.1, by simp [h1.2.1, h1.2.2]⟩) ≤ 1 :=
          hφ.1 (Sum.inl ⟨(u, w), h1.1, by simp [h1.2.1, h1.2.2]⟩)
        have a2 : φ (Sum.inl ⟨(w, u), h1.1.symm, by simp [h1.2.1, h1.2.2]⟩) ≤ 1 :=
          hφ.1 (Sum.inl ⟨(w, u), h1.1.symm, by simp [h1.2.1, h1.2.2]⟩)
        omega
      · have a1 : φ (Sum.inl ⟨(w, u), h2.1.symm, by simp [h2.2.1, h2.2.2]⟩) ≤ 1 :=
          hφ.1 (Sum.inl ⟨(w, u), h2.1.symm, by simp [h2.2.1, h2.2.2]⟩)
        have a2 : φ (Sum.inl ⟨(u, w), h2.1, by simp [h2.2.1, h2.2.2]⟩) ≤ 1 :=
          hφ.1 (Sum.inl ⟨(u, w), h2.1, by simp [h2.2.1, h2.2.2]⟩)
        omega
      · omega
    by_cases hcut : (G.Adj u w ∧ u ∈ S ∧ w ∉ S) ∨ (G.Adj u w ∧ u ∉ S ∧ w ∈ S)
    · have h0 : δ₀ u w = 0 := by
        have hn1 : w ∉ N u := fun h => by
          have hs := hN_same u w h
          rcases hcut with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> tauto
        have hn2 : u ∉ N w := fun h => by
          have hs := hN_same w u h
          rcases hcut with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> tauto
        simp [δ₀, hn1, hn2]
      omega
    · have h1 : δ₁ u w = 0 := by
        dsimp [δ₁]
        have hn1 : ¬ (G.Adj u w ∧ u ∈ S ∧ w ∉ S) := fun h => hcut (Or.inl h)
        have hn2 : ¬ (G.Adj u w ∧ u ∉ S ∧ w ∈ S) := fun h => hcut (Or.inr h)
        simp [hn1, hn2]
      omega
  let wPair : Fin n → Fin n → ℕ := fun u w => (2 + (δ₀ u w + δ₁ u w)).toNat
  have hwPair_symm : ∀ u w, wPair u w = wPair w u := fun u w => by
    dsimp [wPair]; rw [hδ₀_symm u w, hδ₁_symm u w]
  let ω : Sym2 (Fin n) → ℕ := Sym2.lift ⟨wPair, hwPair_symm⟩
  refine ⟨ω, f, ?_, hf_odd, hf_adj, ?_⟩
  · intro e _
    induction e using Sym2.ind with | _ u w =>
    change wPair u w ∈ Finset.Icc 1 3
    rw [Finset.mem_Icc]
    have hb := hw_bounds u w; dsimp [wPair]; omega
  · intro v
    have hstep3 := preliminary_weight_sum G S g N hN_card hN_lt hN_adj hN_same hσ_side hmem_σ v
    have hstep4 := flow_adjustment_sum G S σ φ hφ hφsrc hφsnk v
    have hind : (wdeg G ω v : ℤ) = 2 * (G.degree v : ℤ) + 2 * g v := by
      rw [wdeg, Nat.cast_sum]
      have hterm : ∀ w ∈ G.neighborFinset v, (ω s(v, w) : ℤ) = 2 + δ₀ v w + δ₁ v w := fun w _ => by
        have hb := hw_bounds v w; change (wPair v w : ℤ) = _; dsimp [wPair]; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, hstep3, hstep4]
      split_ifs <;> ring
    rw [hind]
    have hgoal := (hg_props v).1
    dsimp [s] at hgoal
    have heq : 2 * (G.degree v : ℤ) + 2 * g v + (h v : ℤ) - (f v : ℤ) =
        2 * g v + ((h v : ℤ) + 2 * (G.degree v : ℤ)) - (f v : ℤ) := by ring
    rwa [heq]

end DesignatedColoring

end OneTwoThreePortLem3

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : V → ℕ) (hh : ∀ v, Even (h v)) :
    ∃ (ω : Sym2 V → ℕ) (f : V → ℕ), IsWeighting G 3 ω ∧ (∀ v, Odd (f v)) ∧
      (∀ v w, G.Adj v w → f v ≠ f w) ∧
      ∀ v, |(wdeg G ω v : ℤ) + (h v : ℤ) - (f v : ℤ)| = 1 := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap eV.symm
  obtain ⟨ω', f', hω', hf'_odd, hf'_adj, hf'_diff⟩ :=
    OneTwoThreePortLem3.lemma_3_fin G' (fun i => h (eV.symm i)) (fun i => hh (eV.symm i))
  let ω : Sym2 V → ℕ := fun e => ω' (Sym2.map eV e)
  refine ⟨ω, fun v => f' (eV v), ?_, fun v => hf'_odd (eV v), ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with | _ u w =>
    have hadj : G'.Adj (eV u) (eV w) := by
      change G.Adj (eV.symm (eV u)) (eV.symm (eV w))
      simpa using G.mem_edgeSet.mp he
    exact hω' s(eV u, eV w) (G'.mem_edgeSet.mpr hadj)
  · intro u w hadj
    exact hf'_adj (eV u) (eV w) (by change G.Adj (eV.symm (eV u)) (eV.symm (eV w)); simpa using hadj)
  · intro v
    have hwdeg_eq : wdeg G ω v = wdeg G' ω' (eV v) := by
      unfold wdeg
      refine Finset.sum_bij (fun w _ => eV w) ?_ ?_ ?_ ?_
      · intro w hw
        rw [G.mem_neighborFinset] at hw
        rw [G'.mem_neighborFinset]
        change G.Adj (eV.symm (eV v)) (eV.symm (eV w)); simpa using hw
      · intro w₁ _ w₂ _ heq; exact eV.injective heq
      · intro i hi
        rw [G'.mem_neighborFinset] at hi
        refine ⟨eV.symm i, (G.mem_neighborFinset v (eV.symm i)).mpr ?_, eV.apply_symm_apply i⟩
        change G.Adj (eV.symm (eV v)) (eV.symm i) at hi; simpa using hi
      · intro w _; rfl
    rw [hwdeg_eq]
    have hgoal := hf'_diff (eV v)
    simpa using hgoal
