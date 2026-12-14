-- Prove2me | solution 1 for SimpleOmega94.address_group_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T11:54:13.413736+00:00
-- url     : https://prove2.me/submissions/d9b38769-2117-496e-9400-02bc12e0d118

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Theorems.hex_5b.hex_6a.Thm_SimpleOmega94_squared_midpoint_consequences
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false

open Filter Topology BigOperators
open scoped Classical

noncomputable section

namespace SimpleOmega94.AddressGroupFixedPoint

/-! ## Section 1: Part (1a) — Bipartite Euler-tour halving -/

section EulerHalving

/-- An alternating edge trail in a bipartite multigraph `(A, B, E)` restricted to `S : Finset E`,
starting at left vertex `a₀ : A`: even-indexed steps move `A → B` (matching `dst` with the next
odd-indexed edge), and odd-indexed steps move `B → A` (matching `src` with the next even-indexed
edge). -/
private structure AltTrail {A B E : Type} (src : E → A) (dst : E → B) (S : Finset E) (a₀ : A) where
  edges : List E
  nodup : edges.Nodup
  mem_S : ∀ e ∈ edges, e ∈ S
  ne_nil : edges ≠ []
  start_src : ∀ h : 0 < edges.length, src (edges[0]'h) = a₀
  adj : ∀ (i : ℕ) (h1 : i + 1 < edges.length),
    if i % 2 = 0 then dst (edges[i]'(by omega)) = dst (edges[i + 1]'h1)
    else src (edges[i]'(by omega)) = src (edges[i + 1]'h1)

private lemma altTrail_length_le {A B E : Type} {src : E → A} {dst : E → B}
    {S : Finset E} {a₀ : A} (t : AltTrail src dst S a₀) :
    t.edges.length ≤ S.card := by
  have hsub : t.edges.toFinset ⊆ S := by
    intro e he
    exact t.mem_S e (List.mem_toFinset.mp he)
  calc
    t.edges.length = t.edges.toFinset.card := (List.toFinset_card_of_nodup t.nodup).symm
    _ ≤ S.card := Finset.card_le_card hsub

/-- Count of edges in `es` satisfying `p`, expressed as a sum over `Fin es.length`. -/
private lemma list_countP_eq_card_fin {E : Type} (es : List E) (p : E → Prop) [DecidablePred p] :
    (es.toFinset.filter p).card =
      if es.Nodup then (Finset.univ.filter fun i : Fin es.length => p (es[i.1]'i.2)).card
      else (es.toFinset.filter p).card := by
  split_ifs with hnd
  · refine Finset.card_bij (fun (e : E) (he : e ∈ es.toFinset.filter p) =>
        ⟨es.idxOf e, List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)⟩)
      ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmem : e ∈ es := List.mem_toFinset.mp (Finset.mem_filter.mp he).1
      rw [List.getElem_idxOf]
      exact (Finset.mem_filter.mp he).2
    · intro e₁ he₁ e₂ he₂ h
      have h1 : e₁ ∈ es := List.mem_toFinset.mp (Finset.mem_filter.mp he₁).1
      have h2 : e₂ ∈ es := List.mem_toFinset.mp (Finset.mem_filter.mp he₂).1
      have hi : es.idxOf e₁ = es.idxOf e₂ := congrArg Fin.val h
      have g1 : es[es.idxOf e₁]'(List.idxOf_lt_length_iff.mpr h1) = e₁ := List.getElem_idxOf _
      have g2 : es[es.idxOf e₂]'(List.idxOf_lt_length_iff.mpr h2) = e₂ := List.getElem_idxOf _
      rw [← g1, ← g2]
      congr 1
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨es[i.1]'i.2, ?_, ?_⟩
      · simp only [Finset.mem_filter, List.mem_toFinset]
        exact ⟨List.getElem_mem i.2, hi⟩
      · ext
        exact List.Nodup.idxOf_getElem hnd i.1 i.2
  · rfl

private lemma fin_card_nodup_filter {E : Type} (es : List E) (hnd : es.Nodup)
    (p : E → Prop) [DecidablePred p] :
    (es.toFinset.filter p).card =
      (Finset.univ.filter fun i : Fin es.length => p (es[i.1]'i.2)).card := by
  have h := list_countP_eq_card_fin es p
  simpa [hnd] using h

private lemma altTrail_snoc_odd {A B E : Type} {src : E → A} {dst : E → B}
    {S : Finset E} {a₀ : A} (t : AltTrail src dst S a₀)
    (hlen : t.edges.length % 2 = 1) (e' : E) (he'S : e' ∈ S) (he'not : e' ∉ t.edges)
    (hdst : dst (t.edges[t.edges.length - 1]'(by
      have := List.length_pos_of_ne_nil t.ne_nil; omega)) = dst e') :
    ∃ t' : AltTrail src dst S a₀, t'.edges.length = t.edges.length + 1 := by
  have hpos : 0 < t.edges.length := List.length_pos_of_ne_nil t.ne_nil
  refine ⟨{
    edges := t.edges ++ [e']
    nodup := by
      rw [List.nodup_append]
      refine ⟨t.nodup, List.nodup_singleton _, fun x hx y hy => ?_⟩
      simp only [List.mem_singleton] at hy
      subst hy
      intro hxy; subst hxy; exact he'not hx
    mem_S := by
      intro e he
      rcases List.mem_append.mp he with h | h
      · exact t.mem_S e h
      · simp only [List.mem_singleton] at h; subst h; exact he'S
    ne_nil := by simp
    start_src := fun h => by
      rw [List.getElem_append_left hpos]
      exact t.start_src hpos
    adj := fun i h1 => by
      simp only [List.length_append, List.length_singleton] at h1
      by_cases hi : i + 1 < t.edges.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hi]
        exact t.adj i hi
      · have hieq : i = t.edges.length - 1 := by omega
        have heven : i % 2 = 0 := by omega
        rw [if_pos heven]
        have hlt : i < t.edges.length := by omega
        rw [List.getElem_append_left hlt]
        have hright : (t.edges ++ [e'])[i + 1]'(by simp; omega) = e' := by
          have : i + 1 = t.edges.length := by omega
          simp [this]
        rw [hright]
        simpa [hieq] using hdst
  }, by simp⟩

private lemma altTrail_snoc_even {A B E : Type} {src : E → A} {dst : E → B}
    {S : Finset E} {a₀ : A} (t : AltTrail src dst S a₀)
    (hlen : t.edges.length % 2 = 0) (e' : E) (he'S : e' ∈ S) (he'not : e' ∉ t.edges)
    (hsrc : src (t.edges[t.edges.length - 1]'(by
      have := List.length_pos_of_ne_nil t.ne_nil; omega)) = src e') :
    ∃ t' : AltTrail src dst S a₀, t'.edges.length = t.edges.length + 1 := by
  have hpos : 0 < t.edges.length := List.length_pos_of_ne_nil t.ne_nil
  refine ⟨{
    edges := t.edges ++ [e']
    nodup := by
      rw [List.nodup_append]
      refine ⟨t.nodup, List.nodup_singleton _, fun x hx y hy => ?_⟩
      simp only [List.mem_singleton] at hy
      subst hy
      intro hxy; subst hxy; exact he'not hx
    mem_S := by
      intro e he
      rcases List.mem_append.mp he with h | h
      · exact t.mem_S e h
      · simp only [List.mem_singleton] at h; subst h; exact he'S
    ne_nil := by simp
    start_src := fun h => by
      rw [List.getElem_append_left hpos]
      exact t.start_src hpos
    adj := fun i h1 => by
      simp only [List.length_append, List.length_singleton] at h1
      by_cases hi : i + 1 < t.edges.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hi]
        exact t.adj i hi
      · have hieq : i = t.edges.length - 1 := by omega
        have hodd : i % 2 ≠ 0 := by omega
        rw [if_neg hodd]
        have hlt : i < t.edges.length := by omega
        rw [List.getElem_append_left hlt]
        have hright : (t.edges ++ [e'])[i + 1]'(by simp; omega) = e' := by
          have : i + 1 = t.edges.length := by omega
          simp [this]
        rw [hright]
        simpa [hieq] using hsrc
  }, by simp⟩

/-- In any alternating trail of odd length `2*m + 1`, the endpoint `b = dst es[2*m]` appears an
odd number of times as `dst` along `es`. -/
private lemma altTrail_odd_dst_count {A B E : Type} {src : E → A} {dst : E → B}
    {S : Finset E} {a₀ : A} (t : AltTrail src dst S a₀) (m : ℕ)
    (hlen : t.edges.length = 2 * m + 1) :
    let b := dst (t.edges[2 * m]'(by omega))
    Odd (t.edges.toFinset.filter fun e => dst e = b).card := by
  intro b
  rw [fin_card_nodup_filter t.edges t.nodup]
  let lastIdx : Fin t.edges.length := ⟨2 * m, by omega⟩
  have hlast : dst (t.edges[lastIdx.1]'lastIdx.2) = b := rfl
  let F := Finset.univ.filter fun i : Fin t.edges.length => dst (t.edges[i.1]'i.2) = b
  have hmem_last : lastIdx ∈ F := by simp [F, hlast]
  rw [← Finset.card_erase_add_one hmem_last]
  suffices hEven : Even (F.erase lastIdx).card by
    rcases hEven with ⟨k, hk⟩; exact ⟨k, by omega⟩
  -- Pair indices `2*k` and `2*k + 1` for `k < m`
  let F0 := (F.erase lastIdx).filter fun i : Fin t.edges.length => i.1 % 2 = 0
  let F1 := (F.erase lastIdx).filter fun i : Fin t.edges.length => i.1 % 2 ≠ 0
  have hsplit : (F.erase lastIdx).card = F0.card + F1.card := by
    rw [← Finset.card_filter_add_card_filter_not (fun i : Fin t.edges.length => i.1 % 2 = 0)]
  rw [hsplit]
  have hbij : F0.card = F1.card := by
    refine Finset.card_bij (fun i hi => ⟨i.1 + 1, by
        have hne : i ≠ lastIdx := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1
        have hval : i.1 ≠ 2 * m := fun h => hne (Fin.ext h)
        omega⟩) ?_ ?_ ?_
    · intro i hi
      have h1 := Finset.mem_filter.mp hi
      have h2 := Finset.mem_erase.mp h1.1
      have h3 := Finset.mem_filter.mp h2.2
      have hval : i.1 ≠ 2 * m := fun h => h2.1 (Fin.ext h)
      have hlt : i.1 + 1 < t.edges.length := by omega
      have hadj := t.adj i.1 hlt
      rw [if_pos h1.2] at hadj
      simp only [F1, F, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, ne_eq]
      refine ⟨⟨fun heq => by have := congrArg Fin.val heq; simp [lastIdx] at this; omega, ?_⟩,
        by omega⟩
      rw [← hadj]; exact h3.2
    · intro i₁ _ i₂ _ h
      ext; have := congrArg Fin.val h; dsimp at this; omega
    · intro j hj
      have h1 := Finset.mem_filter.mp hj
      have h2 := Finset.mem_erase.mp h1.1
      have h3 := Finset.mem_filter.mp h2.2
      have hjpos : 0 < j.1 := by omega
      refine ⟨⟨j.1 - 1, by omega⟩, ?_, by ext; dsimp; omega⟩
      have hlt : (j.1 - 1) + 1 < t.edges.length := by omega
      have hev : (j.1 - 1) % 2 = 0 := by omega
      have hadj := t.adj (j.1 - 1) hlt
      rw [if_pos hev] at hadj
      simp only [F0, F, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, ne_eq]
      refine ⟨⟨fun heq => by have := congrArg Fin.val heq; simp [lastIdx] at this; omega, ?_⟩,
        hev⟩
      have heqj : j.1 - 1 + 1 = j.1 := by omega
      rw [hadj]
      simpa [heqj] using h3.2
  rw [hbij]
  exact ⟨F1.card, by ring⟩

/-- In any alternating trail of even length `2*(m+1)` whose last `src` differs from `a₀`,
that last `src` vertex appears an odd number of times as `src` along `es`. -/
private lemma altTrail_even_src_count {A B E : Type} {src : E → A} {dst : E → B}
    {S : Finset E} {a₀ : A} (t : AltTrail src dst S a₀) (m : ℕ)
    (hlen : t.edges.length = 2 * m + 2)
    (hne_start : src (t.edges[2 * m + 1]'(by omega)) ≠ a₀) :
    let a := src (t.edges[2 * m + 1]'(by omega))
    Odd (t.edges.toFinset.filter fun e => src e = a).card := by
  intro a
  rw [fin_card_nodup_filter t.edges t.nodup]
  let lastIdx : Fin t.edges.length := ⟨2 * m + 1, by omega⟩
  have hlast : src (t.edges[lastIdx.1]'lastIdx.2) = a := rfl
  let F := Finset.univ.filter fun i : Fin t.edges.length => src (t.edges[i.1]'i.2) = a
  have hmem_last : lastIdx ∈ F := by simp [F, hlast]
  have hnot_zero : (⟨0, by omega⟩ : Fin t.edges.length) ∉ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [t.start_src (by omega)]
    exact hne_start.symm
  rw [← Finset.card_erase_add_one hmem_last]
  suffices hEven : Even (F.erase lastIdx).card by
    rcases hEven with ⟨k, hk⟩; exact ⟨k, by omega⟩
  -- Pair odd `2*k + 1` with even `2*k + 2` for `k < m`
  let F1 := (F.erase lastIdx).filter fun i : Fin t.edges.length => i.1 % 2 = 1
  let F0 := (F.erase lastIdx).filter fun i : Fin t.edges.length => i.1 % 2 ≠ 1
  have hsplit : (F.erase lastIdx).card = F1.card + F0.card := by
    rw [← Finset.card_filter_add_card_filter_not (fun i : Fin t.edges.length => i.1 % 2 = 1)]
  rw [hsplit]
  have hbij : F1.card = F0.card := by
    refine Finset.card_bij (fun i hi => ⟨i.1 + 1, by
        have hne : i ≠ lastIdx := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1
        have hval : i.1 ≠ 2 * m + 1 := fun h => hne (Fin.ext h)
        omega⟩) ?_ ?_ ?_
    · intro i hi
      have h1 := Finset.mem_filter.mp hi
      have h2 := Finset.mem_erase.mp h1.1
      have h3 := Finset.mem_filter.mp h2.2
      have hval : i.1 ≠ 2 * m + 1 := fun h => h2.1 (Fin.ext h)
      have hlt : i.1 + 1 < t.edges.length := by omega
      have hadj := t.adj i.1 hlt
      rw [if_neg (by omega)] at hadj
      simp only [F0, F, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, ne_eq]
      refine ⟨⟨fun heq => by have := congrArg Fin.val heq; simp [lastIdx] at this; omega, ?_⟩,
        by omega⟩
      rw [← hadj]; exact h3.2
    · intro i₁ _ i₂ _ h
      ext; have := congrArg Fin.val h; dsimp at this; omega
    · intro j hj
      have h1 := Finset.mem_filter.mp hj
      have h2 := Finset.mem_erase.mp h1.1
      have h3 := Finset.mem_filter.mp h2.2
      have hj0 : j.1 ≠ 0 := by
        intro h0
        have hjeq : j = ⟨0, by omega⟩ := Fin.ext h0
        exact hnot_zero (hjeq ▸ h2.2)
      have hjpos : 0 < j.1 := by omega
      refine ⟨⟨j.1 - 1, by omega⟩, ?_, by ext; dsimp; omega⟩
      have hlt : (j.1 - 1) + 1 < t.edges.length := by omega
      have hodd : (j.1 - 1) % 2 = 1 := by omega
      have hadj := t.adj (j.1 - 1) hlt
      rw [if_neg (by omega)] at hadj
      simp only [F1, F, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, ne_eq]
      refine ⟨⟨fun heq => by have := congrArg Fin.val heq; simp [lastIdx] at this; omega, ?_⟩,
        hodd⟩
      have heqj : j.1 - 1 + 1 = j.1 := by omega
      rw [hadj]
      simpa [heqj] using h3.2
  rw [hbij]
  exact ⟨F0.card, by ring⟩

/-- A maximal alternating trail in an even-degree bipartite edge subset `S` must be a closed
even-length trail. -/
private lemma exists_closed_even_trail {A B E : Type} {src : E → A} {dst : E → B}
    (S : Finset E) (hS : S.Nonempty)
    (hevenA : ∀ a : A, Even (S.filter fun e => src e = a).card)
    (hevenB : ∀ b : B, Even (S.filter fun e => dst e = b).card) :
    ∃ (a₀ : A) (t : AltTrail src dst S a₀),
      t.edges.length % 2 = 0 ∧
      src (t.edges[t.edges.length - 1]'(by
        have := List.length_pos_of_ne_nil t.ne_nil; omega)) = a₀ := by
  rcases hS with ⟨e₀, he₀⟩
  let a₀ := src e₀
  -- Define the nonempty finite set of achievable trail lengths ≤ S.card
  let L : Finset ℕ := (Finset.range (S.card + 1)).filter fun k =>
    ∃ t : AltTrail src dst S a₀, t.edges.length = k
  have hL_nonempty : L.Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
    · have : 1 ≤ S.card := Finset.card_pos.mpr ⟨e₀, he₀⟩
      omega
    · refine ⟨{
        edges := [e₀]
        nodup := List.nodup_singleton e₀
        mem_S := by intro e he; simp only [List.mem_singleton] at he; subst he; exact he₀
        ne_nil := by simp
        start_src := fun _ => rfl
        adj := fun i h1 => by simp at h1
      }, rfl⟩
  let kmax := L.max' hL_nonempty
  have hkmax_mem : kmax ∈ L := Finset.max'_mem L hL_nonempty
  rcases (Finset.mem_filter.mp hkmax_mem).2 with ⟨t, htlen⟩
  have hmax : ∀ t' : AltTrail src dst S a₀, t'.edges.length ≤ t.edges.length := by
    intro t'
    have hle : t'.edges.length ≤ S.card := altTrail_length_le t'
    have hmem : t'.edges.length ∈ L :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨t', rfl⟩⟩
    rw [htlen]
    exact Finset.le_max' L t'.edges.length hmem
  have hpos : 0 < t.edges.length := List.length_pos_of_ne_nil t.ne_nil
  -- First show `t.edges.length` is even
  have heven_len : t.edges.length % 2 = 0 := by
    by_contra hodd
    have hmod1 : t.edges.length % 2 = 1 := by omega
    set m := t.edges.length / 2
    have hlenm : t.edges.length = 2 * m + 1 := by omega
    let b := dst (t.edges[2 * m]'(by omega))
    have hodd_in : Odd (t.edges.toFinset.filter fun e => dst e = b).card :=
      altTrail_odd_dst_count t m hlenm
    have hsub : t.edges.toFinset.filter (fun e => dst e = b) ⊆ S.filter (fun e => dst e = b) := by
      intro e he
      simp only [Finset.mem_filter, List.mem_toFinset] at he ⊢
      exact ⟨t.mem_S e he.1, he.2⟩
    have hlt_card : (t.edges.toFinset.filter fun e => dst e = b).card <
        (S.filter fun e => dst e = b).card := by
      have hle := Finset.card_le_card hsub
      have hne : (t.edges.toFinset.filter fun e => dst e = b).card ≠
          (S.filter fun e => dst e = b).card := by
        intro heq
        rw [heq] at hodd_in
        exact (Nat.not_even_iff_odd.mpr hodd_in) (hevenB b)
      omega
    have hex : ((S.filter fun e => dst e = b) \
        (t.edges.toFinset.filter fun e => dst e = b)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub]
      omega
    rcases hex with ⟨e', he'⟩
    simp only [Finset.mem_sdiff, Finset.mem_filter, List.mem_toFinset] at he'
    have he'not : e' ∉ t.edges := fun h => he'.2 ⟨h, he'.1.2⟩
    have hdst : dst (t.edges[t.edges.length - 1]'(by omega)) = dst e' := by
      have : t.edges.length - 1 = 2 * m := by omega
      simpa [this, b] using he'.1.2.symm
    rcases altTrail_snoc_odd t hmod1 e' he'.1.1 he'not hdst with ⟨t', ht'⟩
    have := hmax t'
    omega
  -- Next show the last edge returns to `a₀`
  refine ⟨a₀, t, heven_len, ?_⟩
  by_contra hne_start
  set m := t.edges.length / 2 - 1
  have hlenm : t.edges.length = 2 * m + 2 := by omega
  have hne_start' : src (t.edges[2 * m + 1]'(by omega)) ≠ a₀ := by
    have : t.edges.length - 1 = 2 * m + 1 := by omega
    simpa [this] using hne_start
  let a := src (t.edges[2 * m + 1]'(by omega))
  have hodd_in : Odd (t.edges.toFinset.filter fun e => src e = a).card :=
    altTrail_even_src_count t m hlenm hne_start'
  have hsub : t.edges.toFinset.filter (fun e => src e = a) ⊆ S.filter (fun e => src e = a) := by
    intro e he
    simp only [Finset.mem_filter, List.mem_toFinset] at he ⊢
    exact ⟨t.mem_S e he.1, he.2⟩
  have hlt_card : (t.edges.toFinset.filter fun e => src e = a).card <
      (S.filter fun e => src e = a).card := by
    have hle := Finset.card_le_card hsub
    have hne : (t.edges.toFinset.filter fun e => src e = a).card ≠
        (S.filter fun e => src e = a).card := by
      intro heq
      rw [heq] at hodd_in
      exact (Nat.not_even_iff_odd.mpr hodd_in) (hevenA a)
    omega
  have hex : ((S.filter fun e => src e = a) \
      (t.edges.toFinset.filter fun e => src e = a)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub]
    omega
  rcases hex with ⟨e', he'⟩
  simp only [Finset.mem_sdiff, Finset.mem_filter, List.mem_toFinset] at he'
  have he'not : e' ∉ t.edges := fun h => he'.2 ⟨h, he'.1.2⟩
  have hsrc : src (t.edges[t.edges.length - 1]'(by omega)) = src e' := by
    have : t.edges.length - 1 = 2 * m + 1 := by omega
    simpa [this, a] using he'.1.2.symm
  rcases altTrail_snoc_even t heven_len e' he'.1.1 he'not hsrc with ⟨t', ht'⟩
  have := hmax t'
  omega

/-- Alternating colors on a closed even-length alternating trail gives equal counts of `true`
and `false` edges at every left and right vertex. -/
private lemma closed_even_trail_balanced {A B E : Type} {src : E → A} {dst : E → B}
    {S : Finset E} {a₀ : A} (t : AltTrail src dst S a₀)
    (heven : t.edges.length % 2 = 0)
    (hclose : src (t.edges[t.edges.length - 1]'(by
      have := List.length_pos_of_ne_nil t.ne_nil; omega)) = a₀) :
    let col : E → Bool := fun e => (t.edges.idxOf e) % 2 == 0
    (∀ a : A,
      (t.edges.toFinset.filter fun e => src e = a ∧ col e = true).card =
      (t.edges.toFinset.filter fun e => src e = a ∧ col e = false).card) ∧
    (∀ b : B,
      (t.edges.toFinset.filter fun e => dst e = b ∧ col e = true).card =
      (t.edges.toFinset.filter fun e => dst e = b ∧ col e = false).card) := by
  intro col
  have hpos : 0 < t.edges.length := List.length_pos_of_ne_nil t.ne_nil
  have hcol_idx : ∀ (i : Fin t.edges.length),
      col (t.edges[i.1]'i.2) = (i.1 % 2 == 0) := by
    intro i
    simp only [col, List.Nodup.idxOf_getElem t.nodup i.1 i.2]
  constructor
  · intro a
    rw [fin_card_nodup_filter t.edges t.nodup (fun e => src e = a ∧ col e = true),
      fin_card_nodup_filter t.edges t.nodup (fun e => src e = a ∧ col e = false)]
    refine Finset.card_bij (fun i hi =>
        ⟨if i.1 = 0 then t.edges.length - 1 else i.1 - 1, by split_ifs <;> omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcol_idx] at hi ⊢
      have hi_ev : i.1 % 2 = 0 := by simpa using hi.2
      by_cases hi0 : i.1 = 0
      · simp only [if_pos hi0]
        refine ⟨?_, by simp; omega⟩
        rw [hclose]
        have hstart := t.start_src hpos
        have h0 : src (t.edges[0]'hpos) = a := by simpa [hi0] using hi.1
        exact hstart.symm.trans h0
      · simp only [if_neg hi0]
        have hlt : (i.1 - 1) + 1 < t.edges.length := by omega
        have hadj := t.adj (i.1 - 1) hlt
        rw [if_neg (by omega)] at hadj
        refine ⟨?_, by simp; omega⟩
        rw [hadj]
        have heqi : i.1 - 1 + 1 = i.1 := by omega
        simpa [heqi] using hi.1
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcol_idx] at hi₁ hi₂
      have h1 : i₁.1 % 2 = 0 := by simpa using hi₁.2
      have h2 : i₂.1 % 2 = 0 := by simpa using hi₂.2
      have hv := congrArg Fin.val h
      dsimp at hv
      ext
      split_ifs at hv <;> omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcol_idx] at hj
      have hj_odd : j.1 % 2 = 1 := by
        have : ¬ (j.1 % 2 = 0) := by simpa using hj.2
        omega
      refine ⟨⟨if j.1 + 1 = t.edges.length then 0 else j.1 + 1, by
        have hjlt := j.2; split_ifs <;> omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcol_idx]
        by_cases hjlast : j.1 + 1 = t.edges.length
        · simp only [if_pos hjlast]
          refine ⟨?_, by simp⟩
          rw [t.start_src hpos, ← hclose]
          have heqj : t.edges.length - 1 = j.1 := by omega
          simpa [heqj] using hj.1
        · simp only [if_neg hjlast]
          have hjlt := j.2
          have hlt : j.1 + 1 < t.edges.length := by omega
          have hadj := t.adj j.1 hlt
          rw [if_neg (by omega)] at hadj
          refine ⟨by rw [← hadj]; exact hj.1, by simp; omega⟩
      · ext; dsimp
        have hjlt := j.2
        by_cases hjlast : j.1 + 1 = t.edges.length
        · simp [hjlast]; omega
        · simp [hjlast]
  · intro b
    rw [fin_card_nodup_filter t.edges t.nodup (fun e => dst e = b ∧ col e = true),
      fin_card_nodup_filter t.edges t.nodup (fun e => dst e = b ∧ col e = false)]
    refine Finset.card_bij (fun i hi =>
        ⟨i.1 + 1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcol_idx] at hi
          have : i.1 % 2 = 0 := by simpa using hi.2
          omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcol_idx] at hi ⊢
      have hi_ev : i.1 % 2 = 0 := by simpa using hi.2
      have hlt : i.1 + 1 < t.edges.length := by omega
      have hadj := t.adj i.1 hlt
      rw [if_pos hi_ev] at hadj
      exact ⟨by rw [← hadj]; exact hi.1, by simp; omega⟩
    · intro i₁ _ i₂ _ h
      ext; have := congrArg Fin.val h; dsimp at this; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcol_idx] at hj
      have hj_odd : j.1 % 2 = 1 := by
        have : ¬ (j.1 % 2 = 0) := by simpa using hj.2
        omega
      refine ⟨⟨j.1 - 1, by omega⟩, ?_, by ext; dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcol_idx]
      have hlt : (j.1 - 1) + 1 < t.edges.length := by omega
      have hadj := t.adj (j.1 - 1) hlt
      rw [if_pos (by omega)] at hadj
      refine ⟨?_, by simp; omega⟩
      rw [hadj]
      have heqj : j.1 - 1 + 1 = j.1 := by omega
      simpa [heqj] using hj.1

/-- Any even-degree edge subset of a bipartite multigraph admits a 2-coloring with equal
`true`/`false` degrees at every left and right vertex. -/
private lemma even_deg_bipartite_split {A B E : Type} (src : E → A) (dst : E → B)
    (S : Finset E)
    (hevenA : ∀ a : A, Even (S.filter fun e => src e = a).card)
    (hevenB : ∀ b : B, Even (S.filter fun e => dst e = b).card) :
    ∃ col : E → Bool,
      (∀ a : A,
        (S.filter fun e => src e = a ∧ col e = true).card =
        (S.filter fun e => src e = a ∧ col e = false).card) ∧
      (∀ b : B,
        (S.filter fun e => dst e = b ∧ col e = true).card =
        (S.filter fun e => dst e = b ∧ col e = false).card) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hne : S.Nonempty
    · rcases exists_closed_even_trail S hne hevenA hevenB with ⟨a₀, t, heven_len, hclose⟩
      have hbal := closed_even_trail_balanced t heven_len hclose
      let T : Finset E := t.edges.toFinset
      have hT_sub : T ⊆ S := by
        intro e he; exact t.mem_S e (List.mem_toFinset.mp he)
      have hT_pos : 0 < T.card := by
        rw [List.toFinset_card_of_nodup t.nodup]
        exact List.length_pos_of_ne_nil t.ne_nil
      have hT_le : T.card ≤ S.card := Finset.card_le_card hT_sub
      let S' : Finset E := S \ T
      have hS'_card : S'.card < n := by
        rw [← hn, Finset.card_sdiff_of_subset hT_sub]; omega
      let colT : E → Bool := fun e => (t.edges.idxOf e) % 2 == 0
      have hTevenA : ∀ a : A, Even (T.filter fun e => src e = a).card := by
        intro a
        have hpart : (T.filter fun e => src e = a).card =
            (T.filter fun e => src e = a ∧ colT e = true).card +
            (T.filter fun e => src e = a ∧ colT e = false).card := by
          rw [← Finset.card_filter_add_card_filter_not (fun e => colT e = true)
            (s := T.filter fun e => src e = a)]
          simp [Finset.filter_filter]
        rw [hpart, hbal.1 a]
        exact ⟨_, by ring⟩
      have hTevenB : ∀ b : B, Even (T.filter fun e => dst e = b).card := by
        intro b
        have hpart : (T.filter fun e => dst e = b).card =
            (T.filter fun e => dst e = b ∧ colT e = true).card +
            (T.filter fun e => dst e = b ∧ colT e = false).card := by
          rw [← Finset.card_filter_add_card_filter_not (fun e => colT e = true)
            (s := T.filter fun e => dst e = b)]
          simp [Finset.filter_filter]
        rw [hpart, hbal.2 b]
        exact ⟨_, by ring⟩
      have hS'evenA : ∀ a : A, Even (S'.filter fun e => src e = a).card := by
        intro a
        have hdisj : Disjoint (S'.filter fun e => src e = a) (T.filter fun e => src e = a) :=
          Finset.disjoint_filter_filter disjoint_sdiff_self_left
        have hunion : (S'.filter fun e => src e = a) ∪ (T.filter fun e => src e = a) =
            S.filter fun e => src e = a := by
          ext e; simp only [S', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, h2⟩
            · exact ⟨hT_sub h1, h2⟩
          · rintro ⟨h1, h2⟩
            by_cases hT : e ∈ T
            · exact Or.inr ⟨hT, h2⟩
            · exact Or.inl ⟨⟨h1, hT⟩, h2⟩
        have hsum : (S'.filter fun e => src e = a).card + (T.filter fun e => src e = a).card =
            (S.filter fun e => src e = a).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        rcases hevenA a with ⟨k1, hk1⟩
        rcases hTevenA a with ⟨k2, hk2⟩
        exact ⟨k1 - k2, by omega⟩
      have hS'evenB : ∀ b : B, Even (S'.filter fun e => dst e = b).card := by
        intro b
        have hdisj : Disjoint (S'.filter fun e => dst e = b) (T.filter fun e => dst e = b) :=
          Finset.disjoint_filter_filter disjoint_sdiff_self_left
        have hunion : (S'.filter fun e => dst e = b) ∪ (T.filter fun e => dst e = b) =
            S.filter fun e => dst e = b := by
          ext e; simp only [S', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, h2⟩
            · exact ⟨hT_sub h1, h2⟩
          · rintro ⟨h1, h2⟩
            by_cases hT : e ∈ T
            · exact Or.inr ⟨hT, h2⟩
            · exact Or.inl ⟨⟨h1, hT⟩, h2⟩
        have hsum : (S'.filter fun e => dst e = b).card + (T.filter fun e => dst e = b).card =
            (S.filter fun e => dst e = b).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        rcases hevenB b with ⟨k1, hk1⟩
        rcases hTevenB b with ⟨k2, hk2⟩
        exact ⟨k1 - k2, by omega⟩
      rcases ih S'.card hS'_card S' hS'evenA hS'evenB rfl with ⟨col', hcol'A, hcol'B⟩
      refine ⟨fun e => if e ∈ T then colT e else col' e, ?_, ?_⟩
      · intro a
        have hsplit : ∀ b : Bool,
            (S.filter fun e => src e = a ∧ (if e ∈ T then colT e else col' e) = b).card =
            (S'.filter fun e => src e = a ∧ col' e = b).card +
            (T.filter fun e => src e = a ∧ colT e = b).card := by
          intro b
          rw [← Finset.card_union_of_disjoint
            (Finset.disjoint_filter_filter disjoint_sdiff_self_left)]
          congr 1; ext e
          simp only [S', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          by_cases hT : e ∈ T
          · simp [hT, hT_sub hT]
          · simp [hT]
        rw [hsplit true, hsplit false, hcol'A a, hbal.1 a]
      · intro b
        have hsplit : ∀ c : Bool,
            (S.filter fun e => dst e = b ∧ (if e ∈ T then colT e else col' e) = c).card =
            (S'.filter fun e => dst e = b ∧ col' e = c).card +
            (T.filter fun e => dst e = b ∧ colT e = c).card := by
          intro c
          rw [← Finset.card_union_of_disjoint
            (Finset.disjoint_filter_filter disjoint_sdiff_self_left)]
          congr 1; ext e
          simp only [S', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          by_cases hT : e ∈ T
          · simp [hT, hT_sub hT]
          · simp [hT]
        rw [hsplit true, hsplit false, hcol'B b, hbal.2 b]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨fun _ => false, fun _ => by simp, fun _ => by simp⟩

/-- One-step Euler-tour halving: split a finite bipartite multigraph of max degree `≤ D`
into two subgraphs of max degree `≤ (D + 1) / 2`. -/
private lemma bipartite_halving_one {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    (src : E → A) (dst : E → B) (D : ℕ)
    (hA : ∀ a : A, (Finset.univ.filter fun e => src e = a).card ≤ D)
    (hB : ∀ b : B, (Finset.univ.filter fun e => dst e = b).card ≤ D) :
    ∃ col : E → Bool,
      ∀ c : Bool,
        (∀ a : A, (Finset.univ.filter fun e => src e = a ∧ col e = c).card ≤ (D + 1) / 2) ∧
        (∀ b : B, (Finset.univ.filter fun e => dst e = b ∧ col e = c).card ≤ (D + 1) / 2) := by
  let degA : A → ℕ := fun a => (Finset.univ.filter fun e => src e = a).card
  let degB : B → ℕ := fun b => (Finset.univ.filter fun e => dst e = b).card
  let oddA : Finset A := Finset.univ.filter fun a => Odd (degA a)
  let oddB : Finset B := Finset.univ.filter fun b => Odd (degB b)
  -- Show `oddA.card` and `oddB.card` have the same parity (both equal `|E| mod 2`)
  have hsumA : ∑ a : A, degA a = Fintype.card E := by
    simp only [degA]
    rw [← Finset.card_eq_sum_card_fiberwise (f := src) (t := Finset.univ)
      (fun e _ => Finset.mem_univ _)]
    simp
  have hsumB : ∑ b : B, degB b = Fintype.card E := by
    simp only [degB]
    rw [← Finset.card_eq_sum_card_fiberwise (f := dst) (t := Finset.univ)
      (fun e _ => Finset.mem_univ _)]
    simp
  have hparA : oddA.card % 2 = Fintype.card E % 2 := by
    have h1 : (∑ a : A, degA a) % 2 = (∑ a : A, degA a % 2) % 2 := Finset.sum_nat_mod _ _ _
    rw [hsumA] at h1
    have h2 : ∑ a : A, degA a % 2 = oddA.card := by
      have : ∀ a : A, degA a % 2 = if Odd (degA a) then 1 else 0 := by
        intro a; by_cases ho : Odd (degA a)
        · rw [if_pos ho]; exact Nat.odd_iff.mp ho
        · rw [if_neg ho]; exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
      simp_rw [this, Finset.sum_boole, Nat.cast_id]
      rfl
    rw [h2] at h1
    exact h1.symm
  have hparB : oddB.card % 2 = Fintype.card E % 2 := by
    have h1 : (∑ b : B, degB b) % 2 = (∑ b : B, degB b % 2) % 2 := Finset.sum_nat_mod _ _ _
    rw [hsumB] at h1
    have h2 : ∑ b : B, degB b % 2 = oddB.card := by
      have : ∀ b : B, degB b % 2 = if Odd (degB b) then 1 else 0 := by
        intro b; by_cases ho : Odd (degB b)
        · rw [if_pos ho]; exact Nat.odd_iff.mp ho
        · rw [if_neg ho]; exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
      simp_rw [this, Finset.sum_boole, Nat.cast_id]
      rfl
    rw [h2] at h1
    exact h1.symm
  have hpar : oddA.card % 2 = oddB.card % 2 := hparA.trans hparB.symm
  -- Augment with dummy vertices `none : Option A`, `none : Option B` and dummy edges
  let extra : Bool := decide (Odd oddA.card)
  let E_aug := E ⊕ { a : A // a ∈ oddA } ⊕ { b : B // b ∈ oddB } ⊕ Fin (if extra then 1 else 0)
  let src' : E_aug → Option A := fun e =>
    match e with
    | Sum.inl e => some (src e)
    | Sum.inr (Sum.inl a) => some a.1
    | Sum.inr (Sum.inr (Sum.inl _)) => none
    | Sum.inr (Sum.inr (Sum.inr _)) => none
  let dst' : E_aug → Option B := fun e =>
    match e with
    | Sum.inl e => some (dst e)
    | Sum.inr (Sum.inl _) => none
    | Sum.inr (Sum.inr (Sum.inl b)) => some b.1
    | Sum.inr (Sum.inr (Sum.inr _)) => none
  have hcard_src_some : ∀ a : A,
      (Finset.univ.filter fun e : E_aug => src' e = some a).card =
        degA a + if a ∈ oddA then 1 else 0 := by
    intro a
    have hbij : (Finset.univ.filter fun e : E_aug => src' e = some a).card =
        (Finset.univ.filter fun e : E => src e = a).card +
        (Finset.univ.filter fun x : { a' : A // a' ∈ oddA } => x.1 = a).card := by
      let f : { e : E_aug // src' e = some a } →
          { e : E // src e = a } ⊕ { x : { a' : A // a' ∈ oddA } // x.1 = a } := fun ⟨e, he⟩ =>
        match e, he with
        | Sum.inl e, he => Sum.inl ⟨e, Option.some.inj he⟩
        | Sum.inr (Sum.inl x), he => Sum.inr ⟨x, Option.some.inj he⟩
        | Sum.inr (Sum.inr (Sum.inl _)), he => nomatch he
        | Sum.inr (Sum.inr (Sum.inr _)), he => nomatch he
      let g : { e : E // src e = a } ⊕ { x : { a' : A // a' ∈ oddA } // x.1 = a } →
          { e : E_aug // src' e = some a } := fun s =>
        match s with
        | Sum.inl ⟨e, he⟩ => ⟨Sum.inl e, congrArg some he⟩
        | Sum.inr ⟨x, hx⟩ => ⟨Sum.inr (Sum.inl x), congrArg some hx⟩
      have heq : Fintype.card { e : E_aug // src' e = some a } =
          Fintype.card ({ e : E // src e = a } ⊕ { x : { a' : A // a' ∈ oddA } // x.1 = a }) :=
        Fintype.card_congr ⟨f, g,
          (by rintro ⟨e, he⟩; rcases e with e | x | b | u
              · rfl
              · rfl
              · dsimp [src'] at he; cases he
              · dsimp [src'] at he; cases he),
          (by rintro (⟨e, he⟩ | ⟨x, hx⟩) <;> rfl)⟩
      simpa [Fintype.card_subtype] using heq
    rw [hbij]
    congr 1
    by_cases ha : a ∈ oddA
    · rw [if_pos ha, Finset.card_eq_one]
      refine ⟨⟨a, ha⟩, ?_⟩
      ext ⟨x, hx⟩; simp
    · rw [if_neg ha, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨x, hx⟩ _ hxa; subst hxa; exact ha hx
  have hcard_dst_some : ∀ b : B,
      (Finset.univ.filter fun e : E_aug => dst' e = some b).card =
        degB b + if b ∈ oddB then 1 else 0 := by
    intro b
    have hbij : (Finset.univ.filter fun e : E_aug => dst' e = some b).card =
        (Finset.univ.filter fun e : E => dst e = b).card +
        (Finset.univ.filter fun x : { b' : B // b' ∈ oddB } => x.1 = b).card := by
      let f : { e : E_aug // dst' e = some b } →
          { e : E // dst e = b } ⊕ { x : { b' : B // b' ∈ oddB } // x.1 = b } := fun ⟨e, he⟩ =>
        match e, he with
        | Sum.inl e, he => Sum.inl ⟨e, Option.some.inj he⟩
        | Sum.inr (Sum.inl _), he => nomatch he
        | Sum.inr (Sum.inr (Sum.inl x)), he => Sum.inr ⟨x, Option.some.inj he⟩
        | Sum.inr (Sum.inr (Sum.inr _)), he => nomatch he
      let g : { e : E // dst e = b } ⊕ { x : { b' : B // b' ∈ oddB } // x.1 = b } →
          { e : E_aug // dst' e = some b } := fun s =>
        match s with
        | Sum.inl ⟨e, he⟩ => ⟨Sum.inl e, congrArg some he⟩
        | Sum.inr ⟨x, hx⟩ => ⟨Sum.inr (Sum.inr (Sum.inl x)), congrArg some hx⟩
      have heq : Fintype.card { e : E_aug // dst' e = some b } =
          Fintype.card ({ e : E // dst e = b } ⊕ { x : { b' : B // b' ∈ oddB } // x.1 = b }) :=
        Fintype.card_congr ⟨f, g,
          (by rintro ⟨e, he⟩; rcases e with e | a | x | u
              · rfl
              · dsimp [dst'] at he; cases he
              · rfl
              · dsimp [dst'] at he; cases he),
          (by rintro (⟨e, he⟩ | ⟨x, hx⟩) <;> rfl)⟩
      simpa [Fintype.card_subtype] using heq
    rw [hbij]
    congr 1
    by_cases hb : b ∈ oddB
    · rw [if_pos hb, Finset.card_eq_one]
      refine ⟨⟨b, hb⟩, ?_⟩
      ext ⟨x, hx⟩; simp
    · rw [if_neg hb, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨x, hx⟩ _ hxb; subst hxb; exact hb hx
  have hcard_src_none :
      (Finset.univ.filter fun e : E_aug => src' e = none).card =
        oddB.card + if extra then 1 else 0 := by
    let f : { e : E_aug // src' e = none } →
        { b : B // b ∈ oddB } ⊕ Fin (if extra then 1 else 0) := fun ⟨e, he⟩ =>
      match e, he with
      | Sum.inl _, he => nomatch he
      | Sum.inr (Sum.inl _), he => nomatch he
      | Sum.inr (Sum.inr (Sum.inl b)), _ => Sum.inl b
      | Sum.inr (Sum.inr (Sum.inr u)), _ => Sum.inr u
    let g : { b : B // b ∈ oddB } ⊕ Fin (if extra then 1 else 0) →
        { e : E_aug // src' e = none } := fun s =>
      match s with
      | Sum.inl b => ⟨Sum.inr (Sum.inr (Sum.inl b)), rfl⟩
      | Sum.inr u => ⟨Sum.inr (Sum.inr (Sum.inr u)), rfl⟩
    have heq : Fintype.card { e : E_aug // src' e = none } =
        Fintype.card ({ b : B // b ∈ oddB } ⊕ Fin (if extra then 1 else 0)) :=
      Fintype.card_congr ⟨f, g,
        (by rintro ⟨e, he⟩; rcases e with e | a | b | u
            · dsimp [src'] at he; cases he
            · dsimp [src'] at he; cases he
            · rfl
            · rfl),
        (by rintro (b | u) <;> rfl)⟩
    rw [Fintype.card_subtype] at heq
    rw [heq, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  have hcard_dst_none :
      (Finset.univ.filter fun e : E_aug => dst' e = none).card =
        oddA.card + if extra then 1 else 0 := by
    let f : { e : E_aug // dst' e = none } →
        { a : A // a ∈ oddA } ⊕ Fin (if extra then 1 else 0) := fun ⟨e, he⟩ =>
      match e, he with
      | Sum.inl _, he => nomatch he
      | Sum.inr (Sum.inl a), _ => Sum.inl a
      | Sum.inr (Sum.inr (Sum.inl _)), he => nomatch he
      | Sum.inr (Sum.inr (Sum.inr u)), _ => Sum.inr u
    let g : { a : A // a ∈ oddA } ⊕ Fin (if extra then 1 else 0) →
        { e : E_aug // dst' e = none } := fun s =>
      match s with
      | Sum.inl a => ⟨Sum.inr (Sum.inl a), rfl⟩
      | Sum.inr u => ⟨Sum.inr (Sum.inr (Sum.inr u)), rfl⟩
    have heq : Fintype.card { e : E_aug // dst' e = none } =
        Fintype.card ({ a : A // a ∈ oddA } ⊕ Fin (if extra then 1 else 0)) :=
      Fintype.card_congr ⟨f, g,
        (by rintro ⟨e, he⟩; rcases e with e | a | b | u
            · dsimp [dst'] at he; cases he
            · rfl
            · dsimp [dst'] at he; cases he
            · rfl),
        (by rintro (a | u) <;> rfl)⟩
    rw [Fintype.card_subtype] at heq
    rw [heq, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  have hevenA' : ∀ a : Option A, Even (Finset.univ.filter fun e : E_aug => src' e = a).card := by
    rintro (none | a)
    · rw [hcard_src_none]
      by_cases ho : Odd oddA.card
      · have hex : extra = true := decide_eq_true ho
        rw [if_pos hex]
        have hoB : Odd oddB.card := Nat.odd_iff.mpr (hpar.symm.trans (Nat.odd_iff.mp ho))
        rcases hoB with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
      · have hex : extra = false := decide_eq_false ho
        rw [if_neg (by simp [hex]), add_zero]
        have heB : Even oddB.card := Nat.even_iff.mpr (hpar.symm.trans (Nat.even_iff.mp
          (Nat.not_odd_iff_even.mp ho)))
        exact heB
    · rw [hcard_src_some]
      by_cases ha : a ∈ oddA
      · rw [if_pos ha]
        rcases (Finset.mem_filter.mp ha).2 with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
      · rw [if_neg ha, add_zero]
        have : ¬ Odd (degA a) := fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
        exact Nat.not_odd_iff_even.mp this
  have hevenB' : ∀ b : Option B, Even (Finset.univ.filter fun e : E_aug => dst' e = b).card := by
    rintro (none | b)
    · rw [hcard_dst_none]
      by_cases ho : Odd oddA.card
      · have hex : extra = true := decide_eq_true ho
        rw [if_pos hex]
        rcases ho with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
      · have hex : extra = false := decide_eq_false ho
        rw [if_neg (by simp [hex]), add_zero]
        exact Nat.not_odd_iff_even.mp ho
    · rw [hcard_dst_some]
      by_cases hb : b ∈ oddB
      · rw [if_pos hb]
        rcases (Finset.mem_filter.mp hb).2 with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
      · rw [if_neg hb, add_zero]
        have : ¬ Odd (degB b) := fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
        exact Nat.not_odd_iff_even.mp this
  rcases even_deg_bipartite_split src' dst' Finset.univ
      (fun a => by convert hevenA' a) (fun b => by convert hevenB' b) with
    ⟨col', hcol'A, hcol'B⟩
  refine ⟨fun e => col' (Sum.inl e), fun c => ⟨?_, ?_⟩⟩
  · intro a
    have hinj : (Finset.univ.filter fun e : E => src e = a ∧ col' (Sum.inl e) = c).card ≤
        (Finset.univ.filter fun e : E_aug => src' e = some a ∧ col' e = c).card := by
      refine Finset.card_le_card_of_injOn Sum.inl ?_ ?_
      · intro e he
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred] at he ⊢
        exact ⟨congrArg some he.1, he.2⟩
      · intro e₁ _ e₂ _ h; exact Sum.inl.inj h
    have hsum : (Finset.univ.filter fun e : E_aug => src' e = some a ∧ col' e = true).card +
        (Finset.univ.filter fun e : E_aug => src' e = some a ∧ col' e = false).card =
        (Finset.univ.filter fun e : E_aug => src' e = some a).card := by
      rw [← Finset.card_filter_add_card_filter_not (fun e : E_aug => col' e = true)
        (s := Finset.univ.filter fun e : E_aug => src' e = some a)]
      simp only [Finset.filter_filter, Bool.not_eq_true]
    have heq : (Finset.univ.filter fun e : E_aug => src' e = some a ∧ col' e = true).card =
        (Finset.univ.filter fun e : E_aug => src' e = some a ∧ col' e = false).card := by
      convert hcol'A (some a)
    have htot := hcard_src_some a
    have hleD : degA a ≤ D := hA a
    have hite : (if a ∈ oddA then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hhalf : (Finset.univ.filter fun e : E_aug => src' e = some a ∧ col' e = c).card ≤
        (D + 1) / 2 := by
      cases c <;> omega
    exact le_trans hinj hhalf
  · intro b
    have hinj : (Finset.univ.filter fun e : E => dst e = b ∧ col' (Sum.inl e) = c).card ≤
        (Finset.univ.filter fun e : E_aug => dst' e = some b ∧ col' e = c).card := by
      refine Finset.card_le_card_of_injOn Sum.inl ?_ ?_
      · intro e he
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred] at he ⊢
        exact ⟨congrArg some he.1, he.2⟩
      · intro e₁ _ e₂ _ h; exact Sum.inl.inj h
    have hsum : (Finset.univ.filter fun e : E_aug => dst' e = some b ∧ col' e = true).card +
        (Finset.univ.filter fun e : E_aug => dst' e = some b ∧ col' e = false).card =
        (Finset.univ.filter fun e : E_aug => dst' e = some b).card := by
      rw [← Finset.card_filter_add_card_filter_not (fun e : E_aug => col' e = true)
        (s := Finset.univ.filter fun e : E_aug => dst' e = some b)]
      simp only [Finset.filter_filter, Bool.not_eq_true]
    have heq : (Finset.univ.filter fun e : E_aug => dst' e = some b ∧ col' e = true).card =
        (Finset.univ.filter fun e : E_aug => dst' e = some b ∧ col' e = false).card := by
      convert hcol'B (some b)
    have htot := hcard_dst_some b
    have hleD : degB b ≤ D := hB b
    have hite : (if b ∈ oddB then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hhalf : (Finset.univ.filter fun e : E_aug => dst' e = some b ∧ col' e = c).card ≤
        (D + 1) / 2 := by
      cases c <;> omega
    exact le_trans hinj hhalf

private lemma ceil_div_two_pow_succ (D s : ℕ) :
    ((D + 2 ^ s - 1) / 2 ^ s + 1) / 2 = (D + 2 ^ (s + 1) - 1) / 2 ^ (s + 1) := by
  have hpos : 0 < 2 ^ s := by positivity
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  have h1 : (D + 2 ^ s * 2 - 1) / 2 ^ s = (D + 2 ^ s - 1) / 2 ^ s + 1 := by
    have : D + 2 ^ s * 2 - 1 = (D + 2 ^ s - 1) + 2 ^ s := by omega
    rw [this, Nat.add_div_right _ hpos]
  rw [h1]

/-- Part (1a): Iterated bipartite Euler-tour halving into `2^s` subgraphs. -/
private lemma bipartite_euler_halving (A B E : Type) [Fintype A] [Fintype B] [Fintype E]
    (src : E → A) (dst : E → B) (D s : ℕ)
    (hA : ∀ a : A, (Finset.univ.filter fun e => src e = a).card ≤ D)
    (hB : ∀ b : B, (Finset.univ.filter fun e => dst e = b).card ≤ D) :
    ∃ color : E → Fin (2 ^ s),
      ∀ c : Fin (2 ^ s),
        (∀ a : A, (Finset.univ.filter fun e => src e = a ∧ color e = c).card ≤
          (D + 2 ^ s - 1) / 2 ^ s) ∧
        (∀ b : B, (Finset.univ.filter fun e => dst e = b ∧ color e = c).card ≤
          (D + 2 ^ s - 1) / 2 ^ s) := by
  induction s generalizing E D with
  | zero =>
    refine ⟨fun _ => ⟨0, by norm_num⟩, fun c => ⟨fun a => ?_, fun b => ?_⟩⟩
    · have hc : c = ⟨0, by norm_num⟩ := Fin.ext (by have := c.2; simp at this; omega)
      subst hc; simpa using hA a
    · have hc : c = ⟨0, by norm_num⟩ := Fin.ext (by have := c.2; simp at this; omega)
      subst hc; simpa using hB b
  | succ s ih =>
    rcases bipartite_halving_one src dst D hA hB with ⟨col1, hcol1⟩
    let E0 := { e : E // col1 e = false }
    let E1 := { e : E // col1 e = true }
    have hE0A : ∀ a : A, (Finset.univ.filter fun e : E0 => src e.1 = a).card ≤ (D + 1) / 2 := by
      intro a
      calc
        (Finset.univ.filter fun e : E0 => src e.1 = a).card
            = (Finset.univ.filter fun e : E => src e = a ∧ col1 e = false).card := by
          refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
          · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            exact ⟨he, e.2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            exact ⟨⟨e, he.2⟩, by simp [he.1], rfl⟩
        _ ≤ (D + 1) / 2 := (hcol1 false).1 a
    have hE0B : ∀ b : B, (Finset.univ.filter fun e : E0 => dst e.1 = b).card ≤ (D + 1) / 2 := by
      intro b
      calc
        (Finset.univ.filter fun e : E0 => dst e.1 = b).card
            = (Finset.univ.filter fun e : E => dst e = b ∧ col1 e = false).card := by
          refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
          · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            exact ⟨he, e.2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            exact ⟨⟨e, he.2⟩, by simp [he.1], rfl⟩
        _ ≤ (D + 1) / 2 := (hcol1 false).2 b
    have hE1A : ∀ a : A, (Finset.univ.filter fun e : E1 => src e.1 = a).card ≤ (D + 1) / 2 := by
      intro a
      calc
        (Finset.univ.filter fun e : E1 => src e.1 = a).card
            = (Finset.univ.filter fun e : E => src e = a ∧ col1 e = true).card := by
          refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
          · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            exact ⟨he, e.2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            exact ⟨⟨e, he.2⟩, by simp [he.1], rfl⟩
        _ ≤ (D + 1) / 2 := (hcol1 true).1 a
    have hE1B : ∀ b : B, (Finset.univ.filter fun e : E1 => dst e.1 = b).card ≤ (D + 1) / 2 := by
      intro b
      calc
        (Finset.univ.filter fun e : E1 => dst e.1 = b).card
            = (Finset.univ.filter fun e : E => dst e = b ∧ col1 e = true).card := by
          refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
          · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            exact ⟨he, e.2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            exact ⟨⟨e, he.2⟩, by simp [he.1], rfl⟩
        _ ≤ (D + 1) / 2 := (hcol1 true).2 b
    rcases ih E0 (fun e => src e.1) (fun e => dst e.1) ((D + 1) / 2) hE0A hE0B with ⟨c0, hc0⟩
    rcases ih E1 (fun e => src e.1) (fun e => dst e.1) ((D + 1) / 2) hE1A hE1B with ⟨c1, hc1⟩
    have hceil : ((D + 1) / 2 + 2 ^ s - 1) / 2 ^ s = (D + 2 ^ (s + 1) - 1) / 2 ^ (s + 1) := by
      have hpos : 0 < 2 ^ s := by positivity
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have h1 : (D + 2 * 2 ^ s - 1) / 2 = (D + 1) / 2 + 2 ^ s - 1 := by omega
      rw [h1]
    let color : E → Fin (2 ^ (s + 1)) := fun e =>
      if h : col1 e = false then
        ⟨(c0 ⟨e, h⟩).1, by have := (c0 ⟨e, h⟩).2; rw [pow_succ]; omega⟩
      else
        ⟨2 ^ s + (c1 ⟨e, by cases h' : col1 e <;> simp_all⟩).1, by
          have := (c1 ⟨e, by cases h' : col1 e <;> simp_all⟩).2; rw [pow_succ]; omega⟩
    refine ⟨color, ?_⟩
    intro c
    by_cases hclt : c.1 < 2 ^ s
    · let c' : Fin (2 ^ s) := ⟨c.1, hclt⟩
      have hcol_eq : ∀ e : E, color e = c ↔ ∃ h : col1 e = false, c0 ⟨e, h⟩ = c' := by
        intro e
        dsimp only [color]
        split_ifs with h
        · constructor
          · intro heq; exact ⟨h, Fin.ext (by simpa [c'] using congrArg Fin.val heq)⟩
          · rintro ⟨_, hc'⟩; exact Fin.ext (by simpa [c'] using congrArg Fin.val hc')
        · constructor
          · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
          · rintro ⟨hf, _⟩; exact (h hf).elim
      refine ⟨fun a => ?_, fun b => ?_⟩
      · rw [← hceil]
        calc
          (Finset.univ.filter fun e : E => src e = a ∧ color e = c).card
              = (Finset.univ.filter fun e : E0 => src e.1 = a ∧ c0 e = c').card := by
            symm
            refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
              exact ⟨he.1, (hcol_eq e.1).mpr ⟨e.2, he.2⟩⟩
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
              rcases (hcol_eq e).mp he.2 with ⟨hf, hc'⟩
              exact ⟨⟨e, hf⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨he.1, hc'⟩, rfl⟩
          _ ≤ ((D + 1) / 2 + 2 ^ s - 1) / 2 ^ s := (hc0 c').1 a
      · rw [← hceil]
        calc
          (Finset.univ.filter fun e : E => dst e = b ∧ color e = c).card
              = (Finset.univ.filter fun e : E0 => dst e.1 = b ∧ c0 e = c').card := by
            symm
            refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
              exact ⟨he.1, (hcol_eq e.1).mpr ⟨e.2, he.2⟩⟩
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
              rcases (hcol_eq e).mp he.2 with ⟨hf, hc'⟩
              exact ⟨⟨e, hf⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨he.1, hc'⟩, rfl⟩
          _ ≤ ((D + 1) / 2 + 2 ^ s - 1) / 2 ^ s := (hc0 c').2 b
    · have hc_lt2 : c.1 < 2 ^ s * 2 := by simpa [pow_succ] using c.2
      let c' : Fin (2 ^ s) := ⟨c.1 - 2 ^ s, by omega⟩
      have hcol_eq : ∀ e : E, color e = c ↔ ∃ h : col1 e = true, c1 ⟨e, h⟩ = c' := by
        intro e
        dsimp only [color]
        split_ifs with h
        · constructor
          · intro heq
            have hv := congrArg Fin.val heq; dsimp at hv
            have := (c0 ⟨e, h⟩).2; omega
          · rintro ⟨ht, _⟩; rw [h] at ht; cases ht
        · have ht : col1 e = true := by cases h' : col1 e <;> simp_all
          constructor
          · intro heq
            have hv := congrArg Fin.val heq; dsimp at hv
            exact ⟨ht, Fin.ext (by dsimp [c']; omega)⟩
          · rintro ⟨_, hc'⟩
            have hv := congrArg Fin.val hc'; dsimp [c'] at hv
            exact Fin.ext (by dsimp; omega)
      refine ⟨fun a => ?_, fun b => ?_⟩
      · rw [← hceil]
        calc
          (Finset.univ.filter fun e : E => src e = a ∧ color e = c).card
              = (Finset.univ.filter fun e : E1 => src e.1 = a ∧ c1 e = c').card := by
            symm
            refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
              exact ⟨he.1, (hcol_eq e.1).mpr ⟨e.2, he.2⟩⟩
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
              rcases (hcol_eq e).mp he.2 with ⟨ht, hc'⟩
              exact ⟨⟨e, ht⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨he.1, hc'⟩, rfl⟩
          _ ≤ ((D + 1) / 2 + 2 ^ s - 1) / 2 ^ s := (hc1 c').1 a
      · rw [← hceil]
        calc
          (Finset.univ.filter fun e : E => dst e = b ∧ color e = c).card
              = (Finset.univ.filter fun e : E1 => dst e.1 = b ∧ c1 e = c').card := by
            symm
            refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
              exact ⟨he.1, (hcol_eq e.1).mpr ⟨e.2, he.2⟩⟩
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
              rcases (hcol_eq e).mp he.2 with ⟨ht, hc'⟩
              exact ⟨⟨e, ht⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨he.1, hc'⟩, rfl⟩
          _ ≤ ((D + 1) / 2 + 2 ^ s - 1) / 2 ^ s := (hc1 c').2 b

end EulerHalving

/-! ## Section 2: Part (1b) — Address space `I_h` and Euler-tour factorization `ϖ` -/

section AddressFactorization

/-- Extend an injection from a finite subset `S ⊆ α` into `α` to a permutation of `α`. -/
private lemma extend_inj_to_perm {α : Type} [Fintype α] (S : Finset α)
    (f : { x : α // x ∈ S } → α) (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm α, ∀ x (hx : x ∈ S), σ x = f ⟨x, hx⟩ := by
  let T : Finset α := Finset.univ.image f
  have hTcard : T.card = S.card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe]
  have hcompl : Fintype.card { x : α // x ∉ S } = Fintype.card { y : α // y ∉ T } := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe,
      hTcard]
  let eRest : { x : α // x ∉ S } ≃ { y : α // y ∉ T } := Fintype.equivOfCardEq hcompl
  let g : α → α := fun x => if hx : x ∈ S then f ⟨x, hx⟩ else (eRest ⟨x, hx⟩).1
  have hginj : Function.Injective g := by
    intro x₁ x₂ heq
    dsimp only [g] at heq
    split_ifs at heq with h1 h2 h2
    · exact congrArg Subtype.val (hf heq)
    · exfalso
      have hmem : (eRest ⟨x₂, h2⟩).1 ∈ T := heq ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
      exact (eRest ⟨x₂, h2⟩).2 hmem
    · exfalso
      have hmem : (eRest ⟨x₁, h1⟩).1 ∈ T := heq.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
      exact (eRest ⟨x₁, h1⟩).2 hmem
    · have := eRest.injective (Subtype.ext heq)
      exact congrArg Subtype.val this
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), fun x hx => ?_⟩
  simp [g, hx]

/-- Stitch fiberwise permutations along `proj : α → β` into a global permutation preserving `proj`. -/
private def stitchPerm {α β : Type} (proj : α → β)
    (σ : ∀ b : β, Equiv.Perm { x : α // proj x = b }) : Equiv.Perm α where
  toFun x := (σ (proj x) ⟨x, rfl⟩).1
  invFun x := ((σ (proj x))⁻¹ ⟨x, rfl⟩).1
  left_inv x := by
    have h1 : proj (σ (proj x) ⟨x, rfl⟩).1 = proj x := (σ (proj x) ⟨x, rfl⟩).2
    have : ∀ (b : β) (hb : proj (σ (proj x) ⟨x, rfl⟩).1 = b),
        ((σ b)⁻¹ ⟨(σ (proj x) ⟨x, rfl⟩).1, hb⟩).1 = x := by
      intro b hb
      have heq : b = proj x := hb.symm.trans h1
      subst heq
      have hsub : (⟨(σ (proj x) ⟨x, rfl⟩).1, hb⟩ : { y : α // proj y = proj x }) =
          σ (proj x) ⟨x, rfl⟩ := Subtype.ext rfl
      rw [hsub]
      change ((σ (proj x)).symm (σ (proj x) ⟨x, rfl⟩)).1 = x
      rw [Equiv.symm_apply_apply]
    exact this _ rfl
  right_inv x := by
    have h1 : proj ((σ (proj x))⁻¹ ⟨x, rfl⟩).1 = proj x := ((σ (proj x))⁻¹ ⟨x, rfl⟩).2
    have : ∀ (b : β) (hb : proj ((σ (proj x))⁻¹ ⟨x, rfl⟩).1 = b),
        (σ b ⟨((σ (proj x))⁻¹ ⟨x, rfl⟩).1, hb⟩).1 = x := by
      intro b hb
      have heq : b = proj x := hb.symm.trans h1
      subst heq
      have hsub : (⟨((σ (proj x))⁻¹ ⟨x, rfl⟩).1, hb⟩ : { y : α // proj y = proj x }) =
          (σ (proj x))⁻¹ ⟨x, rfl⟩ := Subtype.ext rfl
      rw [hsub]
      change (σ (proj x) ((σ (proj x)).symm ⟨x, rfl⟩)).1 = x
      rw [Equiv.apply_symm_apply]
    exact this _ rfl

private lemma stitchPerm_proj {α β : Type} (proj : α → β)
    (σ : ∀ b : β, Equiv.Perm { x : α // proj x = b }) (x : α) :
    proj (stitchPerm proj σ x) = proj x :=
  (σ (proj x) ⟨x, rfl⟩).2

private lemma sameFiber_span_single_iff {Fq : Type} [Field Fq] {ℓ r : ℕ}
    (j₀ : Fin ℓ) (u u' : Fin ℓ → Fin r → Fq) :
    (∀ t : Fin r, (fun j => u' j t - u j t) ∈ Submodule.span Fq {Pi.single j₀ (1 : Fq)}) ↔
    (∀ j : Fin ℓ, j ≠ j₀ → u' j = u j) := by
  constructor
  · intro h j hj
    funext t
    rcases Submodule.mem_span_singleton.mp (h t) with ⟨c, hc⟩
    have := congrFun hc j
    simp only [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero] at this
    exact sub_eq_zero.mp this.symm
  · intro h t
    rw [Submodule.mem_span_singleton]
    refine ⟨u' j₀ t - u j₀ t, ?_⟩
    funext j
    by_cases hj : j = j₀
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj, h j hj]

private lemma sameFiber_bot_iff {Fq : Type} [Field Fq] {ℓ r : ℕ}
    (u u' : Fin ℓ → Fin r → Fq) :
    (∀ t : Fin r, (fun j => u' j t - u j t) ∈ (⊥ : Submodule Fq (Fin ℓ → Fq))) ↔
    u' = u := by
  constructor
  · intro h
    funext j t
    have ht := (Submodule.mem_bot Fq).mp (h t)
    have := congrFun ht j
    exact sub_eq_zero.mp this
  · intro h t
    rw [h, Submodule.mem_bot]
    funext j; simp

private lemma addr_size_bounds (q ℓ dStar h : ℕ) (hq : 1000 ≤ q) :
    let m : ℕ := 6 * dStar
    let r0 : ℕ := Nat.log q (2 ^ h) / (ℓ + m)
    let r : ℕ := if 100 * ℓ ^ 2 ≤ q ^ (m * r0) then r0 else 0
    let cardU : ℕ := q ^ r
    let c : ℕ :=
      if 100 * ℓ ^ 2 ≤ q ^ (m * r0) then
        2 * ((2 ^ h + cardU ^ (ℓ + m) - 1) / cardU ^ (ℓ + m))
      else 2 * 2 ^ h
    2 * 2 ^ h ≤ c * cardU ^ (ℓ + m) ∧
    c * cardU ^ (ℓ + m) < 4 * 2 ^ h ∧
    2 ∣ c ∧
    2 ^ h ≤ (c / 2) * cardU ^ (ℓ + m) := by
  intro m r0 r cardU c
  have hNpos : 0 < 2 ^ h := by positivity
  by_cases hcond : 100 * ℓ ^ 2 ≤ q ^ (m * r0)
  · have hr : r = r0 := if_pos hcond
    have hc : c = 2 * ((2 ^ h + cardU ^ (ℓ + m) - 1) / cardU ^ (ℓ + m)) := if_pos hcond
    set B := cardU ^ (ℓ + m)
    have hBpos : 0 < B := by
      have : 0 < q := by omega
      dsimp [B, cardU]; positivity
    have hBleN : B ≤ 2 ^ h := by
      have h1 : r0 * (ℓ + m) ≤ Nat.log q (2 ^ h) := Nat.div_mul_le_self _ _
      have h2 : B = q ^ (r0 * (ℓ + m)) := by
        dsimp [B, cardU]; rw [hr, ← pow_mul]
      rw [h2]
      calc
        q ^ (r0 * (ℓ + m)) ≤ q ^ Nat.log q (2 ^ h) :=
          Nat.pow_le_pow_right (by omega) h1
        _ ≤ 2 ^ h := Nat.pow_log_le_self q (by positivity)
    set k := (2 ^ h + B - 1) / B
    have hk_mul_ge : 2 ^ h ≤ k * B := by
      have hmod : 2 ^ h + B - 1 = k * B + (2 ^ h + B - 1) % B := by
        rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
      have hlt : (2 ^ h + B - 1) % B < B := Nat.mod_lt _ hBpos
      omega
    have hk_mul_le : k * B ≤ 2 ^ h + B - 1 := by
      rw [mul_comm]; exact Nat.mul_div_le _ _
    have hc2 : c / 2 = k := by rw [hc, Nat.mul_div_right _ (by norm_num)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hc, mul_assoc]; omega
    · rw [hc, mul_assoc]; omega
    · rw [hc]; exact dvd_mul_right 2 k
    · rw [hc2]; exact hk_mul_ge
  · have hr : r = 0 := if_neg hcond
    have hcardU : cardU = 1 := by dsimp [cardU]; rw [hr, pow_zero]
    have hc : c = 2 * 2 ^ h := if_neg hcond
    have hc2 : c / 2 = 2 ^ h := by rw [hc, Nat.mul_div_right _ (by norm_num)]
    rw [hcardU, one_pow, mul_one, mul_one, hc2]
    refine ⟨by omega, by omega, ?_, le_rfl⟩
    rw [hc]; exact dvd_mul_right 2 (2 ^ h)

/-- Arithmetic core of one Euler-tour halving + bucketing step in `ϖ`. -/
private lemma euler_step_arithmetic (L0 K ℓ j : ℕ) (hK : 1 ≤ K) (hℓ : 3 ≤ ℓ)
    (hL0 : 100 * ℓ ^ 2 ≤ L0) (hj : j < ℓ) :
    let L : ℕ → ℝ := fun t => (Real.sqrt (L0 : ℝ) + 2 * (t : ℝ)) ^ 2
    L (j + 1) < 2 * (L0 : ℝ) ∧
    ∃ s : ℕ,
      (K : ℝ) * Real.sqrt (L j) ≤ (2 ^ s : ℝ) ∧
      (2 ^ s : ℝ) < 2 * (K : ℝ) * Real.sqrt (L j) ∧
      ∀ D : ℕ, (D : ℝ) ≤ (K : ℝ) * L j →
        (((2 ^ s + K - 1) / K * ((D + 2 ^ s - 1) / 2 ^ s) : ℕ) : ℝ) < L (j + 1) := by
  intro L
  have hL0_pos : (0 : ℝ) < (L0 : ℝ) := by
    have : 0 < L0 := by nlinarith
    exact_mod_cast this
  have hsqrtL0_ge : 10 * (ℓ : ℝ) ≤ Real.sqrt (L0 : ℝ) := by
    have h1 : (10 * (ℓ : ℝ)) ^ 2 ≤ (L0 : ℝ) := by
      have : (100 * ℓ ^ 2 : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast hL0
      nlinarith
    have h2 : 0 ≤ 10 * (ℓ : ℝ) := by positivity
    rw [← Real.sqrt_sq h2]
    exact Real.sqrt_le_sqrt h1
  have hL_lt : L (j + 1) < 2 * (L0 : ℝ) := by
    dsimp [L]
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ ℓ)
    have hsqrt_pos : 0 < Real.sqrt (L0 : ℝ) := Real.sqrt_pos.mpr hL0_pos
    have hbound : Real.sqrt (L0 : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) ≤ (6 / 5 : ℝ) * Real.sqrt (L0 : ℝ) := by
      linarith
    have hsq : (Real.sqrt (L0 : ℝ) + 2 * ((j + 1 : ℕ) : ℝ)) ^ 2 ≤
        ((6 / 5 : ℝ) * Real.sqrt (L0 : ℝ)) ^ 2 := by
      nlinarith
    have hsq2 : ((6 / 5 : ℝ) * Real.sqrt (L0 : ℝ)) ^ 2 = (36 / 25 : ℝ) * (L0 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hL0_pos)]; ring
    linarith
  have hsqrt_Lj : Real.sqrt (L j) = Real.sqrt (L0 : ℝ) + 2 * (j : ℝ) := by
    dsimp [L]
    exact Real.sqrt_sq (by positivity)
  have hsqrt_Lj_ge1 : (1 : ℝ) ≤ Real.sqrt (L j) := by
    rw [hsqrt_Lj]
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  let T : ℝ := (K : ℝ) * Real.sqrt (L j)
  have hT_ge1 : (1 : ℝ) ≤ T := by nlinarith
  let n : ℕ := Nat.ceil T
  have hn_ge1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := le_trans hT_ge1 (Nat.le_ceil T)
    exact_mod_cast this
  let s : ℕ := Nat.clog 2 n
  have hs_lo : T ≤ (2 ^ s : ℝ) := by
    have h1 : n ≤ 2 ^ s := Nat.le_pow_clog (by norm_num) n
    exact le_trans (Nat.le_ceil T) (by exact_mod_cast h1)
  have hs_hi : (2 ^ s : ℝ) < 2 * T := by
    by_cases hs0 : s = 0
    · rw [hs0, pow_zero]; linarith
    · have hs1 : 1 ≤ s := by omega
      have hlt : 2 ^ (s - 1) < n := Nat.pow_pred_clog_lt_self (by norm_num) (by
        by_contra hle
        have : n = 1 := by omega
        have : s = 0 := by simp [s, this]
        exact hs0 this)
      have hlt_real : (2 ^ (s - 1) : ℝ) < T := by
        have h1 : (2 ^ (s - 1) : ℕ) ≤ n - 1 := by omega
        have h2 : ((n - 1 : ℕ) : ℝ) < T := by
          have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ T)
          have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub hn_ge1
          linarith
        exact lt_of_le_of_lt (by exact_mod_cast h1) h2
      have hpow : (2 ^ s : ℝ) = 2 * (2 ^ (s - 1) : ℝ) := by
        have : s = (s - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      linarith
  refine ⟨hL_lt, s, hs_lo, by simpa [T, mul_assoc] using hs_hi, fun D hD => ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have h2s_nat_pos : 0 < 2 ^ s := by positivity
  have h2s_pos : (0 : ℝ) < (2 ^ s : ℝ) := by positivity
  have h1 : (((2 ^ s + K - 1) / K : ℕ) : ℝ) < (2 ^ s : ℝ) / (K : ℝ) + 1 := by
    have hnat : (2 ^ s + K - 1) / K * K ≤ 2 ^ s + K - 1 := Nat.div_mul_le_self _ _
    have hnat' : (2 ^ s + K - 1) / K * K < 2 ^ s + K := by omega
    have hr : (((2 ^ s + K - 1) / K : ℕ) : ℝ) * (K : ℝ) < (2 ^ s : ℝ) + (K : ℝ) := by
      exact_mod_cast hnat'
    apply sub_pos.mp
    have : (2 ^ s : ℝ) / (K : ℝ) + 1 - (((2 ^ s + K - 1) / K : ℕ) : ℝ) =
        ((2 ^ s : ℝ) + (K : ℝ) - (((2 ^ s + K - 1) / K : ℕ) : ℝ) * (K : ℝ)) / (K : ℝ) := by
      field_simp [hK_pos.ne']
    rw [this]
    exact div_pos (sub_pos.mpr hr) hK_pos
  have h2 : (((D + 2 ^ s - 1) / 2 ^ s : ℕ) : ℝ) < (K : ℝ) * L j / (2 ^ s : ℝ) + 1 := by
    have hnat : (D + 2 ^ s - 1) / 2 ^ s * 2 ^ s ≤ D + 2 ^ s - 1 := Nat.div_mul_le_self _ _
    have hnat' : (D + 2 ^ s - 1) / 2 ^ s * 2 ^ s < D + 2 ^ s := by omega
    have hr : (((D + 2 ^ s - 1) / 2 ^ s : ℕ) : ℝ) * (2 ^ s : ℝ) < (D : ℝ) + (2 ^ s : ℝ) := by
      exact_mod_cast hnat'
    have hr2 : (((D + 2 ^ s - 1) / 2 ^ s : ℕ) : ℝ) < (D : ℝ) / (2 ^ s : ℝ) + 1 := by
      apply sub_pos.mp
      have : (D : ℝ) / (2 ^ s : ℝ) + 1 - (((D + 2 ^ s - 1) / 2 ^ s : ℕ) : ℝ) =
          ((D : ℝ) + (2 ^ s : ℝ) - (((D + 2 ^ s - 1) / 2 ^ s : ℕ) : ℝ) * (2 ^ s : ℝ)) /
            (2 ^ s : ℝ) := by
        field_simp [h2s_pos.ne']
      rw [this]
      exact div_pos (sub_pos.mpr hr) h2s_pos
    have hdiv : (D : ℝ) / (2 ^ s : ℝ) ≤ (K : ℝ) * L j / (2 ^ s : ℝ) :=
      div_le_div_of_nonneg_right hD (le_of_lt h2s_pos)
    linarith
  have hprod :
      (((2 ^ s + K - 1) / K * ((D + 2 ^ s - 1) / 2 ^ s) : ℕ) : ℝ) <
      ((2 ^ s : ℝ) / (K : ℝ) + 1) * ((K : ℝ) * L j / (2 ^ s : ℝ) + 1) := by
    push_cast
    exact mul_lt_mul'' h1 h2 (by positivity) (by positivity)
  let x : ℝ := (2 ^ s : ℝ) / (K : ℝ)
  have hx_pos : 0 < x := div_pos h2s_pos hK_pos
  have hx_lo : Real.sqrt (L j) ≤ x := (le_div_iff₀ hK_pos).mpr (by linarith [hs_lo])
  have hx_hi : x < 2 * Real.sqrt (L j) := (div_lt_iff₀ hK_pos).mpr (by linarith [hs_hi])
  have hLj_div : (K : ℝ) * L j / (2 ^ s : ℝ) = L j / x := by
    dsimp [x]; field_simp [hK_pos.ne', h2s_pos.ne']
  have hLj_div_le : L j / x ≤ Real.sqrt (L j) := by
    rw [div_le_iff₀ hx_pos]
    have hsq : L j = Real.sqrt (L j) * Real.sqrt (L j) :=
      (Real.mul_self_sqrt (by dsimp [L]; positivity)).symm
    nlinarith
  have hexpand :
      ((2 ^ s : ℝ) / (K : ℝ) + 1) * ((K : ℝ) * L j / (2 ^ s : ℝ) + 1) =
        L j + x + L j / x + 1 := by
    rw [hLj_div]
    have : x * (L j / x) = L j := mul_div_cancel₀ _ hx_pos.ne'
    nlinarith
  have hLsucc : L (j + 1) = L j + 4 * Real.sqrt (L j) + 4 := by
    rw [hsqrt_Lj]; dsimp [L]; push_cast; ring
  linarith

/-- Bucketing `Fin (2 ^ s)` into `Fin K` via `mod K` has fiber size at most `(2 ^ s + K - 1) / K`. -/
private lemma mod_bucket_card_le (M K : ℕ) (hK : 1 ≤ K) (u : Fin K) :
    (Finset.univ.filter fun c : Fin M => c.1 % K = u.1).card ≤ (M + K - 1) / K := by
  have hKpos : 0 < K := by omega
  have hinj : (Finset.univ.filter fun c : Fin M => c.1 % K = u.1).card ≤
      (Finset.range ((M + K - 1) / K)).card := by
    refine Finset.card_le_card_of_injOn (fun c : Fin M => c.1 / K) ?_ ?_
    · intro c hc
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred] at hc
      simp only [Finset.coe_range, Set.mem_Iio]
      have hdiv : c.1 / K * K + u.1 = c.1 := by
        rw [← hc, mul_comm]; exact Nat.div_add_mod c.1 K
      have hlt : c.1 < M := c.2
      have hle : c.1 / K * K + K ≤ M + K - 1 := by omega
      have hlt2 : c.1 / K * K < (M + K - 1) / K * K + (M + K - 1) % K := by
        rw [mul_comm ((M + K - 1) / K), Nat.div_add_mod]
        omega
      by_contra hge
      push Not at hge
      have hmul : (M + K - 1) / K * K ≤ c.1 / K * K := Nat.mul_le_mul_right K hge
      have hmod : (M + K - 1) % K < K := Nat.mod_lt _ hKpos
      have h1 : (M + K - 1) / K * K + (M + K - 1) % K = M + K - 1 := by
        rw [mul_comm]; exact Nat.div_add_mod _ _
      omega
    · intro c₁ hc₁ c₂ hc₂ hdiv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred] at hc₁ hc₂
      dsimp only at hdiv
      ext
      have h1 := Nat.div_add_mod c₁.1 K
      have h2 := Nat.div_add_mod c₂.1 K
      rw [← h1, ← h2, hdiv, hc₁, hc₂]
  simpa using hinj

/-- Aligning coordinate `j₀ : Fin ℓ` for an injective placement `pos : Fin N ↪ I` into target
coordinate `bucket : Fin N → U` via a single `⟨e_{j₀}⟩`-fiber-preserving permutation. -/
private lemma build_align_perm {Fq : Type} [Field Fq] [Fintype Fq] {ℓ r c m N : ℕ}
    (j₀ : Fin ℓ)
    (pos : Fin N ↪ (Fin ℓ → (Fin r → Fq)) × Fin c × (Fin m → (Fin r → Fq)))
    (bucket : Fin N → (Fin r → Fq))
    (hcap : ∀ (a : { t : Fin ℓ // t ≠ j₀ } → (Fin r → Fq)) (u : Fin r → Fq),
      (Finset.univ.filter fun i : Fin N =>
        (fun t : { t : Fin ℓ // t ≠ j₀ } => (pos i).1 t.1) = a ∧ bucket i = u).card ≤
      c * Fintype.card (Fin r → Fq) ^ m) :
    let U := Fin r → Fq
    let I := (Fin ℓ → U) × Fin c × (Fin m → U)
    ∃ σ : Equiv.Perm I,
      (∀ (ι : I) (t : Fin ℓ), t ≠ j₀ → (σ ι).1 t = ι.1 t) ∧
      (∀ i : Fin N, (σ (pos i)).1 j₀ = bucket i) := by
  intro U I
  let drop : I → ({ t : Fin ℓ // t ≠ j₀ } → U) := fun ι t => ι.1 t.1
  have hfiber_exists : ∀ a : { t : Fin ℓ // t ≠ j₀ } → U,
      ∃ σa : Equiv.Perm { ι : I // drop ι = a },
        ∀ (i : Fin N) (hi : drop (pos i) = a), (σa ⟨pos i, hi⟩).1.1 j₀ = bucket i := by
    intro a
    let Fiber := { ι : I // drop ι = a }
    let R : Finset Fiber := Finset.univ.filter fun x => ∃ i : Fin N, pos i = x.1
    -- For each `u : U`, the target 0-fiber inside `Fiber` has size `c * |U|^m`
    have hslot_card : ∀ u : U,
        Fintype.card { x : Fiber // x.1.1 j₀ = u } = c * Fintype.card U ^ m := by
      intro u
      let mkU : Fin c × (Fin m → U) → { x : Fiber // x.1.1 j₀ = u } := fun ⟨γ, v⟩ =>
        ⟨⟨(fun t => if ht : t = j₀ then u else a ⟨t, ht⟩, γ, v), by
          funext t; simp [drop, t.2]⟩, by simp⟩
      let unU : { x : Fiber // x.1.1 j₀ = u } → Fin c × (Fin m → U) := fun x =>
        (x.1.1.2.1, x.1.1.2.2)
      have heq : Fintype.card { x : Fiber // x.1.1 j₀ = u } = Fintype.card (Fin c × (Fin m → U)) :=
        Fintype.card_congr ⟨unU, mkU,
          (by rintro ⟨⟨⟨w, γ, v⟩, hdrop⟩, hj⟩
              apply Subtype.ext; apply Subtype.ext; apply Prod.ext
              · funext t; by_cases ht : t = j₀
                · subst ht; simpa [mkU, unU] using hj.symm
                · have := congrFun hdrop ⟨t, ht⟩
                  simpa [mkU, unU, ht, drop] using this.symm
              · rfl),
          (by rintro ⟨γ, v⟩; rfl)⟩
      rw [heq, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]
    -- For each `u : U`, embed `{ x ∈ R | bucket (i_x) = u }` into `{ x : Fiber // x.1.1 j₀ = u }`
    let idxOf : { x : Fiber // x ∈ R } → Fin N := fun x =>
      Classical.choose (Finset.mem_filter.mp x.2).2
    have hidxOf_spec : ∀ x : { x : Fiber // x ∈ R }, pos (idxOf x) = x.1.1 := fun x =>
      Classical.choose_spec (Finset.mem_filter.mp x.2).2
    have hidxOf_inj : Function.Injective idxOf := by
      intro x₁ x₂ h
      have := congrArg pos h
      rw [hidxOf_spec x₁, hidxOf_spec x₂] at this
      exact Subtype.ext (Subtype.ext this)
    have hbucket_le : ∀ u : U,
        Fintype.card { x : { x : Fiber // x ∈ R } // bucket (idxOf x) = u } ≤
          Fintype.card { x : Fiber // x.1.1 j₀ = u } := by
      intro u
      rw [hslot_card u]
      have hcard_eq : Fintype.card { x : { x : Fiber // x ∈ R } // bucket (idxOf x) = u } ≤
          (Finset.univ.filter fun i : Fin N =>
            (fun t : { t : Fin ℓ // t ≠ j₀ } => (pos i).1 t.1) = a ∧ bucket i = u).card := by
        rw [← Finset.card_univ]
        refine Finset.card_le_card_of_injOn (fun x => idxOf x.1) ?_ ?_
        · intro x _
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred]
          refine ⟨?_, x.2⟩
          have hp := hidxOf_spec x.1
          change drop (pos (idxOf x.1)) = a
          rw [hp]
          exact x.1.1.2
        · intro x₁ _ x₂ _ h
          exact Subtype.ext (hidxOf_inj h)
      exact le_trans hcard_eq (hcap a u)
    have hembed : ∀ u : U, Nonempty ({ x : { x : Fiber // x ∈ R } // bucket (idxOf x) = u } ↪
        { x : Fiber // x.1.1 j₀ = u }) := fun u =>
      Function.Embedding.nonempty_of_card_le (hbucket_le u)
    let emb : ∀ u : U, { x : { x : Fiber // x ∈ R } // bucket (idxOf x) = u } ↪
        { x : Fiber // x.1.1 j₀ = u } := fun u => Classical.choice (hembed u)
    let f : { x : Fiber // x ∈ R } → Fiber := fun x => (emb (bucket (idxOf x)) ⟨x, rfl⟩).1
    have hfinj : Function.Injective f := by
      intro x₁ x₂ heq
      have hu : bucket (idxOf x₁) = bucket (idxOf x₂) := by
        have h1 := (emb (bucket (idxOf x₁)) ⟨x₁, rfl⟩).2
        have h2 := (emb (bucket (idxOf x₂)) ⟨x₂, rfl⟩).2
        dsimp only [f] at heq
        rw [← h1, heq, h2]
      have hsub : ∀ (u : U) (h1 : bucket (idxOf x₁) = u) (h2 : bucket (idxOf x₂) = u),
          (emb u ⟨x₁, h1⟩).1 = (emb u ⟨x₂, h2⟩).1 → x₁ = x₂ := by
        intro u h1 h2 h
        exact congrArg Subtype.val ((emb u).injective (Subtype.ext h))
      exact hsub (bucket (idxOf x₂)) hu rfl (by
        have : ∀ (u : U) (hu' : bucket (idxOf x₁) = u),
            (emb u ⟨x₁, hu'⟩).1 = (emb (bucket (idxOf x₁)) ⟨x₁, rfl⟩).1 := by
          intro u hu'; subst hu'; rfl
        rw [this (bucket (idxOf x₂)) hu]
        exact heq)
    rcases extend_inj_to_perm R f hfinj with ⟨σa, hσa⟩
    refine ⟨σa, fun i hi => ?_⟩
    have hmem : (⟨pos i, hi⟩ : Fiber) ∈ R := by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, rfl⟩
    rw [hσa ⟨pos i, hi⟩ hmem]
    have hidx : idxOf ⟨⟨pos i, hi⟩, hmem⟩ = i := pos.injective (hidxOf_spec ⟨⟨pos i, hi⟩, hmem⟩)
    have h2 := (emb (bucket (idxOf ⟨⟨pos i, hi⟩, hmem⟩)) ⟨⟨⟨pos i, hi⟩, hmem⟩, rfl⟩).2
    simpa [f, hidx] using h2
  let σfam : ∀ a : { t : Fin ℓ // t ≠ j₀ } → U, Equiv.Perm { ι : I // drop ι = a } :=
    fun a => Classical.choose (hfiber_exists a)
  have hσfam : ∀ a (i : Fin N) (hi : drop (pos i) = a),
      (σfam a ⟨pos i, hi⟩).1.1 j₀ = bucket i :=
    fun a => Classical.choose_spec (hfiber_exists a)
  refine ⟨stitchPerm drop σfam, fun ι t ht => ?_, fun i => ?_⟩
  · have := congrFun (stitchPerm_proj drop σfam ι) ⟨t, ht⟩
    exact this
  · exact hσfam (drop (pos i)) i rfl

private lemma foldl_perm_mul_inv {α : Type} (l : List (Equiv.Perm α)) (acc : Equiv.Perm α) :
    (l.foldr (fun x y => x⁻¹ * y) 1) * (l.foldl (fun a x => x * a) acc) = acc := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.foldl_cons]
    rw [mul_assoc, ih (x * acc), inv_mul_cancel_left]

/-- Single alignment step in the Euler-tour factorization `ϖ`: given current injective left/right
placements with per-`0`-fiber load `≤ L k`, produce `⟨e_{j₀}⟩`-fiber-preserving permutations `σL, σR`
aligning coordinate `j₀ = ⟨k, hk⟩` with new per-`0`-fiber load `≤ L (k + 1)`. -/
private lemma varpi_align_step {Fq : Type} [Field Fq] [Fintype Fq] {ℓ r c m N L0 : ℕ}
    (hℓ : 3 ≤ ℓ) (hL0 : 100 * ℓ ^ 2 ≤ L0)
    (h2L0 : c * Fintype.card (Fin r → Fq) ^ m = 2 * L0)
    (k : ℕ) (hk : k < ℓ)
    (posL posR : Fin N ↪ (Fin ℓ → (Fin r → Fq)) × Fin c × (Fin m → (Fin r → Fq)))
    (hloadL : ∀ u : Fin ℓ → (Fin r → Fq),
      ((Finset.univ.filter fun i : Fin N => (posL i).1 = u).card : ℝ) ≤
        (Real.sqrt (L0 : ℝ) + 2 * (k : ℝ)) ^ 2)
    (hloadR : ∀ u : Fin ℓ → (Fin r → Fq),
      ((Finset.univ.filter fun i : Fin N => (posR i).1 = u).card : ℝ) ≤
        (Real.sqrt (L0 : ℝ) + 2 * (k : ℝ)) ^ 2) :
    let U := Fin r → Fq
    let I := (Fin ℓ → U) × Fin c × (Fin m → U)
    let j₀ : Fin ℓ := ⟨k, hk⟩
    ∃ (σL σR : Equiv.Perm I),
      (∀ (ι : I) (t : Fin ℓ), t ≠ j₀ → (σL ι).1 t = ι.1 t) ∧
      (∀ (ι : I) (t : Fin ℓ), t ≠ j₀ → (σR ι).1 t = ι.1 t) ∧
      (∀ i : Fin N, (σL (posL i)).1 j₀ = (σR (posR i)).1 j₀) ∧
      (∀ u : Fin ℓ → U,
        ((Finset.univ.filter fun i : Fin N => (σL (posL i)).1 = u).card : ℝ) ≤
          (Real.sqrt (L0 : ℝ) + 2 * ((k + 1 : ℕ) : ℝ)) ^ 2 ∧
        ((Finset.univ.filter fun i : Fin N => (σR (posR i)).1 = u).card : ℝ) ≤
          (Real.sqrt (L0 : ℝ) + 2 * ((k + 1 : ℕ) : ℝ)) ^ 2) := by
  intro U I j₀
  set K : ℕ := Fintype.card U
  have hK_pos : 1 ≤ K := by
    have : Nonempty U := ⟨fun _ => 0⟩
    exact Fintype.card_pos
  let L : ℕ → ℝ := fun t => (Real.sqrt (L0 : ℝ) + 2 * (t : ℝ)) ^ 2
  let A := { t : Fin ℓ // t ≠ j₀ } → U
  let src : Fin N → A := fun i t => (posL i).1 t.1
  let dst : Fin N → A := fun i t => (posR i).1 t.1
  let D : ℕ := K * Nat.floor (L k)
  have hD_le : (D : ℝ) ≤ (K : ℝ) * L k := by
    push_cast [D]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by dsimp [L]; positivity)) (by positivity)
  have hdeg_bound : ∀ (f : Fin N → I),
      (∀ u : Fin ℓ → U, ((Finset.univ.filter fun i => (f i).1 = u).card : ℝ) ≤ L k) →
      ∀ a : A,
        (Finset.univ.filter fun i : Fin N =>
          (fun t : { t : Fin ℓ // t ≠ j₀ } => (f i).1 t.1) = a).card ≤ D := by
    intro f hf a
    have hpart :
        (Finset.univ.filter fun i : Fin N =>
          (fun t : { t : Fin ℓ // t ≠ j₀ } => (f i).1 t.1) = a).card =
        ∑ u : U,
          (Finset.univ.filter fun i : Fin N =>
            (f i).1 = fun t => if ht : t = j₀ then u else a ⟨t, ht⟩).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun i : Fin N => (f i).1 j₀) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ha, hu⟩
        funext t; by_cases ht : t = j₀
        · subst ht; simpa using hu
        · simp [ht, ← congrFun ha ⟨t, ht⟩]
      · intro heq
        refine ⟨funext fun t => by simp [heq, t.2], by simp [heq]⟩
    rw [hpart]
    calc
      ∑ u : U, (Finset.univ.filter fun i : Fin N =>
          (f i).1 = fun t => if ht : t = j₀ then u else a ⟨t, ht⟩).card
          ≤ ∑ _u : U, Nat.floor (L k) :=
        Finset.sum_le_sum fun u _ => Nat.le_floor (hf _)
      _ = K * Nat.floor (L k) := by simp [K]
  have hdegA : ∀ a : A, (Finset.univ.filter fun i => src i = a).card ≤ D :=
    fun a => by convert hdeg_bound posL hloadL a
  have hdegB : ∀ b : A, (Finset.univ.filter fun i => dst i = b).card ≤ D :=
    fun b => by convert hdeg_bound posR hloadR b
  rcases euler_step_arithmetic L0 K ℓ k hK_pos hℓ hL0 hk with
    ⟨hLk1_lt, s, _, _, hbucket_arith⟩
  rcases bipartite_euler_halving A A (Fin N) src dst D s
      (fun a => by convert hdegA a) (fun b => by convert hdegB b) with ⟨color, hcolor⟩
  let eUK : Fin K ≃ U := (Fintype.equivFin U).symm
  let bucket : Fin N → U := fun i => eUK ⟨(color i).1 % K, Nat.mod_lt _ (by omega)⟩
  have hbucket_deg : ∀ (a : A) (u : U),
      (Finset.univ.filter fun i => src i = a ∧ bucket i = u).card ≤
        (2 ^ s + K - 1) / K * ((D + 2 ^ s - 1) / 2 ^ s) ∧
      (Finset.univ.filter fun i => dst i = a ∧ bucket i = u).card ≤
        (2 ^ s + K - 1) / K * ((D + 2 ^ s - 1) / 2 ^ s) := by
    intro a u
    let uFin : Fin K := eUK.symm u
    have hbu_iff : ∀ i : Fin N, bucket i = u ↔ (color i).1 % K = uFin.1 := by
      intro i
      dsimp only [bucket, uFin]
      rw [← Equiv.eq_symm_apply]
      constructor
      · intro heq; exact congrArg Fin.val heq
      · intro heq; exact Fin.ext heq
    have hbound_side : ∀ (g : Fin N → A),
        (∀ c0 : Fin (2 ^ s), (Finset.univ.filter fun i => g i = a ∧ color i = c0).card ≤
          (D + 2 ^ s - 1) / 2 ^ s) →
        (Finset.univ.filter fun i => g i = a ∧ bucket i = u).card ≤
          (2 ^ s + K - 1) / K * ((D + 2 ^ s - 1) / 2 ^ s) := by
      intro g hg
      have hpart :
          (Finset.univ.filter fun i => g i = a ∧ bucket i = u).card =
          ∑ c0 ∈ Finset.univ.filter (fun c0 : Fin (2 ^ s) => c0.1 % K = uFin.1),
            (Finset.univ.filter fun i => g i = a ∧ color i = c0).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := color)
          (t := Finset.univ.filter fun c0 : Fin (2 ^ s) => c0.1 % K = uFin.1)]
        · refine Finset.sum_congr rfl fun c0 hc0 => ?_
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc0 ⊢
          constructor
          · rintro ⟨⟨hga, _⟩, hci⟩; exact ⟨hga, hci⟩
          · rintro ⟨hga, hci⟩; exact ⟨⟨hga, (hbu_iff i).mpr (by rw [hci]; exact hc0)⟩, hci⟩
        · intro i hi
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred] at hi ⊢
          exact (hbu_iff i).mp hi.2
      rw [hpart]
      calc
        ∑ c0 ∈ Finset.univ.filter (fun c0 : Fin (2 ^ s) => c0.1 % K = uFin.1),
            (Finset.univ.filter fun i => g i = a ∧ color i = c0).card
            ≤ ∑ _c0 ∈ Finset.univ.filter (fun c0 : Fin (2 ^ s) => c0.1 % K = uFin.1),
                (D + 2 ^ s - 1) / 2 ^ s :=
          Finset.sum_le_sum fun c0 _ => hg c0
        _ = (Finset.univ.filter fun c0 : Fin (2 ^ s) => c0.1 % K = uFin.1).card *
              ((D + 2 ^ s - 1) / 2 ^ s) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 ^ s + K - 1) / K * ((D + 2 ^ s - 1) / 2 ^ s) :=
          Nat.mul_le_mul_right _ (mod_bucket_card_le (2 ^ s) K hK_pos uFin)
    exact ⟨hbound_side src (fun c0 => by convert (hcolor c0).1 a),
      hbound_side dst (fun c0 => by convert (hcolor c0).2 a)⟩
  have hbucket_lt_L :
      (((2 ^ s + K - 1) / K * ((D + 2 ^ s - 1) / 2 ^ s) : ℕ) : ℝ) < L (k + 1) :=
    hbucket_arith D hD_le
  have hbucket_le_cap :
      (2 ^ s + K - 1) / K * ((D + 2 ^ s - 1) / 2 ^ s) ≤ c * K ^ m := by
    have hreal : (((2 ^ s + K - 1) / K * ((D + 2 ^ s - 1) / 2 ^ s) : ℕ) : ℝ) <
        ((2 * L0 : ℕ) : ℝ) := by
      have : ((2 * L0 : ℕ) : ℝ) = 2 * (L0 : ℝ) := by push_cast; ring
      rw [this]; exact lt_trans hbucket_lt_L hLk1_lt
    have hnat : (2 ^ s + K - 1) / K * ((D + 2 ^ s - 1) / 2 ^ s) < 2 * L0 := by
      exact_mod_cast hreal
    omega
  rcases build_align_perm j₀ posL bucket
    (fun a u => le_trans (hbucket_deg a u).1 hbucket_le_cap) with ⟨σL, hσL_fib, hσL_al⟩
  rcases build_align_perm j₀ posR bucket
    (fun a u => le_trans (hbucket_deg a u).2 hbucket_le_cap) with ⟨σR, hσR_fib, hσR_al⟩
  refine ⟨σL, σR, hσL_fib, hσR_fib, fun i => (hσL_al i).trans (hσR_al i).symm, fun u => ?_⟩
  let a : A := fun t => u t.1
  have hL_eq : (Finset.univ.filter fun i : Fin N => (σL (posL i)).1 = u).card =
      (Finset.univ.filter fun i : Fin N => src i = a ∧ bucket i = u j₀).card := by
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro heq
      refine ⟨funext fun t => ?_, ?_⟩
      · have := congrFun heq t.1; rw [hσL_fib _ t.1 t.2] at this; exact this
      · have := congrFun heq j₀; rw [← this]; exact (hσL_al i).symm
    · rintro ⟨hsa, hbu⟩
      funext t
      by_cases ht : t = j₀
      · subst ht; rw [← hbu]; exact hσL_al i
      · rw [hσL_fib _ t ht]; exact congrFun hsa ⟨t, ht⟩
  have hR_eq : (Finset.univ.filter fun i : Fin N => (σR (posR i)).1 = u).card =
      (Finset.univ.filter fun i : Fin N => dst i = a ∧ bucket i = u j₀).card := by
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro heq
      refine ⟨funext fun t => ?_, ?_⟩
      · have := congrFun heq t.1; rw [hσR_fib _ t.1 t.2] at this; exact this
      · have := congrFun heq j₀; rw [← this]; exact (hσR_al i).symm
    · rintro ⟨hsa, hbu⟩
      funext t
      by_cases ht : t = j₀
      · subst ht; rw [← hbu]; exact hσR_al i
      · rw [hσR_fib _ t ht]; exact congrFun hsa ⟨t, ht⟩
  rw [hL_eq, hR_eq]
  exact ⟨le_trans (by exact_mod_cast (hbucket_deg a (u j₀)).1) (le_of_lt hbucket_lt_L),
    le_trans (by exact_mod_cast (hbucket_deg a (u j₀)).2) (le_of_lt hbucket_lt_L)⟩

/-- Part (1b): Address space `I_h` size bounds, canonical first-half embedding, and
`2*ℓ + 1`-factor Euler-tour decomposition `ϖ`. -/
private lemma address_space_and_factorization
    (Fq : Type) [Field Fq] [Fintype Fq] (hq : 1000 ≤ Fintype.card Fq)
    (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    let q : ℕ := Fintype.card Fq
    let dStar : ℕ := 50000
    let m : ℕ := 6 * dStar
    let r0 : ℕ → ℕ := fun h => Nat.log q (2 ^ h) / (ℓ + m)
    let r : ℕ → ℕ := fun h => if 100 * ℓ ^ 2 ≤ q ^ (m * r0 h) then r0 h else 0
    let U : ℕ → Type := fun h => Fin (r h) → Fq
    let c : ℕ → ℕ := fun h =>
      if 100 * ℓ ^ 2 ≤ q ^ (m * r0 h) then
        2 * ((2 ^ h + Fintype.card (U h) ^ (ℓ + m) - 1) / Fintype.card (U h) ^ (ℓ + m))
      else 2 * 2 ^ h
    let I : ℕ → Type := fun h => (Fin ℓ → U h) × Fin (c h) × (Fin m → U h)
    let sameFiber : ∀ (h : ℕ), Submodule Fq (Fin ℓ → Fq) → I h → I h → Prop :=
      fun h V ι ι' => ∀ t : Fin (r h), (fun j => ι'.1 j t - ι.1 j t) ∈ V
    ∀ (h : ℕ),
      2 * 2 ^ h ≤ Fintype.card (I h) ∧
      Fintype.card (I h) < 4 * 2 ^ h ∧
      (∃ ι₀ : Fin (2 ^ h) ↪ I h, ∀ i : Fin (2 ^ h), (ι₀ i).2.1.1 < c h / 2) ∧
      (∀ (ι₀ : Fin (2 ^ h) ↪ I h), (∀ i : Fin (2 ^ h), (ι₀ i).2.1.1 < c h / 2) →
        ∀ (π : Equiv.Perm (Fin (2 ^ h))),
          ∃ (lam lam' : Fin ℓ → Equiv.Perm (I h)) (kap : Equiv.Perm (I h)),
            (∀ (j : Fin ℓ) (ι : I h),
              sameFiber h (Submodule.span Fq {Pi.single j (1 : Fq)}) ι (lam j ι) ∧
              sameFiber h (Submodule.span Fq {Pi.single j (1 : Fq)}) ι (lam' j ι)) ∧
            (∀ ι : I h, sameFiber h ⊥ ι (kap ι)) ∧
            let leftProd : Equiv.Perm (I h) :=
              (List.finRange ℓ).foldl (fun acc j => lam j * acc) 1
            let rightProd : Equiv.Perm (I h) :=
              (List.finRange ℓ).foldr (fun j acc => lam' j * acc) 1
            ∀ i : Fin (2 ^ h), (rightProd * kap * leftProd) (ι₀ i) = ι₀ (π i)) := by
  intro q dStar m r0 r U c I sameFiber h
  have hcardU : Fintype.card (U h) = q ^ r h := by
    simp [U, q]
  have hcardI : Fintype.card (I h) = c h * Fintype.card (U h) ^ (ℓ + m) := by
    simp only [I, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_add]
    ring
  have hbounds := addr_size_bounds q ℓ dStar h hq
  have hch_eq : c h =
      if 100 * ℓ ^ 2 ≤ q ^ (m * r0 h) then
        2 * ((2 ^ h + (q ^ r h) ^ (ℓ + m) - 1) / (q ^ r h) ^ (ℓ + m))
      else 2 * 2 ^ h := by
    simp only [c, hcardU]
  have hge : 2 * 2 ^ h ≤ Fintype.card (I h) := by
    rw [hcardI, hcardU, hch_eq]; exact hbounds.1
  have hlt : Fintype.card (I h) < 4 * 2 ^ h := by
    rw [hcardI, hcardU, hch_eq]; exact hbounds.2.1
  have hdvd2 : 2 ∣ c h := by rw [hch_eq]; exact hbounds.2.2.1
  have hhalf_ge : 2 ^ h ≤ (c h / 2) * Fintype.card (U h) ^ (ℓ + m) := by
    rw [hcardU, hch_eq]; exact hbounds.2.2.2
  refine ⟨hge, hlt, ?_, ?_⟩
  · -- Existence of embedding into first half of `Fin (c h)`
    let Half := (Fin ℓ → U h) × Fin (c h / 2) × (Fin m → U h)
    have hHalf_card : Fintype.card (Fin (2 ^ h)) ≤ Fintype.card Half := by
      simp only [Half, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      have : Fintype.card (U h) ^ ℓ * (c h / 2 * Fintype.card (U h) ^ m) =
          (c h / 2) * (Fintype.card (U h) ^ ℓ * Fintype.card (U h) ^ m) := by ring
      rw [this]
      simpa [pow_add] using hhalf_ge
    let eHalf : Fin (2 ^ h) ↪ Half :=
      Classical.choice (Function.Embedding.nonempty_of_card_le hHalf_card)
    let incHalf : Half ↪ I h :=
      ⟨fun x => (x.1, ⟨x.2.1.1, by have := x.2.1.2; omega⟩, x.2.2), fun x₁ x₂ heq => by
        rcases x₁ with ⟨u1, γ1, v1⟩; rcases x₂ with ⟨u2, γ2, v2⟩
        have hu : u1 = u2 := congrArg Prod.fst heq
        have hγ : γ1 = γ2 := Fin.ext (congrArg (fun p => p.2.1.1) heq)
        have hv : v1 = v2 := congrArg (fun p => p.2.2) heq
        exact Prod.ext hu (Prod.ext hγ hv)⟩
    refine ⟨eHalf.trans incHalf, fun i => (eHalf i).2.1.2⟩
  · -- Euler-tour factorization `ϖ`
    intro ι₀ hι₀ π
    by_cases hcond : 100 * ℓ ^ 2 ≤ q ^ (m * r0 h)
    · -- Non-trivial case `r h = r0 h`
      have hr : r h = r0 h := if_pos hcond
      set K : ℕ := Fintype.card (U h)
      set L0 : ℕ := (c h / 2) * K ^ m
      have hc2_ge1 : 1 ≤ c h / 2 := by
        have : 2 * 2 ^ h ≤ c h * K ^ (ℓ + m) := by rw [← hcardI]; exact hge
        have : 0 < c h := by
          by_contra hc0; push Not at hc0
          have hc0' : c h = 0 := by omega
          rw [hc0', zero_mul] at this
          have : 0 < 2 ^ h := by positivity
          omega
        rcases hdvd2 with ⟨t, ht⟩; omega
      have hL0_ge : 100 * ℓ ^ 2 ≤ L0 := by
        have hKm : K ^ m = q ^ (m * r0 h) := by
          rw [hcardU, hr, ← pow_mul, mul_comm]
        calc
          100 * ℓ ^ 2 ≤ q ^ (m * r0 h) := hcond
          _ = 1 * K ^ m := by rw [one_mul, hKm]
          _ ≤ (c h / 2) * K ^ m := Nat.mul_le_mul_right _ hc2_ge1
      have h2L0 : c h * K ^ m = 2 * L0 := by
        rcases hdvd2 with ⟨t, ht⟩
        dsimp [L0]; rw [ht, Nat.mul_div_right _ (by norm_num)]; ring
      let L : ℕ → ℝ := fun t => (Real.sqrt (L0 : ℝ) + 2 * (t : ℝ)) ^ 2
      have hstep_ind : ∀ (k : ℕ), k ≤ ℓ →
          ∃ (lamk muk : Fin ℓ → Equiv.Perm (I h)),
            (∀ (j : Fin ℓ) (ι : I h),
              sameFiber h (Submodule.span Fq {Pi.single j (1 : Fq)}) ι (lamk j ι) ∧
              sameFiber h (Submodule.span Fq {Pi.single j (1 : Fq)}) ι (muk j ι)) ∧
            let lp : Equiv.Perm (I h) :=
              ((List.finRange ℓ).take k).foldl (fun acc j => lamk j * acc) 1
            let rp : Equiv.Perm (I h) :=
              ((List.finRange ℓ).take k).foldl (fun acc j => muk j * acc) 1
            (∀ (i : Fin (2 ^ h)) (t : Fin ℓ), t.1 < k →
              (lp (ι₀ i)).1 t = (rp (ι₀ (π i))).1 t) ∧
            (∀ u : Fin ℓ → U h,
              ((Finset.univ.filter fun i : Fin (2 ^ h) => (lp (ι₀ i)).1 = u).card : ℝ) ≤ L k ∧
              ((Finset.univ.filter fun i : Fin (2 ^ h) => (rp (ι₀ (π i))).1 = u).card : ℝ) ≤ L k) := by
        intro k
        induction k with
        | zero =>
          intro _
          refine ⟨fun _ => 1, fun _ => 1, ?_, ?_, ?_⟩
          · intro j ι
            dsimp only [sameFiber]
            rw [sameFiber_span_single_iff]
            exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
          · intro _ _ ht; omega
          · intro u
            have hL0eq : L 0 = (L0 : ℝ) := by
              dsimp [L]; simp [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ L0)]
            rw [hL0eq]
            have hbound : ∀ f : Fin (2 ^ h) ↪ I h, (∀ i, (f i).2.1.1 < c h / 2) →
                (Finset.univ.filter fun i : Fin (2 ^ h) => (f i).1 = u).card ≤ L0 := by
              intro f hf
              have hcard_target : Fintype.card (Fin (c h / 2) × (Fin m → U h)) = L0 := by
                simp [L0, K]
              rw [← hcard_target, ← Finset.card_univ]
              refine Finset.card_le_card_of_injOn
                (fun i => (⟨(f i).2.1.1, hf i⟩, (f i).2.2))
                (fun _ _ => Finset.mem_univ _) ?_
              intro i₁ hi₁ i₂ hi₂ heq
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred] at hi₁ hi₂
              simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
              apply f.injective
              apply Prod.ext
              · exact hi₁.trans hi₂.symm
              · exact Prod.ext (Fin.ext heq.1) heq.2
            exact ⟨by exact_mod_cast hbound ι₀ hι₀,
              by exact_mod_cast hbound (π.toEmbedding.trans ι₀) (fun i => hι₀ (π i))⟩
        | succ k ih =>
          intro hk
          have hklt : k < ℓ := by omega
          rcases ih (by omega) with ⟨lamk, muk, hfibk, halignk, hloadk⟩
          let j₀ : Fin ℓ := ⟨k, hklt⟩
          let lp_prev : Equiv.Perm (I h) :=
            ((List.finRange ℓ).take k).foldl (fun acc j => lamk j * acc) 1
          let rp_prev : Equiv.Perm (I h) :=
            ((List.finRange ℓ).take k).foldl (fun acc j => muk j * acc) 1
          let posL : Fin (2 ^ h) ↪ I h := ι₀.trans lp_prev.toEmbedding
          let posR : Fin (2 ^ h) ↪ I h := (π.toEmbedding.trans ι₀).trans rp_prev.toEmbedding
          rcases varpi_align_step hℓ hL0_ge h2L0 k hklt posL posR
            (fun u => (hloadk u).1) (fun u => (hloadk u).2) with
            ⟨σL, σR, hσL_fib, hσR_fib, hσ_eq, hσ_load⟩
          let lam_next : Fin ℓ → Equiv.Perm (I h) := Function.update lamk j₀ σL
          let mu_next : Fin ℓ → Equiv.Perm (I h) := Function.update muk j₀ σR
          have htake_succ : (List.finRange ℓ).take (k + 1) =
              (List.finRange ℓ).take k ++ [j₀] := by
            rw [List.take_succ_eq_append_getElem (by simp [hklt])]
            congr 2; ext; simp [j₀]
          have hfold_prev : ∀ (f g : Fin ℓ → Equiv.Perm (I h)),
              (∀ j : Fin ℓ, j.1 < k → f j = g j) →
              ((List.finRange ℓ).take k).foldl (fun acc j => f j * acc) 1 =
              ((List.finRange ℓ).take k).foldl (fun acc j => g j * acc) 1 := by
            intro f g hfg
            have hmem : ∀ j ∈ (List.finRange ℓ).take k, f j = g j := by
              intro j hj
              rcases List.mem_iff_getElem.mp hj with ⟨idx, hidx_lt, hidx_eq⟩
              have hlen : ((List.finRange ℓ).take k).length = k := by
                rw [List.length_take, List.length_finRange]; omega
              have hval : j.1 = idx := by
                rw [← hidx_eq]; simp [List.getElem_take, List.getElem_finRange]
              exact hfg j (by omega)
            generalize (List.finRange ℓ).take k = Llist at hmem ⊢
            suffices ∀ (acc : Equiv.Perm (I h)),
                Llist.foldl (fun a j => f j * a) acc = Llist.foldl (fun a j => g j * a) acc from
              this 1
            induction Llist with
            | nil => intro acc; rfl
            | cons x xs ihL =>
              intro acc
              simp only [List.foldl_cons]
              rw [hmem x (List.mem_cons_self ..)]
              exact ihL (fun j hj => hmem j (List.mem_cons_of_mem x hj)) _
          have hlp_next :
              ((List.finRange ℓ).take (k + 1)).foldl (fun acc j => lam_next j * acc) 1 =
              σL * lp_prev := by
            rw [htake_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            have heq : ((List.finRange ℓ).take k).foldl (fun acc j => lam_next j * acc) 1 =
                lp_prev := hfold_prev lam_next lamk fun j hj =>
              Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp [j₀] at this; omega) _ _
            rw [heq]; simp [lam_next]
          have hrp_next :
              ((List.finRange ℓ).take (k + 1)).foldl (fun acc j => mu_next j * acc) 1 =
              σR * rp_prev := by
            rw [htake_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            have heq : ((List.finRange ℓ).take k).foldl (fun acc j => mu_next j * acc) 1 =
                rp_prev := hfold_prev mu_next muk fun j hj =>
              Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp [j₀] at this; omega) _ _
            rw [heq]; simp [mu_next]
          refine ⟨lam_next, mu_next, ?_, ?_, ?_⟩
          · intro j ι
            by_cases hj : j = j₀
            · subst hj
              simp only [lam_next, mu_next, Function.update_self, sameFiber]
              rw [sameFiber_span_single_iff, sameFiber_span_single_iff]
              exact ⟨hσL_fib ι, hσR_fib ι⟩
            · simp only [lam_next, mu_next, Function.update_of_ne hj]
              exact hfibk j ι
          · intro i t ht
            rw [hlp_next, hrp_next, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
            by_cases hteq : t = j₀
            · subst hteq; exact hσ_eq i
            · have htlt : t.1 < k := by
                have : t.1 ≠ k := fun h => hteq (Fin.ext h)
                omega
              rw [hσL_fib _ t hteq, hσR_fib _ t hteq]
              exact halignk i t htlt
          · intro u
            rw [hlp_next, hrp_next]
            have h1 := (hσ_load u).1
            have h2 := (hσ_load u).2
            constructor
            · convert h1 using 2
              congr 1
            · convert h2 using 2
              congr 1
      rcases hstep_ind ℓ le_rfl with ⟨lam, mu, hfib, halign, _⟩
      have htake_all : (List.finRange ℓ).take ℓ = List.finRange ℓ := by
        rw [List.take_of_length_le]; simp
      rw [htake_all] at halign
      let leftProd : Equiv.Perm (I h) := (List.finRange ℓ).foldl (fun acc j => lam j * acc) 1
      let muProd : Equiv.Perm (I h) := (List.finRange ℓ).foldl (fun acc j => mu j * acc) 1
      let lam' : Fin ℓ → Equiv.Perm (I h) := fun j => (mu j)⁻¹
      have hkap_fiber : ∀ u : Fin ℓ → U h,
          ∃ σu : Equiv.Perm { ι : I h // ι.1 = u },
            ∀ (i : Fin (2 ^ h)) (hi : (leftProd (ι₀ i)).1 = u),
              (σu ⟨leftProd (ι₀ i), hi⟩).1 = muProd (ι₀ (π i)) := by
        intro u
        let Fiber := { ι : I h // ι.1 = u }
        let S : Finset Fiber := Finset.univ.filter fun x => ∃ i : Fin (2 ^ h), leftProd (ι₀ i) = x.1
        let idxOf : { x : Fiber // x ∈ S } → Fin (2 ^ h) := fun x =>
          Classical.choose (Finset.mem_filter.mp x.2).2
        have hidxSpec : ∀ x : { x : Fiber // x ∈ S }, leftProd (ι₀ (idxOf x)) = x.1.1 := fun x =>
          Classical.choose_spec (Finset.mem_filter.mp x.2).2
        have hposL_inj : Function.Injective (fun i => leftProd (ι₀ i)) :=
          leftProd.injective.comp ι₀.injective
        have hposR_inj : Function.Injective (fun i => muProd (ι₀ (π i))) :=
          muProd.injective.comp (ι₀.injective.comp π.injective)
        let f : { x : Fiber // x ∈ S } → Fiber := fun x =>
          ⟨muProd (ι₀ (π (idxOf x))), by
            funext t
            have ha := halign (idxOf x) t t.2
            have hp := hidxSpec x
            rw [← ha, hp]; exact congrFun x.1.2 t⟩
        have hfinj : Function.Injective f := by
          intro x₁ x₂ heq
          have hi : idxOf x₁ = idxOf x₂ := hposR_inj (congrArg Subtype.val heq)
          have h1 := hidxSpec x₁
          have h2 := hidxSpec x₂
          rw [hi] at h1
          exact Subtype.ext (Subtype.ext (h1.symm.trans h2))
        rcases extend_inj_to_perm S f hfinj with ⟨σu, hσu⟩
        refine ⟨σu, fun i hi => ?_⟩
        have hmem : (⟨leftProd (ι₀ i), hi⟩ : Fiber) ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨i, rfl⟩
        rw [hσu ⟨leftProd (ι₀ i), hi⟩ hmem]
        have hi' : idxOf ⟨⟨leftProd (ι₀ i), hi⟩, hmem⟩ = i :=
          hposL_inj (hidxSpec ⟨⟨leftProd (ι₀ i), hi⟩, hmem⟩)
        simp [f, hi']
      let kapFam : ∀ u : Fin ℓ → U h, Equiv.Perm { ι : I h // ι.1 = u } :=
        fun u => Classical.choose (hkap_fiber u)
      have hkapFam : ∀ u (i : Fin (2 ^ h)) (hi : (leftProd (ι₀ i)).1 = u),
          (kapFam u ⟨leftProd (ι₀ i), hi⟩).1 = muProd (ι₀ (π i)) :=
        fun u => Classical.choose_spec (hkap_fiber u)
      let kap : Equiv.Perm (I h) := stitchPerm Prod.fst kapFam
      refine ⟨lam, lam', kap, ?_, ?_, ?_⟩
      · intro j ι
        refine ⟨(hfib j ι).1, ?_⟩
        dsimp only [sameFiber]
        rw [sameFiber_span_single_iff]
        intro t ht
        have hmu := (sameFiber_span_single_iff j _ _).mp (hfib j (lam' j ι)).2 t ht
        have : mu j (lam' j ι) = ι := by
          change (mu j) ((mu j).symm ι) = ι
          exact Equiv.apply_symm_apply (mu j) ι
        rw [this] at hmu
        exact hmu.symm
      · intro ι
        dsimp only [sameFiber]
        rw [sameFiber_bot_iff]
        exact stitchPerm_proj Prod.fst kapFam ι
      · intro _leftProd _rightProd i
        have hkap_i : kap (leftProd (ι₀ i)) = muProd (ι₀ (π i)) :=
          hkapFam (leftProd (ι₀ i)).1 i rfl
        have hcancel :
            ((List.finRange ℓ).foldr (fun j acc => lam' j * acc) 1) * muProd = 1 := by
          have := foldl_perm_mul_inv ((List.finRange ℓ).map mu) 1
          simpa [muProd, lam', List.foldr_map, List.foldl_map] using this
        calc
          (((List.finRange ℓ).foldr (fun j acc => lam' j * acc) 1) * kap * leftProd) (ι₀ i)
              = ((List.finRange ℓ).foldr (fun j acc => lam' j * acc) 1) (kap (leftProd (ι₀ i))) := by
                simp [Equiv.Perm.mul_apply]
          _ = (((List.finRange ℓ).foldr (fun j acc => lam' j * acc) 1) * muProd) (ι₀ (π i)) := by
                rw [hkap_i, Equiv.Perm.mul_apply]
          _ = ι₀ (π i) := by rw [hcancel]; simp
    · -- Trivial case `r h = 0`: `U h` is subsingleton, extend `π` into `kap`
      have hr : r h = 0 := if_neg hcond
      let S : Finset (I h) := Finset.univ.image ι₀
      let idxOf : { x : I h // x ∈ S } → Fin (2 ^ h) := fun x =>
        Classical.choose (Finset.mem_image.mp x.2)
      have hidxSpec : ∀ x : { x : I h // x ∈ S }, ι₀ (idxOf x) = x.1 := fun x =>
        (Classical.choose_spec (Finset.mem_image.mp x.2)).2
      let f : { x : I h // x ∈ S } → I h := fun x => ι₀ (π (idxOf x))
      have hfinj : Function.Injective f := by
        intro x₁ x₂ heq
        have hi : idxOf x₁ = idxOf x₂ := π.injective (ι₀.injective heq)
        exact Subtype.ext ((hidxSpec x₁).symm.trans (by rw [hi]; exact hidxSpec x₂))
      rcases extend_inj_to_perm S f hfinj with ⟨kap, hkap⟩
      refine ⟨fun _ => 1, fun _ => 1, kap, ?_, ?_, ?_⟩
      · intro j ι
        refine ⟨fun t => ?_, fun t => ?_⟩ <;> (exfalso; have := t.2; omega)
      · intro ι t
        exfalso; have := t.2; omega
      · intro leftProd rightProd i
        have hL1 : leftProd = 1 := by
          dsimp only [leftProd]
          generalize List.finRange ℓ = L
          induction L with
          | nil => rfl
          | cons _ xs ih => simp
        have hR1 : rightProd = 1 := by
          dsimp only [rightProd]
          generalize List.finRange ℓ = L
          induction L with
          | nil => rfl
          | cons _ xs ih => simp
        rw [hL1, hR1, one_mul, mul_one]
        have hmem : ι₀ i ∈ S := Finset.mem_image_of_mem ι₀ (Finset.mem_univ i)
        rw [hkap (ι₀ i) hmem]
        have hi : idxOf ⟨ι₀ i, hmem⟩ = i := ι₀.injective (hidxSpec ⟨ι₀ i, hmem⟩)
        simp [f, hi]

end AddressFactorization

/-! ## Section 3: Part (2) — Combinatorial balanced-naming coupling and small-support matching -/

section BalancedCoupling

/-- Count of elements in `Fin n` congruent to `y` modulo `K`. -/
private lemma card_fin_mod_eq (n K : ℕ) (hK : 1 ≤ K) (y : Fin K) :
    (Finset.univ.filter fun i : Fin n => i.1 % K = y.1).card =
      n / K + if y.1 < n % K then 1 else 0 := by
  have hKpos : 0 < K := by omega
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (Finset.univ.filter fun i : Fin (n + 1) => i.1 % K = y.1).card =
        (Finset.univ.filter fun i : Fin n => i.1 % K = y.1).card +
        if n % K = y.1 then 1 else 0 := by
      have h1 : (Finset.univ : Finset (Fin (n + 1))) =
          insert (Fin.last n) (Finset.univ.map Fin.castSuccEmb) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
          true_and, true_iff]
        exact Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
      have hnotmem : Fin.last n ∉ Finset.univ.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Finset.mem_univ, Fin.castSuccEmb_apply, true_and, not_exists]
        intro j hj; have := congrArg Fin.val hj; simp at this; omega
      rw [h1, Finset.filter_insert, Fin.val_last]
      by_cases hlast : n % K = y.1
      · rw [if_pos hlast, if_pos hlast, Finset.card_insert_of_notMem (fun h => hnotmem (Finset.mem_filter.mp h).1)]
        congr 1
        rw [Finset.filter_map, Finset.card_map]
        rfl
      · rw [if_neg hlast, if_neg hlast, add_zero, Finset.filter_map, Finset.card_map]
        rfl
    rw [hsplit, ih]
    by_cases hwrap : n % K + 1 = K
    · have hmul_succ : K * (n / K + 1) = n + 1 := by
        have := Nat.div_add_mod n K
        rw [mul_add, mul_one]; omega
      have hdiv : (n + 1) / K = n / K + 1 := by
        rw [← hmul_succ, Nat.mul_div_right _ hKpos]
      have hmod : (n + 1) % K = 0 := by
        rw [← hmul_succ, Nat.mul_mod_right]
      rw [hdiv, hmod]
      have hy := y.2
      split_ifs <;> omega
    · have hlt : n % K + 1 < K := by have := Nat.mod_lt n hKpos; omega
      have hdiv : (n + 1) / K = n / K := by
        have := Nat.div_add_mod n K
        have h1 : n + 1 = K * (n / K) + (n % K + 1) := by omega
        rw [h1, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hlt, add_zero]
      have hmod : (n + 1) % K = n % K + 1 := by
        have := Nat.div_add_mod n K
        have h1 : n + 1 = K * (n / K) + (n % K + 1) := by omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hdiv, hmod]
      split_ifs <;> omega

/-- Rebalancing any map `g : S → Fin K` on a finite type of cardinality `K * T` into a perfectly
balanced map by modifying at most `∑ y, (|{g = y}| - T)` elements. -/
private lemma slice_rebalance {S : Type} [Fintype S] (K T : ℕ)
    (hcard : Fintype.card S = K * T) (g : S → Fin K) :
    ∃ g' : S → Fin K,
      (∀ y : Fin K, (Finset.univ.filter fun ι => g' ι = y).card = T) ∧
      (Finset.univ.filter fun ι => g' ι ≠ g ι).card ≤
        ∑ y : Fin K, ((Finset.univ.filter fun ι => g ι = y).card - T) := by
  let excess : (S → Fin K) → ℕ := fun h =>
    ∑ y : Fin K, ((Finset.univ.filter fun ι => h ι = y).card - T)
  suffices ∀ (D : ℕ) (h : S → Fin K), excess h = D →
      ∃ g' : S → Fin K,
        (∀ y : Fin K, (Finset.univ.filter fun ι => g' ι = y).card = T) ∧
        (Finset.univ.filter fun ι => g' ι ≠ h ι).card ≤ D from
    this (excess g) g rfl
  intro D
  induction D with
  | zero =>
    intro h hD
    have hle : ∀ y : Fin K, (Finset.univ.filter fun ι => h ι = y).card ≤ T := by
      intro y
      have h0 : (Finset.univ.filter fun ι => h ι = y).card - T = 0 :=
        Finset.sum_eq_zero_iff.mp hD y (Finset.mem_univ y)
      omega
    have hsum : ∑ y : Fin K, (Finset.univ.filter fun ι => h ι = y).card = ∑ _y : Fin K, T := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := h) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _), Finset.card_univ, hcard, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have heq : ∀ y : Fin K, (Finset.univ.filter fun ι => h ι = y).card = T := by
      intro y
      by_contra hne
      have hlt : (Finset.univ.filter fun ι => h ι = y).card < T := by
        have := hle y; omega
      have hstrict : ∑ z : Fin K, (Finset.univ.filter fun ι => h ι = z).card < ∑ _z : Fin K, T :=
        Finset.sum_lt_sum (fun z _ => hle z) ⟨y, Finset.mem_univ y, hlt⟩
      omega
    exact ⟨h, heq, by simp⟩
  | succ D ih =>
    intro h hD
    have hsum : ∑ y : Fin K, (Finset.univ.filter fun ι => h ι = y).card = ∑ _y : Fin K, T := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := h) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _), Finset.card_univ, hcard, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have hex_hi : ∃ yHi : Fin K, T < (Finset.univ.filter fun ι => h ι = yHi).card := by
      by_contra hall
      push Not at hall
      have : excess h = 0 := Finset.sum_eq_zero fun y _ => Nat.sub_eq_zero_of_le (hall y)
      omega
    rcases hex_hi with ⟨yHi, hyHi⟩
    have hex_lo : ∃ yLo : Fin K, (Finset.univ.filter fun ι => h ι = yLo).card < T := by
      by_contra hall
      push Not at hall
      have hstrict : ∑ _z : Fin K, T < ∑ z : Fin K, (Finset.univ.filter fun ι => h ι = z).card :=
        Finset.sum_lt_sum (fun z _ => hall z) ⟨yHi, Finset.mem_univ yHi, hyHi⟩
      omega
    rcases hex_lo with ⟨yLo, hyLo⟩
    have hne : yLo ≠ yHi := fun heq => by subst heq; omega
    have hnonempty : (Finset.univ.filter fun ι => h ι = yHi).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hnonempty with ⟨ι₀, hι₀⟩
    have hι₀_eq : h ι₀ = yHi := (Finset.mem_filter.mp hι₀).2
    let h1 : S → Fin K := Function.update h ι₀ yLo
    have hcnt_hi : (Finset.univ.filter fun ι => h1 ι = yHi).card =
        (Finset.univ.filter fun ι => h ι = yHi).card - 1 := by
      have hset : (Finset.univ.filter fun ι => h1 ι = yHi) =
          (Finset.univ.filter fun ι => h ι = yHi).erase ι₀ := by
        ext ι
        simp only [h1, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        by_cases hι : ι = ι₀
        · subst hι; simp [hne]
        · simp [hι]
      rw [hset, Finset.card_erase_of_mem hι₀]
    have hcnt_lo : (Finset.univ.filter fun ι => h1 ι = yLo).card =
        (Finset.univ.filter fun ι => h ι = yLo).card + 1 := by
      have hset : (Finset.univ.filter fun ι => h1 ι = yLo) =
          insert ι₀ (Finset.univ.filter fun ι => h ι = yLo) := by
        ext ι
        simp only [h1, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
        by_cases hι : ι = ι₀
        · subst hι; simp
        · simp [hι]
      have hnotmem : ι₀ ∉ Finset.univ.filter fun ι => h ι = yLo := by
        simp [hι₀_eq, hne.symm]
      rw [hset, Finset.card_insert_of_notMem hnotmem]
    have hcnt_other : ∀ y : Fin K, y ≠ yHi → y ≠ yLo →
        (Finset.univ.filter fun ι => h1 ι = y).card =
        (Finset.univ.filter fun ι => h ι = y).card := by
      intro y hy1 hy2
      congr 1; ext ι
      simp only [h1, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hι : ι = ι₀
      · subst hι; simp [hy2.symm, hι₀_eq, hy1.symm]
      · simp [Function.update_of_ne hι]
    have hex1 : excess h1 = D := by
      have hdiff : excess h1 + 1 = excess h := by
        dsimp only [excess]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ yHi),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ yHi)]
        have hyLo_mem : yLo ∈ Finset.univ.erase yHi := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hyLo_mem,
            ← Finset.add_sum_erase _ _ hyLo_mem]
        have hrest :
            ∑ y ∈ (Finset.univ.erase yHi).erase yLo,
              ((Finset.univ.filter fun ι => h1 ι = y).card - T) =
            ∑ y ∈ (Finset.univ.erase yHi).erase yLo,
              ((Finset.univ.filter fun ι => h ι = y).card - T) := by
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [hcnt_other y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
            (Finset.mem_erase.mp hy).1]
        rw [hrest, hcnt_hi, hcnt_lo]
        omega
      omega
    rcases ih h1 hex1 with ⟨g', hg'bal, hg'diff⟩
    refine ⟨g', hg'bal, ?_⟩
    have hsub : (Finset.univ.filter fun ι => g' ι ≠ h ι) ⊆
        insert ι₀ (Finset.univ.filter fun ι => g' ι ≠ h1 ι) := by
      intro ι hι
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and] at hι ⊢
      by_cases heq : ι = ι₀
      · exact Or.inl heq
      · exact Or.inr (by simpa [h1, Function.update_of_ne heq] using hι)
    calc
      (Finset.univ.filter fun ι => g' ι ≠ h ι).card
          ≤ (insert ι₀ (Finset.univ.filter fun ι => g' ι ≠ h1 ι)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun ι => g' ι ≠ h1 ι).card + 1 := Finset.card_insert_le _ _
      _ ≤ D + 1 := by omega

/-- Matching two balanced maps `b₁, b₂ : F → Fin K` via a permutation fixing `{b₁ = b₂}`. -/
private lemma match_balanced_on_diff {F : Type} [Fintype F] (K T : ℕ)
    (b₁ b₂ : F → Fin K)
    (hb₁ : ∀ y : Fin K, (Finset.univ.filter fun ι => b₁ ι = y).card = T)
    (hb₂ : ∀ y : Fin K, (Finset.univ.filter fun ι => b₂ ι = y).card = T) :
    ∃ τ : Equiv.Perm F,
      (∀ ι : F, b₂ ι = b₁ (τ⁻¹ ι)) ∧
      (∀ ι : F, b₁ ι = b₂ ι → τ ι = ι) := by
  let A : Fin K → Finset F := fun y => Finset.univ.filter fun ι => b₁ ι ≠ b₂ ι ∧ b₁ ι = y
  let B : Fin K → Finset F := fun y => Finset.univ.filter fun ι => b₁ ι ≠ b₂ ι ∧ b₂ ι = y
  have hcardAB : ∀ y : Fin K, Fintype.card { ι : F // ι ∈ A y } = Fintype.card { ι : F // ι ∈ B y } := by
    intro y
    rw [Fintype.card_coe, Fintype.card_coe]
    let C : Finset F := Finset.univ.filter fun ι => b₁ ι = y ∧ b₂ ι = y
    have hA : (A y).card + C.card = T := by
      rw [← hb₁ y, ← Finset.card_union_of_disjoint]
      · congr 1; ext ι; simp only [A, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : b₁ ι = b₂ ι
        · simp [h]
        · simp [h]; tauto
      · rw [Finset.disjoint_left]
        intro ι h1 h2
        simp only [A, C, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h1.1 (h2.1.trans h2.2.symm)
    have hB : (B y).card + C.card = T := by
      rw [← hb₂ y, ← Finset.card_union_of_disjoint]
      · congr 1; ext ι; simp only [B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : b₁ ι = b₂ ι
        · simp [h]
        · simp [h]
      · rw [Finset.disjoint_left]
        intro ι h1 h2
        simp only [B, C, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h1.1 (h2.1.trans h2.2.symm)
    omega
  let e : ∀ y : Fin K, { ι : F // ι ∈ A y } ≃ { ι : F // ι ∈ B y } :=
    fun y => Fintype.equivOfCardEq (hcardAB y)
  let fwd : F → F := fun ι =>
    if h : b₁ ι = b₂ ι then ι
    else (e (b₁ ι) ⟨ι, Finset.mem_filter.mpr ⟨Finset.mem_univ ι, h, rfl⟩⟩).1
  let bwd : F → F := fun ι =>
    if h : b₁ ι = b₂ ι then ι
    else ((e (b₂ ι)).symm ⟨ι, Finset.mem_filter.mpr ⟨Finset.mem_univ ι, h, rfl⟩⟩).1
  have hleft : Function.LeftInverse bwd fwd := by
    intro ι
    by_cases h : b₁ ι = b₂ ι
    · simp [fwd, bwd, h]
    · have hfwd : fwd ι = (e (b₁ ι) ⟨ι, Finset.mem_filter.mpr ⟨Finset.mem_univ ι, h, rfl⟩⟩).1 := by
        simp [fwd, h]
      rw [hfwd]
      set w := e (b₁ ι) ⟨ι, Finset.mem_filter.mpr ⟨Finset.mem_univ ι, h, rfl⟩⟩
      have hw : b₁ w.1 ≠ b₂ w.1 ∧ b₂ w.1 = b₁ ι := (Finset.mem_filter.mp w.2).2
      dsimp only [bwd]
      rw [dif_neg hw.1]
      have hcast : ∀ (y : Fin K) (hy : b₂ w.1 = y) (hmem : w.1 ∈ B y),
          ((e y).symm ⟨w.1, hmem⟩).1 = ι := by
        intro y hy hmem
        have hy' : y = b₁ ι := hy.symm.trans hw.2
        subst hy'
        have hsub : (⟨w.1, hmem⟩ : { x : F // x ∈ B (b₁ ι) }) = w := Subtype.ext rfl
        rw [hsub, Equiv.symm_apply_apply]
      exact hcast (b₂ w.1) rfl _
  have hright : Function.RightInverse bwd fwd := by
    intro ι
    by_cases h : b₁ ι = b₂ ι
    · simp [fwd, bwd, h]
    · have hbwd : bwd ι = ((e (b₂ ι)).symm ⟨ι, Finset.mem_filter.mpr ⟨Finset.mem_univ ι, h, rfl⟩⟩).1 := by
        simp [bwd, h]
      rw [hbwd]
      set w := (e (b₂ ι)).symm ⟨ι, Finset.mem_filter.mpr ⟨Finset.mem_univ ι, h, rfl⟩⟩
      have hw : b₁ w.1 ≠ b₂ w.1 ∧ b₁ w.1 = b₂ ι := (Finset.mem_filter.mp w.2).2
      dsimp only [fwd]
      rw [dif_neg hw.1]
      have hcast : ∀ (y : Fin K) (hy : b₁ w.1 = y) (hmem : w.1 ∈ A y),
          (e y ⟨w.1, hmem⟩).1 = ι := by
        intro y hy hmem
        have hy' : y = b₂ ι := hy.symm.trans hw.2
        subst hy'
        have hsub : (⟨w.1, hmem⟩ : { x : F // x ∈ A (b₂ ι) }) = w := Subtype.ext rfl
        rw [hsub, Equiv.apply_symm_apply]
      exact hcast (b₁ w.1) rfl _
  let τ : Equiv.Perm F := ⟨fwd, bwd, hleft, hright⟩
  refine ⟨τ, fun ι => ?_, fun ι h => by simp [τ, fwd, h]⟩
  change b₂ ι = b₁ (bwd ι)
  dsimp only [bwd]
  by_cases h : b₁ ι = b₂ ι
  · rw [dif_pos h]; exact h.symm
  · rw [dif_neg h]
    have hw := (Finset.mem_filter.mp
      ((e (b₂ ι)).symm ⟨ι, Finset.mem_filter.mpr ⟨Finset.mem_univ ι, h, rfl⟩⟩).2).2
    exact hw.2.symm

/-- Part (2): Combinatorial balanced-naming coupling and small-support matching on any
`K ^ 3 * B`-element fiber. -/
private lemma balanced_naming_coupling (F : Type) [Fintype F] (K B : ℕ)
    (hK : 1 ≤ K) (_hB : 1 ≤ B) (_hF : Fintype.card F = K ^ 3 * B)
    (f₁ f₂ : F → Fin K)
    (hf₁ : ∀ x : Fin K, (Finset.univ.filter fun ι => f₁ ι = x).card = K ^ 2 * B)
    (hf₂ : ∀ x : Fin K, (Finset.univ.filter fun ι => f₂ ι = x).card = K ^ 2 * B) :
    ∃ (b₁ b₂ : F → Fin K) (τ : Equiv.Perm F),
      (∀ x y : Fin K, (Finset.univ.filter fun ι => f₁ ι = x ∧ b₁ ι = y).card = K * B) ∧
      (∀ x y : Fin K, (Finset.univ.filter fun ι => f₂ ι = x ∧ b₂ ι = y).card = K * B) ∧
      (∀ ι : F, b₂ ι = b₁ (τ⁻¹ ι)) ∧
      (∀ ι : F, b₁ ι = b₂ ι → τ ι = ι) ∧
      (Finset.univ.filter fun ι : F => b₁ ι ≠ b₂ ι).card ≤ 2 * K ^ 2 * (K - 1) ∧
      (Finset.univ.filter fun ι : F => b₁ ι ≠ b₂ ι).card < 2 * K ^ 3 ∧
      (Finset.univ.filter fun ι : F => τ ι ≠ ι).card ≤ 2 * K ^ 2 * (K - 1) ∧
      (Finset.univ.filter fun ι : F => τ ι ≠ ι).card < 2 * K ^ 3 := by
  have hKpos : 0 < K := by omega
  -- Define cyclic labeling `b₀` inside every `(f₁ = x, f₂ = x')` bucket
  let bucket : Fin K → Fin K → Type := fun x x' => { ι : F // f₁ ι = x ∧ f₂ ι = x' }
  let eB : ∀ x x' : Fin K, bucket x x' ≃ Fin (Fintype.card (bucket x x')) :=
    fun x x' => Fintype.equivFin (bucket x x')
  let b₀ : F → Fin K := fun ι =>
    ⟨(eB (f₁ ι) (f₂ ι) ⟨ι, rfl, rfl⟩).1 % K, Nat.mod_lt _ hKpos⟩
  have hbucket_cnt : ∀ (x x' y : Fin K),
      (Finset.univ.filter fun ι : F => f₁ ι = x ∧ f₂ ι = x' ∧ b₀ ι = y).card =
        Fintype.card (bucket x x') / K +
          if y.1 < Fintype.card (bucket x x') % K then 1 else 0 := by
    intro x x' y
    rw [← card_fin_mod_eq (Fintype.card (bucket x x')) K hK y]
    refine Finset.card_bij
      (fun ι hι => eB x x' ⟨ι, (Finset.mem_filter.mp hι).2.1, (Finset.mem_filter.mp hι).2.2.1⟩)
      ?_ ?_ ?_
    · intro ι hι
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι ⊢
      rcases hι with ⟨hx, hx', hy⟩
      have hb : (eB x x' ⟨ι, hx, hx'⟩).1 % K = (b₀ ι).1 := by
        subst hx; subst hx'; rfl
      rw [hb, hy]
    · intro ι₁ h₁ ι₂ h₂ heq
      exact congrArg Subtype.val ((eB x x').injective heq)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      let w := (eB x x').symm i
      refine ⟨w.1, ?_, by simp [w]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨w.2.1, w.2.2, Fin.ext ?_⟩
      have hb : (b₀ w.1).1 = (eB x x' w).1 % K := by
        have hcast : ∀ (a a' : Fin K) (ha : f₁ w.1 = a) (ha' : f₂ w.1 = a'),
            (eB a a' ⟨w.1, ha, ha'⟩).1 % K = (b₀ w.1).1 := by
          intro a a' ha ha'; subst ha; subst ha'; rfl
        exact (hcast x x' w.2.1 w.2.2).symm
      rw [hb]
      simpa [w] using hi
  -- General helper: given a balanced `f` and partner `g` with bucket counts `n(x, x') / K + ...`,
  -- compute `b` balanced with `f` differing from `b₀` in at most `K ^ 2 * (K - 1)` places
  have hrebalance_side :
      ∀ (f g : F → Fin K),
        (∀ x : Fin K, (Finset.univ.filter fun ι => f ι = x).card = K ^ 2 * B) →
        (∀ (x x' y : Fin K),
          let n := (Finset.univ.filter fun ι => f ι = x ∧ g ι = x').card
          (Finset.univ.filter fun ι => f ι = x ∧ g ι = x' ∧ b₀ ι = y).card =
            n / K + if y.1 < n % K then 1 else 0) →
        ∃ b : F → Fin K,
          (∀ x y : Fin K, (Finset.univ.filter fun ι => f ι = x ∧ b ι = y).card = K * B) ∧
          (Finset.univ.filter fun ι => b ι ≠ b₀ ι).card ≤ K ^ 2 * (K - 1) := by
    intro f g hf hcnt
    have hslice_ex : ∀ x : Fin K,
        ∃ bx : { ι : F // f ι = x } → Fin K,
          (∀ y : Fin K, (Finset.univ.filter fun ι : { ι : F // f ι = x } => bx ι = y).card = K * B) ∧
          (Finset.univ.filter fun ι : { ι : F // f ι = x } => bx ι ≠ b₀ ι.1).card ≤ K * (K - 1) := by
      intro x
      let Sx := { ι : F // f ι = x }
      have hSx_card : Fintype.card Sx = K * (K * B) := by
        rw [Fintype.card_subtype, hf x]; ring
      rcases slice_rebalance K (K * B) hSx_card (fun ι : Sx => b₀ ι.1) with ⟨bx, hbx_bal, hbx_diff⟩
      refine ⟨bx, hbx_bal, le_trans hbx_diff ?_⟩
      -- Bound `∑ y, (c_x(y) - K*B) = ∑ y, (K*B - c_x(y)) ≤ K * (K - 1)`
      let n : Fin K → ℕ := fun x' => (Finset.univ.filter fun ι => f ι = x ∧ g ι = x').card
      let cx : Fin K → ℕ := fun y => (Finset.univ.filter fun ι : Sx => b₀ ι.1 = y).card
      have hcx_eq : ∀ y : Fin K,
          cx y = ∑ x' : Fin K, (n x' / K + if y.1 < n x' % K then 1 else 0) := by
        intro y
        have h1 : cx y = (Finset.univ.filter fun ι : F => f ι = x ∧ b₀ ι = y).card := by
          refine Finset.card_bij (fun ι _ => ι.1) ?_ ?_ ?_
          · intro ι hι
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι ⊢
            exact ⟨ι.2, hι⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro ι hι
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι
            exact ⟨⟨ι, hι.1⟩, by simp [hι.2], rfl⟩
        rw [h1, Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun x' _ => ?_
        have h2 : (Finset.univ.filter fun ι : F => f ι = x ∧ g ι = x' ∧ b₀ ι = y) =
            (Finset.univ.filter fun ι : F => f ι = x ∧ b₀ ι = y).filter (fun ι => g ι = x') := by
          ext ι; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [← h2, hcnt x x' y]
      have hsum_n : ∑ x' : Fin K, n x' = K ^ 2 * B := by
        rw [← hf x, Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun x' _ => ?_
        dsimp only [n]; congr 1; ext ι; simp [Finset.mem_filter]
      let Qx : ℕ := ∑ x' : Fin K, n x' / K
      let Rx : ℕ := ∑ x' : Fin K, n x' % K
      have hQR : K * Qx + Rx = K ^ 2 * B := by
        dsimp only [Qx, Rx]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← hsum_n]
        refine Finset.sum_congr rfl fun x' _ => Nat.div_add_mod (n x') K
      have hRx_le : Rx ≤ K * (K - 1) := by
        calc
          Rx = ∑ x' : Fin K, n x' % K := rfl
          _ ≤ ∑ _x' : Fin K, (K - 1) := by
            refine Finset.sum_le_sum fun x' _ => ?_
            have := Nat.mod_lt (n x') hKpos; omega
          _ = K * (K - 1) := by simp
      have hcx_ge : ∀ y : Fin K, Qx ≤ cx y := by
        intro y; rw [hcx_eq y]
        exact Finset.sum_le_sum fun x' _ => Nat.le_add_right _ _
      have hsum_cx : ∑ y : Fin K, cx y = K * (K * B) := by
        rw [← hSx_card, ← Finset.card_univ,
            Finset.card_eq_sum_card_fiberwise (f := fun ι : Sx => b₀ ι.1) (t := Finset.univ)
              (fun _ _ => Finset.mem_univ _)]
      -- Excess sum equals deficit sum in `ℤ`
      have hex_eq_def : ∑ y : Fin K, (cx y - K * B) = ∑ y : Fin K, (K * B - cx y) := by
        have hZ : (∑ y : Fin K, ((cx y - K * B : ℕ) : ℤ)) =
            ∑ y : Fin K, ((K * B - cx y : ℕ) : ℤ) := by
          have hsub : ∑ y : Fin K, (((cx y - K * B : ℕ) : ℤ) - ((K * B - cx y : ℕ) : ℤ)) = 0 := by
            have hpt : ∀ y : Fin K,
                (((cx y - K * B : ℕ) : ℤ) - ((K * B - cx y : ℕ) : ℤ)) =
                  (cx y : ℤ) - ((K * B : ℕ) : ℤ) := by
              intro y; omega
            simp_rw [hpt, Finset.sum_sub_distrib]
            have h1 : (∑ y : Fin K, (cx y : ℤ)) = ((K * (K * B) : ℕ) : ℤ) := by
              exact_mod_cast hsum_cx
            have h2 : (∑ _y : Fin K, ((K * B : ℕ) : ℤ)) = ((K * (K * B) : ℕ) : ℤ) := by
              simp
            omega
          rw [Finset.sum_sub_distrib] at hsub
          omega
        exact_mod_cast hZ
      have hdef_le : ∀ y : Fin K, K * B - cx y ≤ K - 1 := by
        intro y
        have h1 : Qx ≤ cx y := hcx_ge y
        have h2 : K * (K * B - Qx) = Rx := by
          rw [Nat.mul_sub, show K * (K * B) = K ^ 2 * B by ring]
          omega
        have h3 : K * B - Qx ≤ K - 1 := by nlinarith
        omega
      rw [hex_eq_def]
      calc
        ∑ y : Fin K, (K * B - cx y) ≤ ∑ _y : Fin K, (K - 1) :=
          Finset.sum_le_sum fun y _ => hdef_le y
        _ = K * (K - 1) := by simp
    let bxFam : ∀ x : Fin K, { ι : F // f ι = x } → Fin K :=
      fun x => Classical.choose (hslice_ex x)
    have hbxSpec : ∀ x : Fin K,
        (∀ y : Fin K, (Finset.univ.filter fun ι : { ι : F // f ι = x } => bxFam x ι = y).card = K * B) ∧
        (Finset.univ.filter fun ι : { ι : F // f ι = x } => bxFam x ι ≠ b₀ ι.1).card ≤ K * (K - 1) :=
      fun x => Classical.choose_spec (hslice_ex x)
    let b : F → Fin K := fun ι => bxFam (f ι) ⟨ι, rfl⟩
    have hb_eq : ∀ (x : Fin K) (ι : F) (hfx : f ι = x), b ι = bxFam x ⟨ι, hfx⟩ := by
      intro x ι hfx; subst hfx; rfl
    refine ⟨b, ?_, ?_⟩
    · intro x y
      rw [← (hbxSpec x).1 y]
      refine Finset.card_bij (fun ι hι => ⟨ι, (Finset.mem_filter.mp hι).2.1⟩) ?_ ?_ ?_
      · intro ι hι
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι ⊢
        rw [← hb_eq x ι hι.1]; exact hι.2
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro ι hι
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι
        refine ⟨ι.1, ?_, Subtype.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨ι.2, (hb_eq x ι.1 ι.2).trans hι⟩
    · rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      calc
        ∑ x : Fin K, ((Finset.univ.filter fun ι => b ι ≠ b₀ ι).filter fun ι => f ι = x).card
            = ∑ x : Fin K, (Finset.univ.filter fun ι : { ι : F // f ι = x } => bxFam x ι ≠ b₀ ι.1).card := by
          refine Finset.sum_congr rfl fun x _ => ?_
          refine Finset.card_bij (fun ι hι => ⟨ι, (Finset.mem_filter.mp hι).2⟩) ?_ ?_ ?_
          · intro ι hι
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι ⊢
            rw [← hb_eq x ι hι.2]; exact hι.1
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro ι hι
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι
            refine ⟨ι.1, ?_, Subtype.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by rw [hb_eq x ι.1 ι.2]; exact hι, ι.2⟩
        _ ≤ ∑ _x : Fin K, K * (K - 1) := Finset.sum_le_sum fun x _ => (hbxSpec x).2
        _ = K ^ 2 * (K - 1) := by simp [pow_two, mul_assoc]
  have hcnt1 : ∀ (x x' y : Fin K),
      let n := (Finset.univ.filter fun ι => f₁ ι = x ∧ f₂ ι = x').card
      (Finset.univ.filter fun ι => f₁ ι = x ∧ f₂ ι = x' ∧ b₀ ι = y).card =
        n / K + if y.1 < n % K then 1 else 0 := by
    intro x x' y
    have hcard_eq : Fintype.card (bucket x x') =
        (Finset.univ.filter fun ι => f₁ ι = x ∧ f₂ ι = x').card :=
      Fintype.card_subtype _
    simpa [hcard_eq] using hbucket_cnt x x' y
  have hcnt2 : ∀ (x' x y : Fin K),
      let n := (Finset.univ.filter fun ι => f₂ ι = x' ∧ f₁ ι = x).card
      (Finset.univ.filter fun ι => f₂ ι = x' ∧ f₁ ι = x ∧ b₀ ι = y).card =
        n / K + if y.1 < n % K then 1 else 0 := by
    intro x' x y
    have h1 : (Finset.univ.filter fun ι => f₂ ι = x' ∧ f₁ ι = x) =
        (Finset.univ.filter fun ι => f₁ ι = x ∧ f₂ ι = x') := by
      ext ι; simp [and_comm]
    have h2 : (Finset.univ.filter fun ι => f₂ ι = x' ∧ f₁ ι = x ∧ b₀ ι = y) =
        (Finset.univ.filter fun ι => f₁ ι = x ∧ f₂ ι = x' ∧ b₀ ι = y) := by
      ext ι; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    dsimp only
    rw [h1, h2]
    exact hcnt1 x x' y
  rcases hrebalance_side f₁ f₂ hf₁ hcnt1 with ⟨b₁, hb₁, hdiff₁⟩
  rcases hrebalance_side f₂ f₁ hf₂ hcnt2 with ⟨b₂, hb₂, hdiff₂⟩
  have hb₁_tot : ∀ y : Fin K, (Finset.univ.filter fun ι => b₁ ι = y).card = K ^ 2 * B := by
    intro y
    rw [Finset.card_eq_sum_card_fiberwise (f := f₁) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    have hsum : ∑ x : Fin K, ((Finset.univ.filter fun ι => b₁ ι = y).filter fun ι => f₁ ι = x).card =
        ∑ _x : Fin K, K * B := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hb₁ x y]; congr 1; ext ι; simp [Finset.mem_filter, and_comm]
    rw [hsum]; simp [pow_two, mul_assoc]
  have hb₂_tot : ∀ y : Fin K, (Finset.univ.filter fun ι => b₂ ι = y).card = K ^ 2 * B := by
    intro y
    rw [Finset.card_eq_sum_card_fiberwise (f := f₂) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    have hsum : ∑ x : Fin K, ((Finset.univ.filter fun ι => b₂ ι = y).filter fun ι => f₂ ι = x).card =
        ∑ _x : Fin K, K * B := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hb₂ x y]; congr 1; ext ι; simp [Finset.mem_filter, and_comm]
    rw [hsum]; simp [pow_two, mul_assoc]
  rcases match_balanced_on_diff K (K ^ 2 * B) b₁ b₂ hb₁_tot hb₂_tot with ⟨τ, hτmatch, hτfix⟩
  have hdiff_le : (Finset.univ.filter fun ι : F => b₁ ι ≠ b₂ ι).card ≤ 2 * K ^ 2 * (K - 1) := by
    have hsub : (Finset.univ.filter fun ι : F => b₁ ι ≠ b₂ ι) ⊆
        (Finset.univ.filter fun ι : F => b₁ ι ≠ b₀ ι) ∪
        (Finset.univ.filter fun ι : F => b₂ ι ≠ b₀ ι) := by
      intro ι hι
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hι ⊢
      by_contra h
      push Not at h
      exact hι (h.1.trans h.2.symm)
    calc
      (Finset.univ.filter fun ι : F => b₁ ι ≠ b₂ ι).card
          ≤ ((Finset.univ.filter fun ι : F => b₁ ι ≠ b₀ ι) ∪
              (Finset.univ.filter fun ι : F => b₂ ι ≠ b₀ ι)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun ι : F => b₁ ι ≠ b₀ ι).card +
          (Finset.univ.filter fun ι : F => b₂ ι ≠ b₀ ι).card := Finset.card_union_le _ _
      _ ≤ K ^ 2 * (K - 1) + K ^ 2 * (K - 1) := Nat.add_le_add hdiff₁ hdiff₂
      _ = 2 * K ^ 2 * (K - 1) := by ring
  have hdiff_lt : (Finset.univ.filter fun ι : F => b₁ ι ≠ b₂ ι).card < 2 * K ^ 3 := by
    have hK2pos : 0 < K ^ 2 := by positivity
    have : 2 * K ^ 2 * (K - 1) < 2 * K ^ 3 := by
      have h1 : 2 * K ^ 2 * (K - 1) + 2 * K ^ 2 = 2 * K ^ 3 := by
        have : K - 1 + 1 = K := by omega
        calc
          2 * K ^ 2 * (K - 1) + 2 * K ^ 2 = 2 * K ^ 2 * (K - 1 + 1) := by ring
          _ = 2 * K ^ 2 * K := by rw [this]
          _ = 2 * K ^ 3 := by ring
      omega
    exact lt_of_le_of_lt hdiff_le this
  have hsupp_le : (Finset.univ.filter fun ι : F => τ ι ≠ ι).card ≤
      (Finset.univ.filter fun ι : F => b₁ ι ≠ b₂ ι).card := by
    refine Finset.card_le_card fun ι hι => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι ⊢
    exact fun heq => hι (hτfix ι heq)
  exact ⟨b₁, b₂, τ, hb₁, hb₂, hτmatch, hτfix, hdiff_le, hdiff_lt,
    le_trans hsupp_le hdiff_le, lt_of_le_of_lt hsupp_le hdiff_lt⟩

end BalancedCoupling

/-! ## Section 4.1: Squared-midpoint space wrappers -/

section SquaredMidpointHelpers

variable {Y : Type} [MetricSpace Y] [SquaredMidpointSpace Y]

private lemma sm_strong_convex (x y z : Y) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    dist z (SquaredMidpointSpace.seg x y s) ^ 2 ≤
      (1 - s) * dist z x ^ 2 + s * dist z y ^ 2 - s * (1 - s) * dist x y ^ 2 :=
  (SimpleOmega94.squared_midpoint_consequences.1 Y).1 x y z s hs0 hs1

private lemma sm_seg_unique (x y z : Y) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hxz : dist x z = s * dist x y) (hzy : dist z y = (1 - s) * dist x y) :
    z = SquaredMidpointSpace.seg x y s :=
  (SimpleOmega94.squared_midpoint_consequences.1 Y).2.1 x y z s hs0 hs1 hxz hzy

private lemma sm_seg_symm (x y : Y) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    SquaredMidpointSpace.seg x y s = SquaredMidpointSpace.seg y x (1 - s) :=
  ((SimpleOmega94.squared_midpoint_consequences.1 Y).2.2.1 x y).2.2 s hs0 hs1

private lemma sm_busemann (x y x' y' : Y) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    dist (SquaredMidpointSpace.seg x y s) (SquaredMidpointSpace.seg x' y' s) ≤
      (1 - s) * dist x x' + s * dist y y' :=
  (SimpleOmega94.squared_midpoint_consequences.1 Y).2.2.2.2.2.2.1 x y x' y' s hs0 hs1

private lemma sm_seg_closed (C : Set Y) (hcl : IsClosed C)
    (hmid : ∀ u ∈ C, ∀ v ∈ C, SquaredMidpointSpace.seg u v (1 / 2) ∈ C) :
    ∀ u ∈ C, ∀ v ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → SquaredMidpointSpace.seg u v s ∈ C :=
  (SimpleOmega94.squared_midpoint_consequences.1 Y).2.2.2.2.2.2.2 C hcl hmid

private lemma sm_existsUnique_barycenter (C : Set Y) (hne : C.Nonempty) (hcl : IsClosed C)
    (hconv : ∀ u ∈ C, ∀ v ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → SquaredMidpointSpace.seg u v s ∈ C)
    {ι : Type} [Fintype ι] (p : ι → ℝ) (y : ι → Y)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ∃! b : Y, b ∈ C ∧ ∀ z ∈ C,
      (∑ i, p i * dist b (y i) ^ 2) + dist z b ^ 2 ≤ ∑ i, p i * dist z (y i) ^ 2 :=
  (SimpleOmega94.squared_midpoint_consequences.2.1 Y).2.1 C hne hcl hconv p y hp hsum

private lemma sm_existsUnique_circumcenter (C : Set Y) (hne : C.Nonempty) (hcl : IsClosed C)
    (hconv : ∀ u ∈ C, ∀ v ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → SquaredMidpointSpace.seg u v s ∈ C)
    (S : Set Y) (hSne : S.Nonempty) (hSbdd : Bornology.IsBounded S) :
    ∃! b : Y, b ∈ C ∧ ∀ z ∈ C,
      sSup ((fun y => dist b y ^ 2) '' S) + dist z b ^ 2 ≤
        sSup ((fun y => dist z y ^ 2) '' S) :=
  (SimpleOmega94.squared_midpoint_consequences.2.1 Y).2.2.1 C hne hcl hconv S hSne hSbdd

private lemma sm_existsUnique_proj (C : Set Y) (hne : C.Nonempty) (hcl : IsClosed C)
    (hconv : ∀ u ∈ C, ∀ v ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → SquaredMidpointSpace.seg u v s ∈ C)
    (x : Y) :
    ∃! b : Y, b ∈ C ∧ ∀ c ∈ C, dist x b ^ 2 + dist b c ^ 2 ≤ dist x c ^ 2 :=
  (SimpleOmega94.squared_midpoint_consequences.2.1 Y).2.2.2 C hne hcl hconv x

private lemma iso_seg (f : Y → Y) (hiso : ∀ u v : Y, dist (f u) (f v) = dist u v)
    (x y : Y) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    f (SquaredMidpointSpace.seg x y s) = SquaredMidpointSpace.seg (f x) (f y) s := by
  refine sm_seg_unique (f x) (f y) (f (SquaredMidpointSpace.seg x y s)) s hs0 hs1 ?_ ?_
  · rw [hiso, hiso]; exact SquaredMidpointSpace.seg_dist_left x y s hs0 hs1
  · rw [hiso, hiso]; exact SquaredMidpointSpace.seg_dist_right x y s hs0 hs1

omit [SquaredMidpointSpace Y] in
private lemma iso_continuous (f : Y → Y) (hiso : ∀ u v : Y, dist (f u) (f v) = dist u v) :
    Continuous f :=
  (Isometry.of_dist_eq hiso).continuous

/-- Global uniform barycenter of a nonempty finite family `px : ι → Y`. -/
private def unifBary {ι : Type} [Fintype ι] [Nonempty ι] (px : ι → Y) : Y :=
  haveI : Nonempty Y := ⟨px (Classical.arbitrary ι)⟩
  Classical.choose <|
    sm_existsUnique_barycenter (Set.univ : Set Y) Set.univ_nonempty isClosed_univ
      (fun _ _ _ _ _ _ _ => trivial)
      (fun _ : ι => (1 : ℝ) / (Fintype.card ι : ℝ)) px
      (fun _ => by positivity)
      (by
        have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hpos.ne'])

private lemma unifBary_var {ι : Type} [Fintype ι] [Nonempty ι] (px : ι → Y) (z : Y) :
    (∑ i : ι, dist (unifBary px) (px i) ^ 2) / (Fintype.card ι : ℝ) + dist z (unifBary px) ^ 2 ≤
      (∑ i : ι, dist z (px i) ^ 2) / (Fintype.card ι : ℝ) := by
  have : Nonempty Y := ⟨px (Classical.arbitrary ι)⟩
  have hspec := (Classical.choose_spec <|
    sm_existsUnique_barycenter (Set.univ : Set Y) Set.univ_nonempty isClosed_univ
      (fun _ _ _ _ _ _ _ => trivial)
      (fun _ : ι => (1 : ℝ) / (Fintype.card ι : ℝ)) px
      (fun _ => by positivity)
      (by
        have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hpos.ne'])).1.2 z trivial
  have hrew : ∀ w : Y,
      (∑ i : ι, (1 : ℝ) / (Fintype.card ι : ℝ) * dist w (px i) ^ 2) =
      (∑ i : ι, dist w (px i) ^ 2) / (Fintype.card ι : ℝ) := by
    intro w
    rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
  rw [hrew, hrew] at hspec
  exact hspec

private lemma unifBary_min {ι : Type} [Fintype ι] [Nonempty ι] (px : ι → Y) (z : Y) :
    ∑ i : ι, dist (unifBary px) (px i) ^ 2 ≤ ∑ i : ι, dist z (px i) ^ 2 := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have h := unifBary_var px z
  have hsq : 0 ≤ dist z (unifBary px) ^ 2 := sq_nonneg _
  have hdiv : (∑ i : ι, dist (unifBary px) (px i) ^ 2) / (Fintype.card ι : ℝ) ≤
      (∑ i : ι, dist z (px i) ^ 2) / (Fintype.card ι : ℝ) := by linarith
  exact (div_le_div_iff_of_pos_right hpos).mp hdiv

private lemma iso_fixes_unifBary {ι : Type} [Fintype ι] [Nonempty ι] (px : ι → Y)
    (f : Y → Y) (hiso : ∀ u v : Y, dist (f u) (f v) = dist u v)
    (hfix : ∀ i : ι, f (px i) = px i) :
    f (unifBary px) = unifBary px := by
  have h1 := unifBary_var px (f (unifBary px))
  have heq : ∑ i : ι, dist (f (unifBary px)) (px i) ^ 2 =
      ∑ i : ι, dist (unifBary px) (px i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hiso (unifBary px) (px i), hfix i]
  rw [heq] at h1
  have h0 : dist (f (unifBary px)) (unifBary px) ^ 2 ≤ 0 := by linarith
  have hsq0 : dist (f (unifBary px)) (unifBary px) = 0 := by
    nlinarith [dist_nonneg (x := f (unifBary px)) (y := unifBary px)]
  exact dist_eq_zero.mp hsq0

/-- Global circumcenter of a nonempty bounded set `S ⊆ Y`. -/
private def globCircum (S : Set Y) (hSne : S.Nonempty) (hSbdd : Bornology.IsBounded S) : Y :=
  haveI : Nonempty Y := ⟨hSne.some⟩
  Classical.choose <|
    sm_existsUnique_circumcenter (Set.univ : Set Y) Set.univ_nonempty isClosed_univ
      (fun _ _ _ _ _ _ _ => trivial) S hSne hSbdd

private lemma globCircum_var (S : Set Y) (hSne : S.Nonempty) (hSbdd : Bornology.IsBounded S)
    (z : Y) :
    sSup ((fun y => dist (globCircum S hSne hSbdd) y ^ 2) '' S) +
        dist z (globCircum S hSne hSbdd) ^ 2 ≤
      sSup ((fun y => dist z y ^ 2) '' S) := by
  have : Nonempty Y := ⟨hSne.some⟩
  exact (Classical.choose_spec <|
    sm_existsUnique_circumcenter (Set.univ : Set Y) Set.univ_nonempty isClosed_univ
      (fun _ _ _ _ _ _ _ => trivial) S hSne hSbdd).1.2 z trivial

private lemma globCircum_dist_le (S : Set Y) (hSne : S.Nonempty) (hSbdd : Bornology.IsBounded S)
    (z : Y) (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ w ∈ S, dist z w ≤ R) :
    dist z (globCircum S hSne hSbdd) ≤ R := by
  have hvar := globCircum_var S hSne hSbdd z
  have hsup_nonneg : 0 ≤ sSup ((fun y => dist (globCircum S hSne hSbdd) y ^ 2) '' S) := by
    have ⟨w₀, hw₀⟩ := hSne
    have hbdd_img : BddAbove ((fun y => dist (globCircum S hSne hSbdd) y ^ 2) '' S) := by
      rcases hSbdd.subset_closedBall z with ⟨M, hM⟩
      refine ⟨(dist (globCircum S hSne hSbdd) z + max M 0) ^ 2, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      have hzw : dist z w ≤ max M 0 := le_trans (by simpa [dist_comm] using hM hw) (le_max_left _ _)
      have htri : dist (globCircum S hSne hSbdd) w ≤
          dist (globCircum S hSne hSbdd) z + max M 0 :=
        le_trans (dist_triangle _ z _) (by linarith)
      nlinarith [dist_nonneg (x := globCircum S hSne hSbdd) (y := w)]
    exact le_trans (sq_nonneg _) (le_csSup hbdd_img ⟨w₀, hw₀, rfl⟩)
  have hsup_le : sSup ((fun y => dist z y ^ 2) '' S) ≤ R ^ 2 := by
    refine csSup_le (hSne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have := hbound w hw
    nlinarith [dist_nonneg (x := z) (y := w)]
  have hsq : dist z (globCircum S hSne hSbdd) ^ 2 ≤ R ^ 2 := by linarith
  nlinarith [dist_nonneg (x := z) (y := globCircum S hSne hSbdd)]

private lemma iso_fixes_globCircum (S : Set Y) (hSne : S.Nonempty) (hSbdd : Bornology.IsBounded S)
    (f : Y → Y) (hiso : ∀ u v : Y, dist (f u) (f v) = dist u v)
    (himg : f '' S = S) :
    f (globCircum S hSne hSbdd) = globCircum S hSne hSbdd := by
  have hvar := globCircum_var S hSne hSbdd (f (globCircum S hSne hSbdd))
  have hset_eq : (fun y => dist (f (globCircum S hSne hSbdd)) y ^ 2) '' S =
      (fun y => dist (globCircum S hSne hSbdd) y ^ 2) '' S := by
    ext r
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [← himg] at hw
      rcases hw with ⟨u, hu, rfl⟩
      exact ⟨u, hu, by dsimp only; rw [hiso]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨f u, himg ▸ ⟨u, hu, rfl⟩, by dsimp only; rw [hiso]⟩
  rw [hset_eq] at hvar
  have h0 : dist (f (globCircum S hSne hSbdd)) (globCircum S hSne hSbdd) = 0 := by
    nlinarith [dist_nonneg (x := f (globCircum S hSne hSbdd)) (y := globCircum S hSne hSbdd)]
  exact dist_eq_zero.mp h0

/-- Closed `seg`-convex hull of an orbit `G • x` inside `Y`. -/
private def orbitHull {G : Type} [Group G] [MulAction G Y] (x : Y) : Set Y :=
  ⋂₀ { C : Set Y | IsClosed C ∧
    (∀ u ∈ C, ∀ v ∈ C, SquaredMidpointSpace.seg u v (1 / 2) ∈ C) ∧
    ∀ g : G, g • x ∈ C }

private lemma orbitHull_closed {G : Type} [Group G] [MulAction G Y] (x : Y) :
    IsClosed (orbitHull (G := G) x) :=
  isClosed_sInter fun _ hC => hC.1

private lemma orbitHull_mem_orbit {G : Type} [Group G] [MulAction G Y] (x : Y) (g : G) :
    g • x ∈ orbitHull (G := G) x :=
  Set.mem_sInter.mpr fun _ hC => hC.2.2 g

private lemma orbitHull_nonempty {G : Type} [Group G] [MulAction G Y] (x : Y) :
    (orbitHull (G := G) x).Nonempty :=
  ⟨x, by simpa using orbitHull_mem_orbit (G := G) x 1⟩

private lemma orbitHull_seg_convex {G : Type} [Group G] [MulAction G Y] (x : Y) :
    ∀ u ∈ orbitHull (G := G) x, ∀ v ∈ orbitHull (G := G) x,
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → SquaredMidpointSpace.seg u v s ∈ orbitHull (G := G) x := by
  refine sm_seg_closed _ (orbitHull_closed (G := G) x) fun u hu v hv => ?_
  refine Set.mem_sInter.mpr fun C hC => hC.2.1 u (Set.mem_sInter.mp hu C hC) v
    (Set.mem_sInter.mp hv C hC)

private lemma orbitHull_smul_mem {G : Type} [Group G] [MulAction G Y]
    (hiso : ∀ g : G, ∀ y₁ y₂ : Y, dist (g • y₁) (g • y₂) = dist y₁ y₂)
    (x : Y) (g : G) {y : Y} (hy : y ∈ orbitHull (G := G) x) :
    g • y ∈ orbitHull (G := G) x := by
  refine Set.mem_sInter.mpr fun C hC => ?_
  let C' : Set Y := { z : Y | g • z ∈ C }
  have hC' : C' ∈ { D : Set Y | IsClosed D ∧
      (∀ u ∈ D, ∀ v ∈ D, SquaredMidpointSpace.seg u v (1 / 2) ∈ D) ∧
      ∀ h : G, h • x ∈ D } := by
    refine ⟨hC.1.preimage (iso_continuous (fun z => g • z) (hiso g)), ?_, ?_⟩
    · intro u hu v hv
      change g • SquaredMidpointSpace.seg u v (1 / 2) ∈ C
      rw [iso_seg (fun z => g • z) (hiso g) u v (1 / 2) (by norm_num) (by norm_num)]
      exact hC.2.1 _ hu _ hv
    · intro h
      change g • (h • x) ∈ C
      rw [← mul_smul]
      exact hC.2.2 (g * h)
  exact Set.mem_sInter.mp hy C' hC'

private lemma orbitHull_unifBary_mem {G : Type} [Group G] [MulAction G Y]
    (x : Y) {ι : Type} [Fintype ι] [Nonempty ι] (px : ι → Y)
    (hpx : ∀ i : ι, px i ∈ orbitHull (G := G) x) :
    unifBary px ∈ orbitHull (G := G) x := by
  let H := orbitHull (G := G) x
  have hne := orbitHull_nonempty (G := G) x
  have hcl := orbitHull_closed (G := G) x
  have hconv := orbitHull_seg_convex (G := G) x
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  rcases (sm_existsUnique_barycenter H hne hcl hconv
    (fun _ : ι => (1 : ℝ) / (Fintype.card ι : ℝ)) px
    (fun _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hpos.ne'])).exists with
    ⟨b₀, hb₀H, hb₀min⟩
  rcases (sm_existsUnique_proj H hne hcl hconv (unifBary px)).exists with ⟨p, hpH, hpmin⟩
  have hle_p : ∀ i : ι, dist p (px i) ^ 2 ≤ dist (unifBary px) (px i) ^ 2 := by
    intro i
    have := hpmin (px i) (hpx i)
    nlinarith [sq_nonneg (dist (unifBary px) p)]
  have h1 : (∑ i : ι, (1 : ℝ) / (Fintype.card ι : ℝ) * dist b₀ (px i) ^ 2) ≤
      (∑ i : ι, (1 : ℝ) / (Fintype.card ι : ℝ) * dist p (px i) ^ 2) := by
    have := hb₀min p hpH
    nlinarith [sq_nonneg (dist p b₀)]
  have h2 : (∑ i : ι, (1 : ℝ) / (Fintype.card ι : ℝ) * dist p (px i) ^ 2) ≤
      (∑ i : ι, (1 : ℝ) / (Fintype.card ι : ℝ) * dist (unifBary px) (px i) ^ 2) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle_p i) (by positivity)
  have hrew : ∀ w : Y,
      (∑ i : ι, (1 : ℝ) / (Fintype.card ι : ℝ) * dist w (px i) ^ 2) =
      (∑ i : ι, dist w (px i) ^ 2) / (Fintype.card ι : ℝ) := fun w => by
    rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
  have h3 := unifBary_var px b₀
  rw [hrew, hrew] at h1 h2
  have hdist0 : dist b₀ (unifBary px) = 0 := by
    nlinarith [dist_nonneg (x := b₀) (y := unifBary px)]
  rw [← dist_eq_zero.mp hdist0]
  exact hb₀H

private lemma orbitHull_globCircum_mem {G : Type} [Group G] [MulAction G Y]
    (x : Y) (S : Set Y) (hSne : S.Nonempty) (hSbdd : Bornology.IsBounded S)
    (hSH : S ⊆ orbitHull (G := G) x) :
    globCircum S hSne hSbdd ∈ orbitHull (G := G) x := by
  let H := orbitHull (G := G) x
  have hne := orbitHull_nonempty (G := G) x
  have hcl := orbitHull_closed (G := G) x
  have hconv := orbitHull_seg_convex (G := G) x
  rcases (sm_existsUnique_circumcenter H hne hcl hconv S hSne hSbdd).exists with ⟨b₀, hb₀H, hb₀min⟩
  rcases (sm_existsUnique_proj H hne hcl hconv (globCircum S hSne hSbdd)).exists with ⟨p, hpH, hpmin⟩
  have hbdd_b : BddAbove ((fun y => dist (globCircum S hSne hSbdd) y ^ 2) '' S) := by
    rcases hSbdd.subset_closedBall (globCircum S hSne hSbdd) with ⟨M, hM⟩
    refine ⟨(max M 0) ^ 2, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hle : dist (globCircum S hSne hSbdd) w ≤ max M 0 :=
      le_trans (by simpa [dist_comm] using hM hw) (le_max_left _ _)
    nlinarith [dist_nonneg (x := globCircum S hSne hSbdd) (y := w)]
  have hsup_p_le : sSup ((fun y => dist p y ^ 2) '' S) ≤
      sSup ((fun y => dist (globCircum S hSne hSbdd) y ^ 2) '' S) := by
    refine csSup_le (hSne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hp_le : dist p w ^ 2 ≤ dist (globCircum S hSne hSbdd) w ^ 2 := by
      have := hpmin w (hSH hw)
      nlinarith [sq_nonneg (dist (globCircum S hSne hSbdd) p)]
    exact le_trans hp_le (le_csSup hbdd_b ⟨w, hw, rfl⟩)
  have h1 : sSup ((fun y => dist b₀ y ^ 2) '' S) ≤ sSup ((fun y => dist p y ^ 2) '' S) := by
    have := hb₀min p hpH
    nlinarith [sq_nonneg (dist p b₀)]
  have h2 := globCircum_var S hSne hSbdd b₀
  have hdist0 : dist b₀ (globCircum S hSne hSbdd) = 0 := by
    nlinarith [dist_nonneg (x := b₀) (y := globCircum S hSne hSbdd)]
  rw [← dist_eq_zero.mp hdist0]
  exact hb₀H

private lemma fixes_orbitHull_of_fixes_orbit {G : Type} [Group G] [MulAction G Y]
    (hiso : ∀ g : G, ∀ y₁ y₂ : Y, dist (g • y₁) (g • y₂) = dist y₁ y₂)
    (x : Y) (g : G) (hfix : ∀ u : G, g • (u • x) = u • x) :
    ∀ y ∈ orbitHull (G := G) x, g • y = y := by
  intro y hy
  let Fix : Set Y := { z : Y | g • z = z }
  have hFix : Fix ∈ { C : Set Y | IsClosed C ∧
      (∀ u ∈ C, ∀ v ∈ C, SquaredMidpointSpace.seg u v (1 / 2) ∈ C) ∧
      ∀ u : G, u • x ∈ C } := by
    refine ⟨isClosed_eq (iso_continuous (fun z => g • z) (hiso g)) continuous_id, ?_, hfix⟩
    intro u hu v hv
    change g • SquaredMidpointSpace.seg u v (1 / 2) = SquaredMidpointSpace.seg u v (1 / 2)
    rw [iso_seg (fun z => g • z) (hiso g) u v (1 / 2) (by norm_num) (by norm_num), hu, hv]
  exact Set.mem_sInter.mp hy Fix hFix

end SquaredMidpointHelpers

/-! ## Section 4.2: Projective geometry flag combinatorics (`PG(ℓ - 1, q)`) -/

section FlagCombinatorics

private abbrev Sub1 (Fq : Type) [Field Fq] (ℓ : ℕ) :=
  { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 1 }

private abbrev Sub2 (Fq : Type) [Field Fq] (ℓ : ℕ) :=
  { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 2 }

private abbrev Flag (Fq : Type) [Field Fq] (ℓ : ℕ) :=
  { lp : Sub1 Fq ℓ × Sub2 Fq ℓ // lp.1.1 ≤ lp.2.1 }

private lemma exists_plane_proj {Fq : Type} [Field Fq] {ℓ : ℕ}
    (P : Submodule Fq (Fin ℓ → Fq)) (hP : Module.finrank Fq P = 2) :
    ∃ πP : (Fin ℓ → Fq) →ₗ[Fq] Fq × Fq,
      (∀ v ∈ P, πP v = 0 → v = 0) ∧
      Function.Surjective (fun v : P => πP v.1) := by
  rcases Submodule.exists_isCompl P with ⟨Q, hPQ⟩
  let eP : P ≃ₗ[Fq] Fq × Fq :=
    LinearEquiv.ofFinrankEq P (Fq × Fq) (by rw [hP, Module.finrank_prod, Module.finrank_self])
  let projP : (Fin ℓ → Fq) →ₗ[Fq] P := Submodule.projectionOnto P Q hPQ
  let πP : (Fin ℓ → Fq) →ₗ[Fq] Fq × Fq := eP.toLinearMap.comp projP
  refine ⟨πP, ?_, ?_⟩
  · intro v hv h0
    have hproj : projP v = ⟨v, hv⟩ := Submodule.projectionOnto_apply_left hPQ ⟨v, hv⟩
    have h1 : eP ⟨v, hv⟩ = 0 := by simpa [πP, hproj] using h0
    have h2 : (⟨v, hv⟩ : P) = 0 := eP.injective (by simpa using h1)
    exact congrArg Subtype.val h2
  · intro w
    refine ⟨eP.symm w, ?_⟩
    have hproj : projP (eP.symm w).1 = eP.symm w :=
      Submodule.projectionOnto_apply_left hPQ (eP.symm w)
    simp [πP, hproj]

/-- Explicit bijection between `Fq ⊕ Unit` (slopes `a ∈ Fq` and vertical `∞`) and the
1-dimensional subspaces `L ≤ P` of any plane `P`, via a projection `πP` injective on `P`. -/
private def sub1InPlaneEquiv {Fq : Type} [Field Fq] {ℓ : ℕ}
    (P : Submodule Fq (Fin ℓ → Fq)) (hP : Module.finrank Fq P = 2)
    (πP : (Fin ℓ → Fq) →ₗ[Fq] Fq × Fq) (hinj : ∀ v ∈ P, πP v = 0 → v = 0) :
    Fq ⊕ Unit ≃ { L : Sub1 Fq ℓ // L.1 ≤ P } := by
  let fP : P →ₗ[Fq] Fq × Fq := πP.comp P.subtype
  have hfP_inj : Function.Injective fP := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    exact Subtype.ext (hinj v.1 v.2 hv)
  have hfP_bij : Function.Bijective fP :=
    ⟨hfP_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hP, Module.finrank_prod, Module.finrank_self])).mp hfP_inj⟩
  let eP : P ≃ₗ[Fq] Fq × Fq := LinearEquiv.ofBijective fP hfP_bij
  let dirVec : Fq ⊕ Unit → Fq × Fq := fun d =>
    match d with
    | Sum.inl s => (1, s)
    | Sum.inr () => (0, 1)
  have hdir_ne : ∀ d : Fq ⊕ Unit, dirVec d ≠ 0 := by
    rintro (s | ⟨⟩) <;> simp [dirVec]
  let toL : Fq ⊕ Unit → { L : Sub1 Fq ℓ // L.1 ≤ P } := fun d =>
    let v : P := eP.symm (dirVec d)
    have hv_ne : v.1 ≠ 0 := fun h => hdir_ne d (by
      have : v = 0 := Subtype.ext h
      have := congrArg eP this
      simpa [v] using this)
    ⟨⟨Submodule.span Fq {v.1}, finrank_span_singleton (K := Fq) hv_ne⟩,
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.2)⟩
  have htoL_inj : Function.Injective toL := by
    intro d₁ d₂ heq
    have hspan : Submodule.span Fq {(eP.symm (dirVec d₁)).1} =
        Submodule.span Fq {(eP.symm (dirVec d₂)).1} :=
      congrArg (fun x => x.1.1) heq
    have hmem : (eP.symm (dirVec d₁)).1 ∈ Submodule.span Fq {(eP.symm (dirVec d₂)).1} :=
      hspan ▸ Submodule.subset_span (Set.mem_singleton _)
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hcP : c • eP.symm (dirVec d₂) = eP.symm (dirVec d₁) := Subtype.ext hc
    have hc2 : c • dirVec d₂ = dirVec d₁ := by
      have := congrArg eP hcP
      simpa [map_smul] using this
    rcases d₁ with s₁ | ⟨⟩ <;> rcases d₂ with s₂ | ⟨⟩
    · simp only [dirVec, Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq] at hc2
      rcases hc2 with ⟨rfl, hs⟩
      rw [one_mul] at hs; rw [hs]
    · simp only [dirVec, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq] at hc2
      exact (zero_ne_one hc2.1).elim
    · simp only [dirVec, Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq] at hc2
      have : c = 0 := hc2.1
      rw [this, zero_mul] at hc2
      exact (zero_ne_one hc2.2).elim
    · rfl
  have htoL_surj : Function.Surjective toL := by
    rintro ⟨⟨L, hL1⟩, hLP⟩
    have hLne : L ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL1; omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hLne with ⟨v, hvL, hv0⟩
    have hvP : v ∈ P := hLP hvL
    have hw_ne : eP ⟨v, hvP⟩ ≠ 0 := fun h => hv0 (by
      have : (⟨v, hvP⟩ : P) = 0 := eP.injective (by simpa using h)
      exact congrArg Subtype.val this)
    have hspan_eq : Submodule.span Fq {v} = L := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL)) ?_
      rw [finrank_span_singleton hv0, hL1]
    set w := eP ⟨v, hvP⟩
    by_cases hw1 : w.1 = 0
    · have hw2 : w.2 ≠ 0 := fun h => hw_ne (Prod.ext hw1 h)
      refine ⟨Sum.inr (), ?_⟩
      apply Subtype.ext; apply Subtype.ext
      dsimp only [toL, dirVec]
      rw [← hspan_eq]
      have heq_vec : w = w.2 • ((0 : Fq), (1 : Fq)) := by
        apply Prod.ext <;> simp [hw1]
      have hv_eq : (⟨v, hvP⟩ : P) = w.2 • eP.symm (0, 1) := by
        apply eP.injective
        simpa [w, map_smul] using heq_vec
      have hv_val : v = w.2 • (eP.symm (0, 1)).1 := congrArg Subtype.val hv_eq
      rw [hv_val, Submodule.span_singleton_smul_eq (IsUnit.mk0 w.2 hw2)]
    · refine ⟨Sum.inl (w.2 / w.1), ?_⟩
      apply Subtype.ext; apply Subtype.ext
      dsimp only [toL, dirVec]
      rw [← hspan_eq]
      have heq_vec : w = w.1 • ((1 : Fq), w.2 / w.1) := by
        apply Prod.ext <;> simp [hw1, mul_div_cancel₀]
      have hv_eq : (⟨v, hvP⟩ : P) = w.1 • eP.symm (1, w.2 / w.1) := by
        apply eP.injective
        simpa [w, map_smul] using heq_vec
      have hv_val : v = w.1 • (eP.symm (1, w.2 / w.1)).1 := congrArg Subtype.val hv_eq
      rw [hv_val, Submodule.span_singleton_smul_eq (IsUnit.mk0 w.1 hw1)]
  exact Equiv.ofBijective toL ⟨htoL_inj, htoL_surj⟩

private lemma sub1InPlaneEquiv_ker {Fq : Type} [Field Fq] {ℓ : ℕ}
    (P : Submodule Fq (Fin ℓ → Fq)) (hP : Module.finrank Fq P = 2)
    (πP : (Fin ℓ → Fq) →ₗ[Fq] Fq × Fq) (hinj : ∀ v ∈ P, πP v = 0 → v = 0)
    (v : Fin ℓ → Fq) (hvP : v ∈ P) :
    (∀ s : Fq, v ∈ (sub1InPlaneEquiv P hP πP hinj (Sum.inl s)).1.1 ↔
      (πP v).2 - s * (πP v).1 = 0) ∧
    (v ∈ (sub1InPlaneEquiv P hP πP hinj (Sum.inr ())).1.1 ↔ (πP v).1 = 0) := by
  let fP : P →ₗ[Fq] Fq × Fq := πP.comp P.subtype
  have hfP_inj : Function.Injective fP := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx; exact Subtype.ext (hinj x.1 x.2 hx)
  have hfP_bij : Function.Bijective fP :=
    ⟨hfP_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hP, Module.finrank_prod, Module.finrank_self])).mp hfP_inj⟩
  let eP : P ≃ₗ[Fq] Fq × Fq := LinearEquiv.ofBijective fP hfP_bij
  have heP_val : ∀ x : P, eP x = πP x.1 := fun _ => rfl
  constructor
  · intro s
    change v ∈ Submodule.span Fq {(eP.symm (1, s)).1} ↔ (πP v).2 - s * (πP v).1 = 0
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      have hP_eq : c • eP.symm (1, s) = ⟨v, hvP⟩ := Subtype.ext hc
      have himg : πP v = (c, c * s) := by
        have := congrArg eP hP_eq
        rw [map_smul, LinearEquiv.apply_symm_apply, heP_val] at this
        simpa [Prod.smul_mk] using this.symm
      rw [himg]; ring
    · intro h0
      refine ⟨(πP v).1, ?_⟩
      suffices h : (πP v).1 • eP.symm (1, s) = ⟨v, hvP⟩ from congrArg Subtype.val h
      apply eP.injective
      rw [map_smul, LinearEquiv.apply_symm_apply, heP_val]
      apply Prod.ext
      · simp
      · simp only [Prod.smul_snd, smul_eq_mul]
        linear_combination -h0
  · change v ∈ Submodule.span Fq {(eP.symm (0, 1)).1} ↔ (πP v).1 = 0
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      have hP_eq : c • eP.symm (0, 1) = ⟨v, hvP⟩ := Subtype.ext hc
      have himg : πP v = (0, c) := by
        have := congrArg eP hP_eq
        rw [map_smul, LinearEquiv.apply_symm_apply, heP_val] at this
        simpa [Prod.smul_mk] using this.symm
      rw [himg]
    · intro h0
      refine ⟨(πP v).2, ?_⟩
      suffices h : (πP v).2 • eP.symm (0, 1) = ⟨v, hvP⟩ from congrArg Subtype.val h
      apply eP.injective
      rw [map_smul, LinearEquiv.apply_symm_apply, heP_val]
      apply Prod.ext
      · simp [h0]
      · simp

private lemma card_sub1_in_plane {Fq : Type} [Field Fq] [Fintype Fq] {ℓ : ℕ}
    [Fintype (Sub1 Fq ℓ)] (P : Sub2 Fq ℓ) :
    (Finset.univ.filter fun L : Sub1 Fq ℓ => L.1 ≤ P.1).card = Fintype.card Fq + 1 := by
  rcases exists_plane_proj P.1 P.2 with ⟨πP, hinj, _⟩
  have heq : Fintype.card (Fq ⊕ Unit) = Fintype.card { L : Sub1 Fq ℓ // L.1 ≤ P.1 } :=
    Fintype.card_congr (sub1InPlaneEquiv P.1 P.2 πP hinj)
  rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_subtype] at heq
  exact heq.symm

private lemma card_sub2_containing_line {Fq : Type} [Field Fq] [Fintype Fq] {ℓ : ℕ} (_hℓ : 3 ≤ ℓ)
    [Fintype (Sub2 Fq ℓ)]
    [Fintype { W : Submodule Fq (Fin (ℓ - 1) → Fq) // Module.finrank Fq W = 1 }]
    (L : Sub1 Fq ℓ) :
    (Finset.univ.filter fun P : Sub2 Fq ℓ => L.1 ≤ P.1).card =
      Fintype.card { W : Submodule Fq (Fin (ℓ - 1) → Fq) // Module.finrank Fq W = 1 } := by
  have hqfin : Module.finrank Fq ((Fin ℓ → Fq) ⧸ L.1) = ℓ - 1 := by
    have h := Submodule.finrank_quotient_add_finrank L.1
    rw [L.2, Module.finrank_fin_fun] at h
    omega
  let eQ : ((Fin ℓ → Fq) ⧸ L.1) ≃ₗ[Fq] (Fin (ℓ - 1) → Fq) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hqfin, Module.finrank_fin_fun])
  let qMap : (Fin ℓ → Fq) →ₗ[Fq] (Fin (ℓ - 1) → Fq) := eQ.toLinearMap.comp (Submodule.mkQ L.1)
  have hqSurj : Function.Surjective qMap := eQ.surjective.comp (Submodule.mkQ_surjective L.1)
  have hqKer : LinearMap.ker qMap = L.1 := by
    rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]
  have hfin_comap : ∀ W : Submodule Fq (Fin (ℓ - 1) → Fq),
      Module.finrank Fq (Submodule.comap qMap W) = Module.finrank Fq W + 1 := by
    intro W
    let rMap : Submodule.comap qMap W →ₗ[Fq] W :=
      { toFun := fun x => ⟨qMap x.1, x.2⟩
        map_add' := fun x y => Subtype.ext (map_add qMap x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul qMap c x.1) }
    have hrSurj : Function.Surjective rMap := by
      rintro ⟨w, hw⟩
      rcases hqSurj w with ⟨v, rfl⟩
      exact ⟨⟨v, hw⟩, rfl⟩
    have hrange : LinearMap.range rMap = ⊤ := LinearMap.range_eq_top.mpr hrSurj
    have hker_eq : LinearMap.ker rMap =
        Submodule.comap (Submodule.comap qMap W).subtype L.1 := by
      ext ⟨v, hv⟩
      simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
      change (⟨qMap v, hv⟩ : W) = 0 ↔ v ∈ L.1
      rw [Subtype.ext_iff, ZeroMemClass.coe_zero, ← LinearMap.mem_ker, hqKer]
    have hL_le : L.1 ≤ Submodule.comap qMap W := by
      intro v hv
      simp only [Submodule.mem_comap]
      rw [← hqKer] at hv
      rw [LinearMap.mem_ker.mp hv]
      exact W.zero_mem
    have hker_fin : Module.finrank Fq (LinearMap.ker rMap) = 1 := by
      rw [hker_eq]
      have hmap : Submodule.map (Submodule.comap qMap W).subtype
          (Submodule.comap (Submodule.comap qMap W).subtype L.1) = L.1 := by
        rw [Submodule.map_comap_subtype, inf_eq_right.mpr hL_le]
      have h1 := Submodule.finrank_map_subtype_eq (Submodule.comap qMap W)
        (Submodule.comap (Submodule.comap qMap W).subtype L.1)
      rw [hmap, L.2] at h1
      exact h1.symm
    have hrn := LinearMap.finrank_range_add_finrank_ker rMap
    rw [hrange, finrank_top, hker_fin] at hrn
    exact hrn.symm
  let toP : { W : Submodule Fq (Fin (ℓ - 1) → Fq) // Module.finrank Fq W = 1 } →
      { P : Sub2 Fq ℓ // L.1 ≤ P.1 } := fun W =>
    ⟨⟨Submodule.comap qMap W.1, by rw [hfin_comap, W.2]⟩, fun v hv => by
      simp only [Submodule.mem_comap]
      rw [← hqKer] at hv; rw [LinearMap.mem_ker.mp hv]; exact W.1.zero_mem⟩
  let fromP : { P : Sub2 Fq ℓ // L.1 ≤ P.1 } →
      { W : Submodule Fq (Fin (ℓ - 1) → Fq) // Module.finrank Fq W = 1 } := fun P =>
    ⟨Submodule.map qMap P.1.1, by
      have hcomap : Submodule.comap qMap (Submodule.map qMap P.1.1) = P.1.1 := by
        rw [Submodule.comap_map_eq, hqKer, sup_eq_left.mpr P.2]
      have h := hfin_comap (Submodule.map qMap P.1.1)
      rw [hcomap, P.1.2] at h
      omega⟩
  have hleft : Function.LeftInverse fromP toP := by
    intro W; apply Subtype.ext
    exact Submodule.map_comap_eq_self (by rw [LinearMap.range_eq_top.mpr hqSurj]; exact le_top)
  have hright : Function.RightInverse fromP toP := by
    intro P; apply Subtype.ext; apply Subtype.ext
    dsimp only [toP, fromP]
    rw [Submodule.comap_map_eq, hqKer, sup_eq_left.mpr P.2]
  have hcard := Fintype.card_congr ⟨fromP, toP, hright, hleft⟩
  rw [Fintype.card_subtype] at hcard
  exact hcard

private lemma sub1_nonempty {Fq : Type} [Field Fq] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Nonempty (Sub1 Fq ℓ) := by
  let e0 : Fin ℓ → Fq := Pi.single ⟨0, by omega⟩ 1
  have he0 : e0 ≠ 0 := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp [e0] at this
  exact ⟨⟨Submodule.span Fq {e0}, finrank_span_singleton (K := Fq) he0⟩⟩

private lemma sub2_nonempty {Fq : Type} [Field Fq] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Nonempty (Sub2 Fq ℓ) := by
  let f : (Fin 2 → Fq) →ₗ[Fq] (Fin ℓ → Fq) :=
    { toFun := fun x j => if hj : j.1 < 2 then x ⟨j.1, hj⟩ else 0
      map_add' := fun x y => by
        funext j; by_cases hj : j.1 < 2
        · simp only [Pi.add_apply, dif_pos hj]
        · simp only [Pi.add_apply, dif_neg hj, add_zero]
      map_smul' := fun c x => by
        funext j; by_cases hj : j.1 < 2
        · simp only [Pi.smul_apply, dif_pos hj, RingHom.id_apply]
        · simp only [Pi.smul_apply, dif_neg hj, smul_zero, RingHom.id_apply] }
  have hfinj : Function.Injective f := by
    intro x y h
    funext i
    have := congrFun h ⟨i.1, by omega⟩
    change (if hj : i.1 < 2 then x ⟨i.1, hj⟩ else 0) =
      (if hj : i.1 < 2 then y ⟨i.1, hj⟩ else 0) at this
    rw [dif_pos i.2, dif_pos i.2] at this
    exact this
  have hfin : Module.finrank Fq (LinearMap.range f) = 2 := by
    rw [LinearMap.finrank_range_of_inj hfinj, Module.finrank_fin_fun]
  exact ⟨⟨LinearMap.range f, hfin⟩⟩

private lemma flag_double_count {Fq : Type} [Field Fq] [Fintype Fq] {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    [Fintype (Sub1 Fq ℓ)] [Fintype (Sub2 Fq ℓ)] [Fintype (Flag Fq ℓ)] :
    let d1 : ℕ := Fintype.card (Sub1 Fq ℓ)
    let d2 : ℕ := Fintype.card (Sub2 Fq ℓ)
    let dF : ℕ := Fintype.card (Flag Fq ℓ)
    let degP : ℕ := Fintype.card Fq + 1
    let degL : ℕ := dF / d1
    0 < d1 ∧ 0 < d2 ∧ 0 < dF ∧ 0 < degL ∧
    dF = d2 * degP ∧ dF = d1 * degL ∧
    (∀ L : Sub1 Fq ℓ, (Finset.univ.filter fun P : Sub2 Fq ℓ => L.1 ≤ P.1).card = degL) ∧
    (∀ P : Sub2 Fq ℓ, (Finset.univ.filter fun L : Sub1 Fq ℓ => L.1 ≤ P.1).card = degP) := by
  intro d1 d2 dF degP degL
  have : Nonempty (Sub1 Fq ℓ) := sub1_nonempty (by omega)
  have : Nonempty (Sub2 Fq ℓ) := sub2_nonempty (by omega)
  have : Finite { W : Submodule Fq (Fin (ℓ - 1) → Fq) // Module.finrank Fq W = 1 } :=
    Finite.of_injective (fun W => (W.1 : Set (Fin (ℓ - 1) → Fq)))
      (fun _ _ h => Subtype.ext (SetLike.coe_injective h))
  let _ : Fintype { W : Submodule Fq (Fin (ℓ - 1) → Fq) // Module.finrank Fq W = 1 } :=
    Fintype.ofFinite _
  let kL : ℕ := Fintype.card { W : Submodule Fq (Fin (ℓ - 1) → Fq) // Module.finrank Fq W = 1 }
  have hkL_pos : 0 < kL := by
    have : Nonempty { W : Submodule Fq (Fin (ℓ - 1) → Fq) // Module.finrank Fq W = 1 } :=
      sub1_nonempty (by omega)
    exact Fintype.card_pos
  have hd1_pos : 0 < d1 := Fintype.card_pos
  have hd2_pos : 0 < d2 := Fintype.card_pos
  have hPcnt : ∀ P : Sub2 Fq ℓ, (Finset.univ.filter fun L : Sub1 Fq ℓ => L.1 ≤ P.1).card = degP :=
    fun P => card_sub1_in_plane P
  have hLcnt : ∀ L : Sub1 Fq ℓ, (Finset.univ.filter fun P : Sub2 Fq ℓ => L.1 ≤ P.1).card = kL :=
    fun L => card_sub2_containing_line hℓ L
  have hdF_P : dF = d2 * degP := by
    have h1 : dF = ∑ P : Sub2 Fq ℓ, (Finset.univ.filter fun L : Sub1 Fq ℓ => L.1 ≤ P.1).card := by
      rw [show dF = (Finset.univ : Finset (Flag Fq ℓ)).card from rfl,
          Finset.card_eq_sum_card_fiberwise (f := fun fl : Flag Fq ℓ => fl.1.2)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun P _ => ?_
      refine Finset.card_bij (fun fl _ => fl.1.1) ?_ ?_ ?_
      · intro fl hfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfl ⊢
        rw [← hfl]; exact fl.2
      · intro fl₁ h₁ fl₂ h₂ hL
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact Subtype.ext (Prod.ext hL (h₁.trans h₂.symm))
      · intro L hL
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
        exact ⟨⟨(L, P), hL⟩, by simp, rfl⟩
    rw [h1]
    simp_rw [hPcnt]
    simp [d2]
  have hdF_L : dF = d1 * kL := by
    have h1 : dF = ∑ L : Sub1 Fq ℓ, (Finset.univ.filter fun P : Sub2 Fq ℓ => L.1 ≤ P.1).card := by
      rw [show dF = (Finset.univ : Finset (Flag Fq ℓ)).card from rfl,
          Finset.card_eq_sum_card_fiberwise (f := fun fl : Flag Fq ℓ => fl.1.1)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun L _ => ?_
      refine Finset.card_bij (fun fl _ => fl.1.2) ?_ ?_ ?_
      · intro fl hfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfl ⊢
        rw [← hfl]; exact fl.2
      · intro fl₁ h₁ fl₂ h₂ hP
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact Subtype.ext (Prod.ext (h₁.trans h₂.symm) hP)
      · intro P hP
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
        exact ⟨⟨(L, P), hP⟩, by simp, rfl⟩
    rw [h1]
    simp_rw [hLcnt]
    simp [d1]
  have hdegL_eq : degL = kL := by
    dsimp only [degL]; rw [hdF_L, Nat.mul_div_right _ hd1_pos]
  rw [hdegL_eq]
  exact ⟨hd1_pos, hd2_pos, by rw [hdF_L]; positivity, hkL_pos, hdF_P, hdF_L, hLcnt, hPcnt⟩

end FlagCombinatorics

/-! ## Section 4.3: Finite field extension `FQ` & linear independence probability -/

section FieldExtAndIndep

private lemma exists_fin_field_ext (Fq : Type) [Field Fq] [Fintype Fq] (m : ℕ) (hm : 1 ≤ m) :
    ∃ (FQ : Type) (_ : Field FQ) (_ : Fintype FQ) (_ : Algebra Fq FQ),
      Module.finrank Fq FQ = m := by
  rcases CharP.exists' Fq with hcz | ⟨p, hp, hchar⟩
  · exfalso
    have hinj : Function.Injective ((↑) : ℕ → Fq) := Nat.cast_injective
    have : Finite ℕ := Finite.of_injective _ hinj
    exact not_finite ℕ
  · have : Fact (Nat.Prime p) := hp
    have : CharP Fq p := hchar
    have : NeZero m := ⟨by omega⟩
    let FQ := FiniteField.Extension Fq p m
    let _ : Fintype FQ := Fintype.ofFinite FQ
    exact ⟨FQ, inferInstance, inferInstance, inferInstance, FiniteField.finrank_extension Fq p m⟩

private lemma prod_one_sub_ge_one_sub_sum {ι : Type} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hs_ih : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) :=
      ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma card_linearIndependent_tuples {Fq V : Type} [Field Fq] [Fintype Fq]
    [AddCommGroup V] [Module Fq V] [Fintype V] (k : ℕ) :
    (Finset.univ.filter fun v : Fin k → V => LinearIndependent Fq v).card =
      ∏ i ∈ Finset.range k, (Fintype.card V - Fintype.card Fq ^ i) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    -- Fiber over the prefix `w := v ∘ Fin.castSucc`
    have hpart :
        (Finset.univ.filter fun v : Fin (k + 1) → V => LinearIndependent Fq v).card =
        ∑ w ∈ Finset.univ.filter (fun w : Fin k → V => LinearIndependent Fq w),
          ((Finset.univ.filter fun v : Fin (k + 1) → V => LinearIndependent Fq v).filter
            fun v => (fun i : Fin k => v i.castSucc) = w).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun (v : Fin (k + 1) → V) (i : Fin k) => v i.castSucc)
        (t := Finset.univ.filter fun w : Fin k → V => LinearIndependent Fq w)]
      intro v hv
      have hvli : LinearIndependent Fq v := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvli.comp Fin.castSucc (Fin.castSucc_injective k)⟩
    rw [hpart]
    have hfiber : ∀ w ∈ Finset.univ.filter (fun w : Fin k → V => LinearIndependent Fq w),
        ((Finset.univ.filter fun v : Fin (k + 1) → V => LinearIndependent Fq v).filter
          fun v => (fun i : Fin k => v i.castSucc) = w).card =
        Fintype.card V - Fintype.card Fq ^ k := by
      intro w hw
      have hwli : LinearIndependent Fq w := (Finset.mem_filter.mp hw).2
      let W : Submodule Fq V := Submodule.span Fq (Set.range w)
      have hWcard : Fintype.card W = Fintype.card Fq ^ k := by
        rw [Module.card_eq_pow_finrank (K := Fq) (V := W),
            finrank_span_eq_card hwli, Fintype.card_fin]
      have hcompl_card : (Finset.univ.filter fun u : V => u ∉ W).card =
          Fintype.card V - Fintype.card Fq ^ k := by
        have h1 : (Finset.univ.filter fun u : V => u ∈ W).card = Fintype.card Fq ^ k := by
          rw [← Fintype.card_subtype]; exact hWcard
        have h2 := Finset.card_filter_add_card_filter_not (fun u : V => u ∈ W)
          (s := (Finset.univ : Finset V))
        rw [Finset.card_univ, h1] at h2
        omega
      rw [← hcompl_card]
      refine Finset.card_bij (fun v _ => v (Fin.last k)) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rcases hv with ⟨hvli, hvw⟩
        intro hmem
        have hnot := (linearIndependent_iff_notMem_span.mp hvli) (Fin.last k)
        apply hnot
        have himg : v '' (Set.univ \ {Fin.last k}) = Set.range w := by
          ext u
          simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
            Set.mem_range]
          constructor
          · rintro ⟨j, hj, rfl⟩
            rcases Fin.exists_castSucc_eq.mpr hj with ⟨i, rfl⟩
            exact ⟨i, (congrFun hvw i).symm⟩
          · rintro ⟨i, rfl⟩
            exact ⟨i.castSucc, Fin.castSucc_ne_last i, congrFun hvw i⟩
        rw [himg]; exact hmem
      · intro v₁ hv₁ v₂ hv₂ hlast
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        funext j
        refine Fin.lastCases hlast (fun i => ?_) j
        exact (congrFun hv₁.2 i).trans (congrFun hv₂.2 i).symm
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        let v : Fin (k + 1) → V := Fin.snoc w u
        have hv_cast : (fun i : Fin k => v i.castSucc) = w := by
          funext i; simp [v]
        have hv_last : v (Fin.last k) = u := by simp [v]
        have hv_li : LinearIndependent Fq v := by
          rw [linearIndependent_iff']
          intro s g hsum
          by_cases hlast_mem : Fin.last k ∈ s
          · have hsplit := Finset.add_sum_erase s (fun i => g i • v i) hlast_mem
            rw [hsum] at hsplit
            have hglast : g (Fin.last k) = 0 := by
              by_contra hne
              have hu_mem : u ∈ W := by
                have h1 : g (Fin.last k) • u = - ∑ x ∈ s.erase (Fin.last k), g x • v x := by
                  rw [← hv_last]; exact eq_neg_of_add_eq_zero_left hsplit
                have h2 : u = (g (Fin.last k))⁻¹ • (- ∑ x ∈ s.erase (Fin.last k), g x • v x) := by
                  rw [← h1, smul_smul, inv_mul_cancel₀ hne, one_smul]
                rw [h2]
                refine W.smul_mem _ (W.neg_mem (W.sum_mem fun x hx => ?_))
                have hxne : x ≠ Fin.last k := (Finset.mem_erase.mp hx).1
                rcases Fin.exists_castSucc_eq.mpr hxne with ⟨i, rfl⟩
                rw [show v i.castSucc = w i from congrFun hv_cast i]
                exact W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
              exact hu hu_mem
            rw [hglast, zero_smul, zero_add] at hsplit
            have hrest : ∀ i ∈ s.erase (Fin.last k), g i = 0 := by
              let s' : Finset (Fin k) := Finset.univ.filter fun i => i.castSucc ∈ s.erase (Fin.last k)
              have hsum' : ∑ i ∈ s', g i.castSucc • w i = 0 := by
                rw [← hsplit]
                symm
                refine Finset.sum_bij (fun x hx => ⟨x.1,
                    Fin.val_lt_last (Finset.mem_erase.mp hx).1⟩) ?_ ?_ ?_ ?_
                · intro x hx
                  simp only [s', Finset.mem_filter, Finset.mem_univ, true_and]
                  convert hx; ext; rfl
                · intro x₁ _ x₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                · intro i hi
                  simp only [s', Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  exact ⟨i.castSucc, hi, by ext; simp⟩
                · intro x hx
                  have hxne : x ≠ Fin.last k := (Finset.mem_erase.mp hx).1
                  rcases Fin.exists_castSucc_eq.mpr hxne with ⟨i, rfl⟩
                  have heq : (⟨i.castSucc.1, Fin.val_lt_last hxne⟩ : Fin k) = i := Fin.ext rfl
                  rw [heq, show v i.castSucc = w i from congrFun hv_cast i]
              have hli' := linearIndependent_iff'.mp hwli s' (fun i => g i.castSucc) hsum'
              intro x hx
              have hxne : x ≠ Fin.last k := (Finset.mem_erase.mp hx).1
              rcases Fin.exists_castSucc_eq.mpr hxne with ⟨i, rfl⟩
              exact hli' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
            intro i hi
            by_cases hieq : i = Fin.last k
            · rw [hieq]; exact hglast
            · exact hrest i (Finset.mem_erase.mpr ⟨hieq, hi⟩)
          · let s' : Finset (Fin k) := Finset.univ.filter fun i => i.castSucc ∈ s
            have hsum' : ∑ i ∈ s', g i.castSucc • w i = 0 := by
              rw [← hsum]
              symm
              refine Finset.sum_bij (fun x hx => ⟨x.1,
                  Fin.val_lt_last (fun h => hlast_mem (h ▸ hx))⟩) ?_ ?_ ?_ ?_
              · intro x hx
                simp only [s', Finset.mem_filter, Finset.mem_univ, true_and]
                convert hx; ext; rfl
              · intro x₁ _ x₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
              · intro i hi
                simp only [s', Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact ⟨i.castSucc, hi, by ext; simp⟩
              · intro x hx
                have hxne : x ≠ Fin.last k := fun h => hlast_mem (h ▸ hx)
                rcases Fin.exists_castSucc_eq.mpr hxne with ⟨i, rfl⟩
                have heq : (⟨i.castSucc.1, Fin.val_lt_last hxne⟩ : Fin k) = i := Fin.ext rfl
                rw [heq, show v i.castSucc = w i from congrFun hv_cast i]
            have hli' := linearIndependent_iff'.mp hwli s' (fun i => g i.castSucc) hsum'
            intro i hi
            have hine : i ≠ Fin.last k := fun h => hlast_mem (h ▸ hi)
            rcases Fin.exists_castSucc_eq.mpr hine with ⟨j, rfl⟩
            exact hli' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        exact ⟨v, by simp [hv_li, hv_cast], hv_last⟩
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

private lemma linearIndependent_prob_gt_half {Fq V : Type} [Field Fq] [Fintype Fq]
    [AddCommGroup V] [Module Fq V] [Fintype V]
    (hq : 1000 ≤ Fintype.card Fq) (m k : ℕ) (hV : Module.finrank Fq V = m) (hkm : k ≤ m) :
    (1 / 2 : ℝ) <
      ((Finset.univ.filter fun v : Fin k → V => LinearIndependent Fq v).card : ℝ) /
        ((Fintype.card V : ℝ) ^ k) := by
  set q : ℕ := Fintype.card Fq
  have hq_real : (1000 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hVcard : Fintype.card V = q ^ m := by
    rw [Module.card_eq_pow_finrank (K := Fq) (V := V), hV]
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    rw [hVcard]; positivity
  rw [card_linearIndependent_tuples k, Nat.cast_prod]
  have hprod_eq :
      (∏ i ∈ Finset.range k, ((Fintype.card V - q ^ i : ℕ) : ℝ)) / ((Fintype.card V : ℝ) ^ k) =
      ∏ i ∈ Finset.range k, (1 - (q : ℝ) ^ i / (q : ℝ) ^ m) := by
    have hpow : (Fintype.card V : ℝ) ^ k = ∏ _i ∈ Finset.range k, (Fintype.card V : ℝ) := by simp
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have him : i < m := lt_of_lt_of_le (Finset.mem_range.mp hi) hkm
    have hle : q ^ i ≤ Fintype.card V := by
      rw [hVcard]; exact Nat.pow_le_pow_right (by omega) (le_of_lt him)
    rw [Nat.cast_sub hle, hVcard]
    push_cast
    have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
    field_simp [hqm_pos.ne']
  rw [hprod_eq]
  have hge := prod_one_sub_ge_one_sub_sum (Finset.range k)
    (fun i => (q : ℝ) ^ i / (q : ℝ) ^ m)
    (fun i _ => by positivity)
    (fun i hi => by
      have him : i ≤ m := le_trans (le_of_lt (Finset.mem_range.mp hi)) hkm
      rw [div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by linarith) him)
  have hgeom : ∑ i ∈ Finset.range k, (q : ℝ) ^ i / (q : ℝ) ^ m < 1 / 2 := by
    rw [← Finset.sum_div]
    have hsum : ∑ i ∈ Finset.range k, (q : ℝ) ^ i = ((q : ℝ) ^ k - 1) / ((q : ℝ) - 1) := by
      have hne : (q : ℝ) - 1 ≠ 0 := by linarith
      have := geom_sum_mul (q : ℝ) k
      have h1 : (∑ i ∈ Finset.range k, (q : ℝ) ^ i) * ((q : ℝ) - 1) = (q : ℝ) ^ k - 1 := this
      exact (eq_div_iff hne).mpr h1
    rw [hsum]
    have hqk_le : (q : ℝ) ^ k ≤ (q : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hkm
    have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    rw [div_div, div_lt_iff₀ (mul_pos hq1_pos hqm_pos)]
    nlinarith
  linarith

end FieldExtAndIndep

/-! ## Section 4.4: Iterated midpoint `iterMid` and variance bound -/

section IterMidpoint

private def iterMid {Y : Type} [MetricSpace Y] [SquaredMidpointSpace Y] :
    ∀ {n : ℕ}, (Fin (n + 1) → Y) → Y
  | 0, f => f 0
  | n + 1, f =>
    SquaredMidpointSpace.seg (iterMid (fun i : Fin (n + 1) => f i.castSucc))
      (f (Fin.last (n + 1))) (1 / ((n + 2 : ℕ) : ℝ))

private lemma iterMid_mem_hull {Y G : Type} [MetricSpace Y] [SquaredMidpointSpace Y]
    [Group G] [MulAction G Y] (x : Y) :
    ∀ {n : ℕ} (f : Fin (n + 1) → Y),
      (∀ i, f i ∈ orbitHull (G := G) x) → iterMid f ∈ orbitHull (G := G) x
  | 0, f, hf => hf 0
  | n + 1, f, hf => by
    dsimp only [iterMid]
    refine orbitHull_seg_convex (G := G) x _ (iterMid_mem_hull x _ fun i => hf i.castSucc)
      _ (hf (Fin.last (n + 1))) _ (by positivity) ?_
    rw [div_le_one (by positivity)]
    exact_mod_cast (by omega : 1 ≤ n + 2)

private lemma iterMid_iso {Y : Type} [MetricSpace Y] [SquaredMidpointSpace Y]
    (g : Y → Y) (hiso : ∀ u v : Y, dist (g u) (g v) = dist u v) :
    ∀ {n : ℕ} (f : Fin (n + 1) → Y), g (iterMid f) = iterMid (fun i => g (f i))
  | 0, _ => rfl
  | n + 1, f => by
    dsimp only [iterMid]
    rw [iso_seg g hiso _ _ _ (by positivity)
      (by rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ n + 2)),
      iterMid_iso g hiso]

/-- Expectation bound `𝔼 d(b₀, M_n)^2 ≤ A / n` for i.i.d. uniform draws from `px : α → Y`. -/
private lemma iterMid_mean_dist_sq_le {Y α : Type} [MetricSpace Y] [SquaredMidpointSpace Y]
    [Fintype α] [Nonempty α] (px : α → Y) :
    let b₀ := unifBary px
    let A : ℝ := (∑ a : α, dist b₀ (px a) ^ 2) / (Fintype.card α : ℝ)
    ∀ n : ℕ,
      (∑ ω : Fin (n + 1) → α, dist b₀ (iterMid (fun i => px (ω i))) ^ 2) /
          ((Fintype.card α : ℝ) ^ (n + 1)) ≤
        A / ((n + 1 : ℕ) : ℝ) := by
  intro b₀ A n
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  induction n with
  | zero =>
    have hbij : ∑ ω : Fin 1 → α, dist b₀ (iterMid (fun i => px (ω i))) ^ 2 =
        ∑ a : α, dist b₀ (px a) ^ 2 := by
      refine Finset.sum_bij (fun ω _ => ω 0) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro ω₁ _ ω₂ _ h; funext i; fin_cases i; exact h
      · intro a _; exact ⟨fun _ => a, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hbij, pow_one]
    simp [A]
  | succ n ih =>
    let s : ℝ := 1 / ((n + 2 : ℕ) : ℝ)
    have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := by
      dsimp only [s]; rw [div_le_one hn2_pos]; exact_mod_cast (by omega : 1 ≤ n + 2)
    -- Split `Fin (n + 2) → α` into `(Fin (n + 1) → α) × α`
    let splitEquiv : (Fin (n + 2) → α) ≃ (Fin (n + 1) → α) × α :=
      { toFun := fun ω => (fun i => ω i.castSucc, ω (Fin.last (n + 1)))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun ω => by
          funext j
          refine Fin.lastCases (by simp [Fin.snoc_last]) (fun i => by simp [Fin.snoc_castSucc]) j
        right_inv := fun ⟨ω, a⟩ => by
          apply Prod.ext
          · funext i; simp [Fin.snoc_castSucc]
          · simp [Fin.snoc_last] }
    have hsplit_sum :
        ∑ ω : Fin (n + 2) → α, dist b₀ (iterMid (fun i => px (ω i))) ^ 2 =
        ∑ ω' : Fin (n + 1) → α, ∑ a : α,
          dist b₀ (SquaredMidpointSpace.seg (iterMid (fun i => px (ω' i))) (px a) s) ^ 2 := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv splitEquiv _ _ fun ω => rfl
    -- Conditional expectation over `a : α` for each fixed prefix `ω'`
    have hcond : ∀ ω' : Fin (n + 1) → α,
        (∑ a : α,
          dist b₀ (SquaredMidpointSpace.seg (iterMid (fun i => px (ω' i))) (px a) s) ^ 2) /
            (Fintype.card α : ℝ) ≤
        (1 - s) ^ 2 * dist b₀ (iterMid (fun i => px (ω' i))) ^ 2 + s ^ 2 * A := by
      intro ω'
      set M := iterMid (fun i => px (ω' i))
      have hsc : ∀ a : α,
          dist b₀ (SquaredMidpointSpace.seg M (px a) s) ^ 2 ≤
            (1 - s) * dist b₀ M ^ 2 + s * dist b₀ (px a) ^ 2 -
              s * (1 - s) * dist M (px a) ^ 2 :=
        fun a => sm_strong_convex M (px a) b₀ s hs0 hs1
      have hsum_sc :
          (∑ a : α, dist b₀ (SquaredMidpointSpace.seg M (px a) s) ^ 2) / (Fintype.card α : ℝ) ≤
          (1 - s) * dist b₀ M ^ 2 + s * A -
            s * (1 - s) * ((∑ a : α, dist M (px a) ^ 2) / (Fintype.card α : ℝ)) := by
        have h1 : ∑ a : α, dist b₀ (SquaredMidpointSpace.seg M (px a) s) ^ 2 ≤
            ∑ a : α, ((1 - s) * dist b₀ M ^ 2 + s * dist b₀ (px a) ^ 2 -
              s * (1 - s) * dist M (px a) ^ 2) :=
          Finset.sum_le_sum fun a _ => hsc a
        have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hcard_pos)
        refine le_trans h2 ?_
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.mul_sum]
        dsimp only [A]
        field_simp [hcard_pos.ne']
        exact le_rfl
      have hvar : A + dist M b₀ ^ 2 ≤ (∑ a : α, dist M (px a) ^ 2) / (Fintype.card α : ℝ) :=
        unifBary_var px M
      have hcomm : dist M b₀ = dist b₀ M := dist_comm M b₀
      rw [hcomm] at hvar
      have hprod_nn : 0 ≤ s * (1 - s) := mul_nonneg hs0 (sub_nonneg.mpr hs1)
      nlinarith
    rw [hsplit_sum]
    have havg :
        (∑ ω' : Fin (n + 1) → α, ∑ a : α,
          dist b₀ (SquaredMidpointSpace.seg (iterMid (fun i => px (ω' i))) (px a) s) ^ 2) /
          ((Fintype.card α : ℝ) ^ (n + 2)) =
        (∑ ω' : Fin (n + 1) → α,
          (∑ a : α,
            dist b₀ (SquaredMidpointSpace.seg (iterMid (fun i => px (ω' i))) (px a) s) ^ 2) /
              (Fintype.card α : ℝ)) /
          ((Fintype.card α : ℝ) ^ (n + 1)) := by
      rw [← Finset.sum_div, div_div, pow_succ, mul_comm ((Fintype.card α : ℝ))]
    rw [havg]
    have hstep1 :
        (∑ ω' : Fin (n + 1) → α,
          (∑ a : α,
            dist b₀ (SquaredMidpointSpace.seg (iterMid (fun i => px (ω' i))) (px a) s) ^ 2) /
              (Fintype.card α : ℝ)) / ((Fintype.card α : ℝ) ^ (n + 1)) ≤
        (1 - s) ^ 2 *
          ((∑ ω' : Fin (n + 1) → α, dist b₀ (iterMid (fun i => px (ω' i))) ^ 2) /
            ((Fintype.card α : ℝ) ^ (n + 1))) + s ^ 2 * A := by
      have h1 : ∑ ω' : Fin (n + 1) → α,
          (∑ a : α,
            dist b₀ (SquaredMidpointSpace.seg (iterMid (fun i => px (ω' i))) (px a) s) ^ 2) /
              (Fintype.card α : ℝ) ≤
          ∑ ω' : Fin (n + 1) → α,
            ((1 - s) ^ 2 * dist b₀ (iterMid (fun i => px (ω' i))) ^ 2 + s ^ 2 * A) :=
        Finset.sum_le_sum fun ω' _ => hcond ω'
      have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (Fintype.card α : ℝ) ^ (n + 1))
      refine le_trans h2 ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, add_div, mul_div_assoc]
      have hpow_ne : ((Fintype.card α : ℝ) ^ (n + 1)) ≠ 0 := by positivity
      have hcast : ((Fintype.card α ^ (n + 1) : ℕ) : ℝ) = (Fintype.card α : ℝ) ^ (n + 1) := by
        push_cast; rfl
      rw [hcast, mul_div_cancel_left₀ _ hpow_ne]
    have hstep2 :
        (1 - s) ^ 2 *
          ((∑ ω' : Fin (n + 1) → α, dist b₀ (iterMid (fun i => px (ω' i))) ^ 2) /
            ((Fintype.card α : ℝ) ^ (n + 1))) + s ^ 2 * A ≤
        (1 - s) ^ 2 * (A / ((n + 1 : ℕ) : ℝ)) + s ^ 2 * A :=
      add_le_add (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) le_rfl
    have halg : (1 - s) ^ 2 * (A / ((n + 1 : ℕ) : ℝ)) + s ^ 2 * A = A / ((n + 2 : ℕ) : ℝ) := by
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hcast2 : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      dsimp only [s]
      rw [hcast2]
      field_simp [hn1_pos.ne', (by linarith : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0)]
      ring
    exact le_trans hstep1 (hstep2.trans_eq halg)

end IterMidpoint

/-! ## Section 4.5: Plane target `z_P` for Lemma 6.3 -/

section PlaneTarget

/-- Arithmetic constants for Lemma 6.3 (`q ≥ 1000`, `d_* = 50000`). -/
private lemma lemma63_arith (q : ℕ) (hq : 1000 ≤ q) :
    (9 / 10 : ℝ) < 1 - (q : ℝ) ^ (-(1 / 2 : ℝ)) ∧
    (∀ A : ℝ, 0 ≤ A →
      2 * Real.sqrt (2 * A / 50000) + 2 * Real.sqrt (8 * A / 50000) ≤ (4 / 100 : ℝ) * Real.sqrt A) ∧
    (∀ A B eP : ℝ, 0 ≤ A → 0 ≤ B →
      (1 - (q : ℝ) ^ (-(1 / 2 : ℝ))) * (A + B) ≤ eP →
      (Real.sqrt ((A + B) / 2) + (4 / 100 : ℝ) * Real.sqrt A) ^ 2 ≤ (3 / 4 : ℝ) * eP) := by
  have hq_real : (1000 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq_rpow : (q : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (q : ℝ))⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hq_pos), ← Real.sqrt_eq_rpow]
  have hsqrt_q_gt : (10 : ℝ) < Real.sqrt (q : ℝ) := by
    have h1 : (10 : ℝ) ^ 2 < (q : ℝ) := by linarith
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) h1
  have hinv_lt : (Real.sqrt (q : ℝ))⁻¹ < 1 / 10 := by
    rw [inv_lt_iff_one_lt_mul₀ (by linarith)]
    linarith
  have hfactor : (9 / 10 : ℝ) < 1 - (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hq_rpow]; linarith
  refine ⟨hfactor, ?_, ?_⟩
  · intro A hA
    have h1 : Real.sqrt (8 * A / 50000) = 2 * Real.sqrt (2 * A / 50000) := by
      have : 8 * A / 50000 = 4 * (2 * A / 50000) := by ring
      rw [this, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have h2 : Real.sqrt (2 * A / 50000) = Real.sqrt (1 / 25000) * Real.sqrt A := by
      have : 2 * A / 50000 = (1 / 25000) * A := by ring
      rw [this, Real.sqrt_mul (by norm_num)]
    rw [h1, h2]
    have hcoef : 6 * Real.sqrt (1 / 25000 : ℝ) ≤ 4 / 100 := by
      have hsq : (6 * Real.sqrt (1 / 25000 : ℝ)) ^ 2 ≤ (4 / 100 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (1 / 25000 : ℝ)]
    have hsqrtA : 0 ≤ Real.sqrt A := Real.sqrt_nonneg A
    nlinarith
  · intro A B eP hA hB hinc
    have hAB : 0 ≤ A + B := by linarith
    have hsqrtA_le : Real.sqrt A ≤ Real.sqrt (A + B) := Real.sqrt_le_sqrt (by linarith)
    have hsqrt_half : Real.sqrt ((A + B) / 2) = Real.sqrt (1 / 2) * Real.sqrt (A + B) := by
      rw [show (A + B) / 2 = (1 / 2) * (A + B) by ring, Real.sqrt_mul (by norm_num)]
    have hsum_le : Real.sqrt ((A + B) / 2) + (4 / 100 : ℝ) * Real.sqrt A ≤
        (Real.sqrt (1 / 2) + 4 / 100) * Real.sqrt (A + B) := by
      rw [hsqrt_half]; nlinarith
    have hsq_le : (Real.sqrt ((A + B) / 2) + (4 / 100 : ℝ) * Real.sqrt A) ^ 2 ≤
        (Real.sqrt (1 / 2) + 4 / 100) ^ 2 * (A + B) := by
      have h1 : (Real.sqrt ((A + B) / 2) + (4 / 100 : ℝ) * Real.sqrt A) ^ 2 ≤
          ((Real.sqrt (1 / 2) + 4 / 100) * Real.sqrt (A + B)) ^ 2 := by
        nlinarith [Real.sqrt_nonneg ((A + B) / 2), Real.sqrt_nonneg A]
      rw [mul_pow, Real.sq_sqrt hAB] at h1
      exact h1
    have hconst : (Real.sqrt (1 / 2 : ℝ) + 4 / 100) ^ 2 ≤ (3 / 4 : ℝ) * (9 / 10 : ℝ) := by
      have hrt : Real.sqrt (1 / 2 : ℝ) < 71 / 100 := by
        have hsq : (1 / 2 : ℝ) < (71 / 100 : ℝ) ^ 2 := by norm_num
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 71 / 100)]
        exact Real.sqrt_lt_sqrt (by norm_num) hsq
      nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ)]
    have hconst2 : (Real.sqrt (1 / 2 : ℝ) + 4 / 100) ^ 2 * (A + B) ≤
        (3 / 4 : ℝ) * ((1 - (q : ℝ) ^ (-(1 / 2 : ℝ))) * (A + B)) := by
      nlinarith
    linarith

/-- Any affine shift naming for `k = 1` on a plane `P` is `P`-balanced. -/
private lemma affNaming_balanced_one {Fq : Type} [Field Fq] [Fintype Fq] {ℓ r c m : ℕ}
    (P : Submodule Fq (Fin ℓ → Fq)) (hP : Module.finrank Fq P = 2)
    (πP : (Fin ℓ → Fq) →ₗ[Fq] Fq × Fq) (hinj : ∀ v ∈ P, πP v = 0 → v = 0)
    (A : Fin 1 → (Fin m → Fq) →ₗ[Fq] Fq × Fq) :
    let U := Fin r → Fq
    let I := (Fin ℓ → U) × Fin c × (Fin m → U)
    let sameF : I → I → Prop := fun ι₀ ι => ∀ t : Fin r, (fun j => ι.1 j t - ι₀.1 j t) ∈ P
    let aff : I → (Fin 1 → U × U) := fun ι i =>
      (fun t => (πP (fun j => ι.1 j t)).1 + (A i (fun s => ι.2.2 s t)).1,
       fun t => (πP (fun j => ι.1 j t)).2 + (A i (fun s => ι.2.2 s t)).2)
    ∀ (ι₀ : I) (w₁ w₂ : Fin 1 → U × U),
      (Finset.univ.filter fun ι : I => sameF ι₀ ι ∧ aff ι = w₁).card =
      (Finset.univ.filter fun ι : I => sameF ι₀ ι ∧ aff ι = w₂).card := by
  intro U I sameF aff ι₀ w₁ w₂
  let fP : P →ₗ[Fq] Fq × Fq := πP.comp P.subtype
  have hfP_inj : Function.Injective fP := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv; exact Subtype.ext (hinj v.1 v.2 hv)
  have hfP_bij : Function.Bijective fP :=
    ⟨hfP_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hP, Module.finrank_prod, Module.finrank_self])).mp hfP_inj⟩
  let eP : P ≃ₗ[Fq] Fq × Fq := LinearEquiv.ofBijective fP hfP_bij
  have hcnt : ∀ w : Fin 1 → U × U,
      (Finset.univ.filter fun ι : I => sameF ι₀ ι ∧ aff ι = w).card =
        Fintype.card (Fin c × (Fin m → U)) := by
    intro w
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun ι _ => (ι.2.1, ι.2.2)) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro ι₁ h₁ ι₂ h₂ hgv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have hγ : ι₁.2.1 = ι₂.2.1 := congrArg Prod.fst hgv
      have hv : ι₁.2.2 = ι₂.2.2 := congrArg Prod.snd hgv
      apply Prod.ext
      · funext j t
        have hdiff_P : (fun k => ι₁.1 k t - ι₂.1 k t) ∈ P := by
          have := P.sub_mem (h₁.1 t) (h₂.1 t)
          convert this using 1; funext k; simp [sub_sub_sub_cancel_right]
        have hπeq : πP (fun k => ι₁.1 k t - ι₂.1 k t) = 0 := by
          have ha1 := congrFun (congrArg Prod.fst (congrFun h₁.2 0)) t
          have ha2 := congrFun (congrArg Prod.fst (congrFun h₂.2 0)) t
          have hb1 := congrFun (congrArg Prod.snd (congrFun h₁.2 0)) t
          have hb2 := congrFun (congrArg Prod.snd (congrFun h₂.2 0)) t
          have hsub_vec : (fun k => ι₁.1 k t - ι₂.1 k t) =
              (fun k => ι₁.1 k t) - (fun k => ι₂.1 k t) := rfl
          rw [hsub_vec, map_sub]
          apply Prod.ext
          · simp only [Prod.fst_sub, Prod.fst_zero, sub_eq_zero]
            dsimp only [aff] at ha1 ha2; rw [hv] at ha1; linear_combination ha1 - ha2
          · simp only [Prod.snd_sub, Prod.snd_zero, sub_eq_zero]
            dsimp only [aff] at hb1 hb2; rw [hv] at hb1; linear_combination hb1 - hb2
        have h0 := hinj _ hdiff_P hπeq
        exact sub_eq_zero.mp (congrFun h0 j)
      · exact Prod.ext hγ hv
    · rintro ⟨γ, v⟩ _
      let δ : Fin r → P := fun t =>
        eP.symm ((w 0).1 t - (πP (fun k => ι₀.1 k t)).1 - (A 0 (fun s => v s t)).1,
                 (w 0).2 t - (πP (fun k => ι₀.1 k t)).2 - (A 0 (fun s => v s t)).2)
      let ι : I := (fun j t => ι₀.1 j t + (δ t).1 j, γ, v)
      refine ⟨ι, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun t => ?_, ?_⟩
      · have hsub : (fun j => ι.1 j t - ι₀.1 j t) = (δ t).1 := by funext j; simp [ι]
        rw [hsub]; exact (δ t).2
      · funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have hπδ : ∀ t : Fin r, πP (δ t).1 =
            ((w 0).1 t - (πP (fun k => ι₀.1 k t)).1 - (A 0 (fun s => v s t)).1,
             (w 0).2 t - (πP (fun k => ι₀.1 k t)).2 - (A 0 (fun s => v s t)).2) := by
          intro t
          change eP (δ t) = _
          simp [δ]
        have hvec : ∀ t : Fin r, (fun j => ι.1 j t) = (fun j => ι₀.1 j t) + (δ t).1 :=
          fun _ => rfl
        apply Prod.ext <;> funext t
        · dsimp only [aff]; rw [hvec t, map_add, Prod.fst_add, hπδ t]; ring
        · dsimp only [aff]; rw [hvec t, map_add, Prod.snd_add, hπδ t]; ring
  rw [hcnt w₁, hcnt w₂]

/-- If `2 * k` elements of `FQ ≃ₗ[Fq] (Fin m → Fq)` are `Fq`-linearly independent, then the
associated linear map `(Fin m → Fq) →ₗ[Fq] (Fin k → Fq × Fq)` is surjective. -/
private lemma linearIndependent_implies_eval_surj {Fq FQ : Type} [Field Fq] [Field FQ]
    [Algebra Fq FQ] {m k : ℕ} (eQ : FQ ≃ₗ[Fq] (Fin m → Fq))
    (pts : Fin k → FQ × FQ)
    (hli : LinearIndependent Fq (fun i : Fin (2 * k) =>
      if hi : i.1 < k then (pts ⟨i.1, hi⟩).1 else (pts ⟨i.1 - k, by omega⟩).2)) :
    let L : (Fin m → Fq) →ₗ[Fq] (Fin k → Fq × Fq) :=
      { toFun := fun w i =>
          (∑ s : Fin m, eQ (pts i).1 s * w s, ∑ s : Fin m, eQ (pts i).2 s * w s)
        map_add' := fun w₁ w₂ => by
          funext i; apply Prod.ext <;> simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c w => by
          funext i; apply Prod.ext <;> simp [Finset.mul_sum, mul_left_comm] }
    Function.Surjective L := by
  intro L
  let coords : Fin (2 * k) → FQ := fun i =>
    if hi : i.1 < k then (pts ⟨i.1, hi⟩).1 else (pts ⟨i.1 - k, by omega⟩).2
  let M : (Fin m → Fq) →ₗ[Fq] (Fin (2 * k) → Fq) :=
    { toFun := fun w i => ∑ s : Fin m, eQ (coords i) s * w s
      map_add' := fun w₁ w₂ => by funext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by funext i; simp [Finset.mul_sum, mul_left_comm] }
  -- First prove `M` is surjective by duality
  have hM_surj : Function.Surjective M := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    rcases Submodule.exists_isCompl (LinearMap.range M) with ⟨C, hC⟩
    have hCne : C ≠ ⊥ := by
      intro hbot
      rw [hbot] at hC
      have hle : ⊤ ≤ LinearMap.range M := hC.codisjoint le_rfl bot_le
      exact hne (top_le_iff.mp hle)
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hCne with ⟨c₀, hc₀C, hc₀ne⟩
    let S : Submodule Fq C := Submodule.span Fq {(⟨c₀, hc₀C⟩ : C)}
    rcases Submodule.exists_isCompl S with ⟨C', hC'⟩
    let projC : (Fin (2 * k) → Fq) →ₗ[Fq] C := Submodule.projectionOnto C (LinearMap.range M) hC.symm
    let projS : C →ₗ[Fq] S := Submodule.projectionOnto S C' hC'
    have hc₀S_ne : (⟨c₀, hc₀C⟩ : C) ≠ 0 := fun h => hc₀ne (congrArg Subtype.val h)
    have hc₀_in_S : (⟨c₀, hc₀C⟩ : C) ∈ S := Submodule.subset_span (Set.mem_singleton _)
    let fS : Fq →ₗ[Fq] S :=
      { toFun := fun a => ⟨a • (⟨c₀, hc₀C⟩ : C), Submodule.smul_mem S a hc₀_in_S⟩
        map_add' := fun a b => by apply Subtype.ext; exact add_smul a b _
        map_smul' := fun a b => by apply Subtype.ext; simp [smul_eq_mul, mul_smul] }
    have hfS_bij : Function.Bijective fS := by
      constructor
      · intro a b hab
        have h1 : a • c₀ = b • c₀ := congrArg (fun z : S => (z.1 : Fin (2 * k) → Fq)) hab
        have h2 : (a - b) • c₀ = 0 := by rw [sub_smul, h1, sub_self]
        rcases smul_eq_zero.mp h2 with h0 | h0
        · exact sub_eq_zero.mp h0
        · exact absurd h0 hc₀ne
      · rintro ⟨v, hv⟩
        rcases Submodule.mem_span_singleton.mp hv with ⟨a, ha⟩
        exact ⟨a, Subtype.ext ha⟩
    let eS : S ≃ₗ[Fq] Fq := (LinearEquiv.ofBijective fS hfS_bij).symm
    let φ : (Fin (2 * k) → Fq) →ₗ[Fq] Fq := eS.toLinearMap.comp (projS.comp projC)
    have hφ_range : ∀ w : Fin m → Fq, φ (M w) = 0 := by
      intro w
      have h0 : projC (M w) = 0 :=
        Submodule.projectionOnto_apply_right hC.symm ⟨M w, ⟨w, rfl⟩⟩
      simp [φ, h0]
    have hφ_c₀ : φ c₀ ≠ 0 := by
      have h1 : projC c₀ = ⟨c₀, hc₀C⟩ := Submodule.projectionOnto_apply_left hC.symm ⟨c₀, hc₀C⟩
      have h2 : projS ⟨c₀, hc₀C⟩ = ⟨⟨c₀, hc₀C⟩, hc₀_in_S⟩ :=
        Submodule.projectionOnto_apply_left hC' ⟨⟨c₀, hc₀C⟩, hc₀_in_S⟩
      intro h0
      have h3 : eS ⟨⟨c₀, hc₀C⟩, hc₀_in_S⟩ = 0 := by simpa [φ, h1, h2] using h0
      have h4 : (⟨⟨c₀, hc₀C⟩, hc₀_in_S⟩ : S) = 0 := eS.injective (by simpa using h3)
      exact hc₀S_ne (congrArg Subtype.val h4)
    let α : Fin (2 * k) → Fq := fun i => φ (Pi.single i (1 : Fq))
    have hφ_formula : ∀ y : Fin (2 * k) → Fq, φ y = ∑ i : Fin (2 * k), α i * y i := by
      intro y
      have hy : y = ∑ i : Fin (2 * k), y i • Pi.single i (1 : Fq) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hcomb0 : ∑ i : Fin (2 * k), α i • coords i = 0 := by
      apply eQ.injective
      rw [map_zero, map_sum]
      funext s
      have hMs : φ (M (Pi.single s (1 : Fq))) = 0 := hφ_range (Pi.single s (1 : Fq))
      rw [hφ_formula] at hMs
      have hMval : ∀ i : Fin (2 * k), M (Pi.single s (1 : Fq)) i = eQ (coords i) s := by
        intro i; dsimp only [M]; simp [Pi.single_apply]
      simp_rw [hMval] at hMs
      simpa [Finset.sum_apply, map_smul, smul_eq_mul] using hMs
    have hα0 : ∀ i : Fin (2 * k), α i = 0 := fun i =>
      (Fintype.linearIndependent_iff.mp hli) α hcomb0 i
    exact hφ_c₀ (by rw [hφ_formula]; simp [hα0])
  -- Deduce surjectivity of `L` from surjectivity of `M`
  intro y
  let y' : Fin (2 * k) → Fq := fun i =>
    if hi : i.1 < k then (y ⟨i.1, hi⟩).1 else (y ⟨i.1 - k, by omega⟩).2
  rcases hM_surj y' with ⟨w, hw⟩
  refine ⟨w, ?_⟩
  funext i
  apply Prod.ext
  · have h1 := congrFun hw ⟨i.1, by omega⟩
    simpa [L, M, coords, y', i.2] using h1
  · have h2 := congrFun hw ⟨i.1 + k, by omega⟩
    have hnot : ¬ (i.1 + k < k) := by omega
    have hsub : (⟨i.1 + k - k, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
    simpa [L, M, coords, y', hnot, hsub] using h2

/-- If `w ↦ fun i => A i w` is surjective onto `Fin k → Fq × Fq`, then the affine-shifted
`k`-tuple naming is `P`-balanced on every `P`-fiber. -/
private lemma affNaming_balanced_of_surj {Fq : Type} [Field Fq] [Fintype Fq] {ℓ r c m k : ℕ}
    (P : Submodule Fq (Fin ℓ → Fq))
    (πP : (Fin ℓ → Fq) →ₗ[Fq] Fq × Fq)
    (A : Fin k → (Fin m → Fq) →ₗ[Fq] Fq × Fq)
    (hsurj : Function.Surjective (fun w : Fin m → Fq => fun i : Fin k => A i w)) :
    let U := Fin r → Fq
    let I := (Fin ℓ → U) × Fin c × (Fin m → U)
    let sameF : I → I → Prop := fun ι₀ ι => ∀ t : Fin r, (fun j => ι.1 j t - ι₀.1 j t) ∈ P
    let aff : I → (Fin k → U × U) := fun ι i =>
      (fun t => (πP (fun j => ι.1 j t)).1 + (A i (fun s => ι.2.2 s t)).1,
       fun t => (πP (fun j => ι.1 j t)).2 + (A i (fun s => ι.2.2 s t)).2)
    ∀ (ι₀ : I) (w₁ w₂ : Fin k → U × U),
      (Finset.univ.filter fun ι : I => sameF ι₀ ι ∧ aff ι = w₁).card =
      (Finset.univ.filter fun ι : I => sameF ι₀ ι ∧ aff ι = w₂).card := by
  intro U I sameF aff ι₀ w₁ w₂
  let L : (Fin m → Fq) →ₗ[Fq] (Fin k → Fq × Fq) :=
    { toFun := fun w i => A i w
      map_add' := fun x y => by funext i; exact map_add (A i) x y
      map_smul' := fun a x => by funext i; exact map_smul (A i) a x }
  have hker_card : ∀ y : Fin k → Fq × Fq,
      (Finset.univ.filter fun v : Fin m → Fq => L v = y).card =
        Fintype.card (LinearMap.ker L) := by
    intro y
    rcases hsurj y with ⟨v₀, hv₀⟩
    have hv₀' : L v₀ = y := hv₀
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun v hv => ⟨v - v₀, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rw [LinearMap.mem_ker, map_sub, hv, hv₀', sub_self]⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro v₁ _ v₂ _ h
      have : v₁ - v₀ = v₂ - v₀ := congrArg Subtype.val h
      exact sub_left_inj.mp this
    · intro z _
      refine ⟨z.1 + v₀, ?_, by ext; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_add, LinearMap.mem_ker.mp z.2, zero_add]
      exact hv₀'
  have hcnt : ∀ w : Fin k → U × U,
      (Finset.univ.filter fun ι : I => sameF ι₀ ι ∧ aff ι = w).card =
        (Finset.univ.filter fun u : Fin ℓ → U => ∀ t : Fin r, (fun j => u j t - ι₀.1 j t) ∈ P).card *
          c * Fintype.card (LinearMap.ker L) ^ r := by
    intro w
    let P_u : Finset (Fin ℓ → U) :=
      Finset.univ.filter fun u => ∀ t : Fin r, (fun j => u j t - ι₀.1 j t) ∈ P
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun ι : I => (ι.1, ι.2.1)) (t := P_u ×ˢ (Finset.univ : Finset (Fin c)))]
    · have hinner : ∀ p ∈ P_u ×ˢ (Finset.univ : Finset (Fin c)),
          ((Finset.univ.filter fun ι : I => sameF ι₀ ι ∧ aff ι = w).filter
            fun ι => (ι.1, ι.2.1) = p).card = Fintype.card (LinearMap.ker L) ^ r := by
        rintro ⟨u, γ⟩ hp
        have hu : u ∈ P_u := (Finset.mem_product.mp hp).1
        have huP : ∀ t : Fin r, (fun j => u j t - ι₀.1 j t) ∈ P := (Finset.mem_filter.mp hu).2
        let target : Fin r → (Fin k → Fq × Fq) := fun t i =>
          ((w i).1 t - (πP (fun j => u j t)).1, (w i).2 t - (πP (fun j => u j t)).2)
        have hbij_v :
            ((Finset.univ.filter fun ι : I => sameF ι₀ ι ∧ aff ι = w).filter
              fun ι => (ι.1, ι.2.1) = (u, γ)).card =
            Fintype.card (∀ t : Fin r, { v : Fin m → Fq // L v = target t }) := by
          rw [← Finset.card_univ]
          refine Finset.card_bij
            (fun ι hι t => ⟨fun s => ι.2.2 s t, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hι
              rcases hι with ⟨⟨_, haff⟩, rfl, rfl⟩
              funext i
              have ha := congrFun (congrArg Prod.fst (congrFun haff i)) t
              have hb := congrFun (congrArg Prod.snd (congrFun haff i)) t
              dsimp only [L, target, aff] at ha hb ⊢
              apply Prod.ext
              · linear_combination ha
              · linear_combination hb⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro ι₁ h₁ ι₂ h₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at h₁ h₂
            apply Prod.ext (h₁.2.1.trans h₂.2.1.symm)
            apply Prod.ext (h₁.2.2.trans h₂.2.2.symm)
            funext s t
            exact congrFun (congrArg Subtype.val (congrFun heq t)) s
          · intro f _
            let v : Fin m → U := fun s t => (f t).1 s
            refine ⟨(u, γ, v), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨⟨huP, ?_⟩, trivial⟩
              funext i
              apply Prod.ext <;> funext t
              · have := congrArg Prod.fst (congrFun (f t).2 i)
                dsimp only [aff, v, L, target] at this ⊢; linear_combination this
              · have := congrArg Prod.snd (congrFun (f t).2 i)
                dsimp only [aff, v, L, target] at this ⊢; linear_combination this
            · funext t; apply Subtype.ext; funext s; rfl
        rw [hbij_v, Fintype.card_pi]
        have hfac : ∀ t : Fin r,
            Fintype.card { v : Fin m → Fq // L v = target t } = Fintype.card (LinearMap.ker L) :=
          fun t => by rw [Fintype.card_subtype]; exact hker_card (target t)
        simp_rw [hfac]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_product, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
    · intro ι hι
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hι).2.1⟩,
         Finset.mem_univ _⟩
  rw [hcnt w₁, hcnt w₂]

/-- Marginal balance: if `pairNaming ν₁ ν₂` is `P`-balanced, then `ν₂` is `P`-balanced. -/
private lemma isBalanced_snd_of_pair {Fq : Type} [Field Fq] [Fintype Fq] {ℓ : ℕ}
    (dStar : ℕ) (r : ℕ → ℕ) (c : ℕ → ℕ) (m : ℕ)
    (P : Submodule Fq (Fin ℓ → Fq))
    (ν₁ ν₂ : ∀ h, Equiv.Perm (Fin (2 ^ h)) →
      ((Fin ℓ → (Fin (r h) → Fq)) × Fin (c h) × (Fin m → (Fin (r h) → Fq))) →
      (Fin dStar → (Fin (r h) → Fq) × (Fin (r h) → Fq)))
    (hbal : ∀ (h : ℕ) (π : Equiv.Perm (Fin (2 ^ h)))
        (ι₀ : (Fin ℓ → (Fin (r h) → Fq)) × Fin (c h) × (Fin m → (Fin (r h) → Fq)))
        (w₁ w₂ : Fin (2 * dStar) → (Fin (r h) → Fq) × (Fin (r h) → Fq)),
      (Finset.univ.filter fun ι =>
        (∀ t : Fin (r h), (fun j => ι.1 j t - ι₀.1 j t) ∈ P) ∧
        (fun k : Fin (2 * dStar) =>
          if hk : k.1 < dStar then ν₁ h π ι ⟨k.1, hk⟩ else ν₂ h π ι ⟨k.1 - dStar, by omega⟩) = w₁).card =
      (Finset.univ.filter fun ι =>
        (∀ t : Fin (r h), (fun j => ι.1 j t - ι₀.1 j t) ∈ P) ∧
        (fun k : Fin (2 * dStar) =>
          if hk : k.1 < dStar then ν₁ h π ι ⟨k.1, hk⟩ else ν₂ h π ι ⟨k.1 - dStar, by omega⟩) = w₂).card) :
    ∀ (h : ℕ) (π : Equiv.Perm (Fin (2 ^ h)))
      (ι₀ : (Fin ℓ → (Fin (r h) → Fq)) × Fin (c h) × (Fin m → (Fin (r h) → Fq)))
      (y₁ y₂ : Fin dStar → (Fin (r h) → Fq) × (Fin (r h) → Fq)),
      (Finset.univ.filter fun ι =>
        (∀ t : Fin (r h), (fun j => ι.1 j t - ι₀.1 j t) ∈ P) ∧ ν₂ h π ι = y₁).card =
      (Finset.univ.filter fun ι =>
        (∀ t : Fin (r h), (fun j => ι.1 j t - ι₀.1 j t) ∈ P) ∧ ν₂ h π ι = y₂).card := by
  intro h π ι₀ y₁ y₂
  let U := Fin (r h) → Fq
  let combine : (Fin dStar → U × U) → (Fin dStar → U × U) → (Fin (2 * dStar) → U × U) :=
    fun x y k => if hk : k.1 < dStar then x ⟨k.1, hk⟩ else y ⟨k.1 - dStar, by omega⟩
  have hsum : ∀ y : Fin dStar → U × U,
      (Finset.univ.filter fun ι =>
        (∀ t : Fin (r h), (fun j => ι.1 j t - ι₀.1 j t) ∈ P) ∧ ν₂ h π ι = y).card =
      ∑ x : Fin dStar → U × U,
        (Finset.univ.filter fun ι =>
          (∀ t : Fin (r h), (fun j => ι.1 j t - ι₀.1 j t) ∈ P) ∧
          combine (ν₁ h π ι) (ν₂ h π ι) = combine x y).card := by
    intro y
    rw [Finset.card_eq_sum_card_fiberwise (f := ν₁ h π) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1; ext ι
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hP, hy⟩, hx⟩
      exact ⟨hP, by rw [hx, hy]⟩
    · rintro ⟨hP, hcomb⟩
      refine ⟨⟨hP, ?_⟩, ?_⟩
      · funext j
        have := congrFun hcomb ⟨j.1 + dStar, by omega⟩
        have hnot : ¬ (j.1 + dStar < dStar) := by omega
        have hsub : (⟨j.1 + dStar - dStar, by omega⟩ : Fin dStar) = j := Fin.ext (by dsimp; omega)
        simpa [combine, hnot, hsub] using this
      · funext j
        have := congrFun hcomb ⟨j.1, by omega⟩
        simpa [combine, j.2] using this
  rw [hsum y₁, hsum y₂]
  refine Finset.sum_congr rfl fun x _ => hbal h π ι₀ (combine x y₁) (combine x y₂)

/-- Precomposing a `P`-balanced naming by a `P`-fiber-preserving permutation preserves `P`-balance. -/
private lemma isBalanced_comp_perm {Fq : Type} [Field Fq] [Fintype Fq] {ℓ r c m k : ℕ}
    (P : Submodule Fq (Fin ℓ → Fq))
    (σ : Equiv.Perm ((Fin ℓ → (Fin r → Fq)) × Fin c × (Fin m → (Fin r → Fq))))
    (hσ : ∀ ι, ∀ t : Fin r, (fun j => (σ ι).1 j t - ι.1 j t) ∈ P)
    (ν : ((Fin ℓ → (Fin r → Fq)) × Fin c × (Fin m → (Fin r → Fq))) →
      (Fin k → (Fin r → Fq) × (Fin r → Fq)))
    (hbal : ∀ (ι₀ : (Fin ℓ → (Fin r → Fq)) × Fin c × (Fin m → (Fin r → Fq))) w₁ w₂,
      (Finset.univ.filter fun ι : (Fin ℓ → (Fin r → Fq)) × Fin c × (Fin m → (Fin r → Fq)) =>
        (∀ t : Fin r, (fun j => ι.1 j t - ι₀.1 j t) ∈ P) ∧ ν ι = w₁).card =
      (Finset.univ.filter fun ι : (Fin ℓ → (Fin r → Fq)) × Fin c × (Fin m → (Fin r → Fq)) =>
        (∀ t : Fin r, (fun j => ι.1 j t - ι₀.1 j t) ∈ P) ∧ ν ι = w₂).card) :
    ∀ (ι₀ : (Fin ℓ → (Fin r → Fq)) × Fin c × (Fin m → (Fin r → Fq))) w₁ w₂,
      (Finset.univ.filter fun ι : (Fin ℓ → (Fin r → Fq)) × Fin c × (Fin m → (Fin r → Fq)) =>
        (∀ t : Fin r, (fun j => ι.1 j t - ι₀.1 j t) ∈ P) ∧ ν (σ⁻¹ ι) = w₁).card =
      (Finset.univ.filter fun ι : (Fin ℓ → (Fin r → Fq)) × Fin c × (Fin m → (Fin r → Fq)) =>
        (∀ t : Fin r, (fun j => ι.1 j t - ι₀.1 j t) ∈ P) ∧ ν (σ⁻¹ ι) = w₂).card := by
  intro ι₀ w₁ w₂
  have hσ_inv : ∀ ι, ∀ t : Fin r, (fun j => (σ⁻¹ ι).1 j t - ι.1 j t) ∈ P := by
    intro ι t
    have h1 := hσ (σ⁻¹ ι) t
    have h2 : σ (σ⁻¹ ι) = ι := by
      change σ (σ.symm ι) = ι; exact Equiv.apply_symm_apply σ ι
    rw [h2] at h1
    have hneg := P.neg_mem h1
    convert hneg using 1; funext j; simp
  have heq_card : ∀ w,
      (Finset.univ.filter fun ι =>
        (∀ t : Fin r, (fun j => ι.1 j t - ι₀.1 j t) ∈ P) ∧ ν (σ⁻¹ ι) = w).card =
      (Finset.univ.filter fun ι =>
        (∀ t : Fin r, (fun j => ι.1 j t - ι₀.1 j t) ∈ P) ∧ ν ι = w).card := by
    intro w
    refine Finset.card_bij (fun ι _ => σ⁻¹ ι) ?_ ?_ ?_
    · intro ι hι
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι ⊢
      refine ⟨fun t => ?_, hι.2⟩
      have hadd := P.add_mem (hσ_inv ι t) (hι.1 t)
      convert hadd using 1; funext j; simp only [Pi.add_apply]; ring
    · intro ι₁ _ ι₂ _ h; exact σ⁻¹.injective h
    · intro ι hι
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι
      refine ⟨σ ι, ?_, by change σ.symm (σ ι) = ι; exact Equiv.symm_apply_apply σ ι⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun t => ?_, ?_⟩
      · have hadd := P.add_mem (hσ ι t) (hι.1 t)
        convert hadd using 1; funext j; simp only [Pi.add_apply]; ring
      · have : σ⁻¹ (σ ι) = ι := by change σ.symm (σ ι) = ι; exact Equiv.symm_apply_apply σ ι
        rw [this]; exact hι.2
  rw [heq_card w₁, heq_card w₂]
  exact hbal ι₀ w₁ w₂

/-- Cardinality of any `P`-fiber (`finrank P = 2`) in `I_h` is `c_h * |U_h| ^ (m + 2)`. -/
private lemma plane_fiber_card {Fq : Type} [Field Fq] [Fintype Fq] {ℓ r c m : ℕ}
    (P : Submodule Fq (Fin ℓ → Fq)) (hP : Module.finrank Fq P = 2)
    (ι₀ : (Fin ℓ → (Fin r → Fq)) × Fin c × (Fin m → (Fin r → Fq))) :
    (Finset.univ.filter fun ι : (Fin ℓ → (Fin r → Fq)) × Fin c × (Fin m → (Fin r → Fq)) =>
      ∀ t : Fin r, (fun j => ι.1 j t - ι₀.1 j t) ∈ P).card =
      c * Fintype.card (Fin r → Fq) ^ (m + 2) := by
  let U := Fin r → Fq
  let I := (Fin ℓ → U) × Fin c × (Fin m → U)
  let eP : P ≃ₗ[Fq] Fq × Fq :=
    LinearEquiv.ofFinrankEq P (Fq × Fq) (by rw [hP, Module.finrank_prod, Module.finrank_self])
  have hbij :
      (Finset.univ.filter fun ι : I => ∀ t : Fin r, (fun j => ι.1 j t - ι₀.1 j t) ∈ P).card =
      Fintype.card ((Fin r → Fq × Fq) × Fin c × (Fin m → U)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun ι hι => (fun t => eP ⟨fun j => ι.1 j t - ι₀.1 j t, (Finset.mem_filter.mp hι).2 t⟩,
        ι.2.1, ι.2.2))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro ι₁ h₁ ι₂ h₂ heq
      have h1 : ∀ t, eP ⟨fun j => ι₁.1 j t - ι₀.1 j t, (Finset.mem_filter.mp h₁).2 t⟩ =
          eP ⟨fun j => ι₂.1 j t - ι₀.1 j t, (Finset.mem_filter.mp h₂).2 t⟩ :=
        congrFun (congrArg Prod.fst heq)
      have hγ : ι₁.2.1 = ι₂.2.1 := congrArg (fun p => p.2.1) heq
      have hv : ι₁.2.2 = ι₂.2.2 := congrArg (fun p => p.2.2) heq
      apply Prod.ext
      · funext j t
        have := congrFun (congrArg Subtype.val (eP.injective (h1 t))) j
        exact sub_left_inj.mp this
      · exact Prod.ext hγ hv
    · rintro ⟨w, γ, v⟩ _
      let ι : I := (fun j t => ι₀.1 j t + (eP.symm (w t)).1 j, γ, v)
      refine ⟨ι, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro t
        have hsub : (fun j => ι.1 j t - ι₀.1 j t) = (eP.symm (w t)).1 := by funext j; simp [ι]
        rw [hsub]; exact (eP.symm (w t)).2
      · apply Prod.ext
        · funext t
          have hmem : (fun j => ι.1 j t - ι₀.1 j t) ∈ P := by
            have hsub : (fun j => ι.1 j t - ι₀.1 j t) = (eP.symm (w t)).1 := by funext j; simp [ι]
            rw [hsub]; exact (eP.symm (w t)).2
          have hsub : (⟨fun j => ι.1 j t - ι₀.1 j t, hmem⟩ : P) = eP.symm (w t) := by
            apply Subtype.ext; funext j; simp [ι]
          dsimp only
          rw [hsub, LinearEquiv.apply_symm_apply]
        · rfl
  rw [hbij, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
  ring

/-! Named wrappers for the address space `I_h`, `K_V`, balance, and feasibility (definitionally
equal to the `let`-bindings in `SimpleOmega94.address_group_fixed_point`). Keeping `addrDStar`,
`addrM`, `addrR0`, `addrR`, `addrC` as `def` prevents huge numeric/conditional unfolding during
typeclass search and `iterMid` recursion, while keeping `addrU`, `addrI`, `addrSameFiber`,
`addrIsBalanced`, `addrPairNaming` as `abbrev` avoids duplicate `Fintype` instances. -/

private def addrDStar : ℕ := 50000
private def addrM : ℕ := 6 * addrDStar

private lemma addrDStar_eq : addrDStar = 50000 := rfl
private lemma addrM_eq : addrM = 6 * addrDStar := rfl
private lemma addrDStar_pos : 1 ≤ addrDStar := by rw [addrDStar_eq]; omega
private lemma addrM_pos : 1 ≤ addrM := by rw [addrM_eq, addrDStar_eq]; omega
private lemma four_mul_addrDStar_le_addrM : 2 * (2 * addrDStar) ≤ addrM := by
  rw [addrM_eq]; omega

private def addrR0 (Fq : Type) [Fintype Fq] (ℓ h : ℕ) : ℕ :=
  Nat.log (Fintype.card Fq) (2 ^ h) / (ℓ + addrM)

private def addrR (Fq : Type) [Fintype Fq] (ℓ h : ℕ) : ℕ :=
  if 100 * ℓ ^ 2 ≤ Fintype.card Fq ^ (addrM * addrR0 Fq ℓ h) then addrR0 Fq ℓ h else 0

private abbrev addrU (Fq : Type) [Fintype Fq] (ℓ h : ℕ) : Type :=
  Fin (addrR Fq ℓ h) → Fq

private def addrC (Fq : Type) [Fintype Fq] (ℓ h : ℕ) : ℕ :=
  if 100 * ℓ ^ 2 ≤ Fintype.card Fq ^ (addrM * addrR0 Fq ℓ h) then
    2 * ((2 ^ h + Fintype.card (addrU Fq ℓ h) ^ (ℓ + addrM) - 1) /
      Fintype.card (addrU Fq ℓ h) ^ (ℓ + addrM))
  else 2 * 2 ^ h

private abbrev addrI (Fq : Type) [Fintype Fq] (ℓ h : ℕ) : Type :=
  (Fin ℓ → addrU Fq ℓ h) × Fin (addrC Fq ℓ h) × (Fin addrM → addrU Fq ℓ h)

private abbrev addrSameFiber (Fq : Type) [Field Fq] [Fintype Fq] (ℓ h : ℕ)
    (V : Submodule Fq (Fin ℓ → Fq)) (ι ι' : addrI Fq ℓ h) : Prop :=
  ∀ t : Fin (addrR Fq ℓ h), (fun j => ι'.1 j t - ι.1 j t) ∈ V

private abbrev addrKSet (Fq : Type) [Field Fq] [Fintype Fq] (ℓ : ℕ)
    (G : Subgroup (∀ h : ℕ, Equiv.Perm (Fin (2 ^ h)) → Equiv.Perm (addrI Fq ℓ h)))
    (V : Submodule Fq (Fin ℓ → Fq)) : Set G :=
  { g : G | ∀ h π ι, addrSameFiber Fq ℓ h V ι (g.1 h π ι) }

private abbrev addrIsBalanced (Fq : Type) [Field Fq] [Fintype Fq] (ℓ : ℕ)
    (P : Submodule Fq (Fin ℓ → Fq)) (k : ℕ)
    (ν : ∀ h, Equiv.Perm (Fin (2 ^ h)) → addrI Fq ℓ h → (Fin k → addrU Fq ℓ h × addrU Fq ℓ h)) :
    Prop :=
  ∀ (h : ℕ) (π : Equiv.Perm (Fin (2 ^ h))) (ι₀ : addrI Fq ℓ h)
    (w₁ w₂ : Fin k → addrU Fq ℓ h × addrU Fq ℓ h),
    (Finset.univ.filter fun ι : addrI Fq ℓ h => addrSameFiber Fq ℓ h P ι₀ ι ∧ ν h π ι = w₁).card =
    (Finset.univ.filter fun ι : addrI Fq ℓ h => addrSameFiber Fq ℓ h P ι₀ ι ∧ ν h π ι = w₂).card

private abbrev addrPairNaming (Fq : Type) [Fintype Fq] (ℓ : ℕ)
    (ν₁ ν₂ : ∀ h, Equiv.Perm (Fin (2 ^ h)) → addrI Fq ℓ h →
      (Fin addrDStar → addrU Fq ℓ h × addrU Fq ℓ h)) :
    ∀ h, Equiv.Perm (Fin (2 ^ h)) → addrI Fq ℓ h →
      (Fin (2 * addrDStar) → addrU Fq ℓ h × addrU Fq ℓ h) :=
  fun h π ι k =>
    if hk : k.1 < addrDStar then ν₁ h π ι ⟨k.1, hk⟩
    else ν₂ h π ι ⟨k.1 - addrDStar, by omega⟩

private lemma addrKSet_one {Fq : Type} [Field Fq] [Fintype Fq] {ℓ : ℕ}
    {G : Subgroup (∀ h : ℕ, Equiv.Perm (Fin (2 ^ h)) → Equiv.Perm (addrI Fq ℓ h))}
    (V : Submodule Fq (Fin ℓ → Fq)) : (1 : G) ∈ addrKSet Fq ℓ G V := by
  intro h π ι t
  have : (fun j => ((1 : G).1 h π ι).1 j t - ι.1 j t) = 0 := by funext j; simp
  rw [this]; exact V.zero_mem

private lemma addrKSet_mul {Fq : Type} [Field Fq] [Fintype Fq] {ℓ : ℕ}
    {G : Subgroup (∀ h : ℕ, Equiv.Perm (Fin (2 ^ h)) → Equiv.Perm (addrI Fq ℓ h))}
    (V : Submodule Fq (Fin ℓ → Fq)) {g₁ g₂ : G}
    (h₁ : g₁ ∈ addrKSet Fq ℓ G V) (h₂ : g₂ ∈ addrKSet Fq ℓ G V) :
    g₁ * g₂ ∈ addrKSet Fq ℓ G V := by
  intro h π ι t
  have hadd := V.add_mem (h₁ h π (g₂.1 h π ι) t) (h₂ h π ι t)
  convert hadd using 1; funext j; simp [Equiv.Perm.mul_apply]

private lemma addrKSet_inv {Fq : Type} [Field Fq] [Fintype Fq] {ℓ : ℕ}
    {G : Subgroup (∀ h : ℕ, Equiv.Perm (Fin (2 ^ h)) → Equiv.Perm (addrI Fq ℓ h))}
    (V : Submodule Fq (Fin ℓ → Fq)) {g : G} (hg : g ∈ addrKSet Fq ℓ G V) :
    g⁻¹ ∈ addrKSet Fq ℓ G V := by
  intro h π ι t
  have h1 := hg h π ((g.1 h π)⁻¹ ι) t
  have h2 : g.1 h π ((g.1 h π)⁻¹ ι) = ι := by
    change (g.1 h π) ((g.1 h π).symm ι) = ι; exact Equiv.apply_symm_apply _ _
  rw [h2] at h1
  have hneg := V.neg_mem h1
  convert hneg using 1; funext j; simp

private lemma addrKSet_mono {Fq : Type} [Field Fq] [Fintype Fq] {ℓ : ℕ}
    {G : Subgroup (∀ h : ℕ, Equiv.Perm (Fin (2 ^ h)) → Equiv.Perm (addrI Fq ℓ h))}
    {V W : Submodule Fq (Fin ℓ → Fq)} (hVW : V ≤ W) :
    addrKSet Fq ℓ G V ⊆ addrKSet Fq ℓ G W :=
  fun _ hg h π ι t => hVW (hg h π ι t)

/-- If a permutation family `τ` moves `< 2 * |U_h| ^ addrM` elements on every `P`-fiber
(and is the identity when `addrR Fq ℓ h = 0`), then its worst-case fractional support tends to `0`. -/
private lemma vanishing_support_of_plane_fiber_bound
    (Fq : Type) [Field Fq] [Fintype Fq] (hq : 1000 ≤ Fintype.card Fq)
    (ℓ : ℕ) (_hℓ : 3 ≤ ℓ)
    (P : Submodule Fq (Fin ℓ → Fq)) (hP : Module.finrank Fq P = 2)
    (τ : ∀ h, Equiv.Perm (Fin (2 ^ h)) → Equiv.Perm (addrI Fq ℓ h))
    (hbound : ∀ h π ι₀,
      (Finset.univ.filter fun ι : addrI Fq ℓ h =>
        addrSameFiber Fq ℓ h P ι₀ ι ∧ τ h π ι ≠ ι).card <
        2 * Fintype.card (addrU Fq ℓ h) ^ addrM)
    (hzero : ∀ h, addrR Fq ℓ h = 0 → ∀ π ι, τ h π ι = ι) :
    Tendsto (fun h : ℕ =>
      sSup { t : ℝ | ∃ π : Equiv.Perm (Fin (2 ^ h)),
        t = ((Finset.univ.filter fun ι : addrI Fq ℓ h => τ h π ι ≠ ι).card : ℝ) /
          (Fintype.card (addrI Fq ℓ h) : ℝ) })
      atTop (𝓝 0) := by
  let q : ℕ := Fintype.card Fq
  have haddr_c_pos : ∀ h : ℕ, 1 ≤ addrC Fq ℓ h := by
    intro h
    have hbounds := addr_size_bounds q ℓ addrDStar h hq
    have hcardU : Fintype.card (addrU Fq ℓ h) = q ^ addrR Fq ℓ h := by
      simp [addrU, q]
    have hch_eq : addrC Fq ℓ h =
        if 100 * ℓ ^ 2 ≤ q ^ (addrM * addrR0 Fq ℓ h) then
          2 * ((2 ^ h + (q ^ addrR Fq ℓ h) ^ (ℓ + addrM) - 1) / (q ^ addrR Fq ℓ h) ^ (ℓ + addrM))
        else 2 * 2 ^ h := by
      change (if 100 * ℓ ^ 2 ≤ q ^ (addrM * addrR0 Fq ℓ h) then
        2 * ((2 ^ h + Fintype.card (addrU Fq ℓ h) ^ (ℓ + addrM) - 1) /
          Fintype.card (addrU Fq ℓ h) ^ (ℓ + addrM))
        else 2 * 2 ^ h) = _
      rw [hcardU]
    have hge : 2 * 2 ^ h ≤ addrC Fq ℓ h * (q ^ addrR Fq ℓ h) ^ (ℓ + addrM) := by
      rw [hch_eq]
      exact hbounds.1
    by_contra hc0; push Not at hc0
    have hc0' : addrC Fq ℓ h = 0 := by omega
    rw [hc0', zero_mul] at hge
    have h2h : 0 < 2 ^ h := by positivity
    omega
  -- Uniform fractional support bound for every `h, π`
  have hfrac : ∀ (h : ℕ) (π : Equiv.Perm (Fin (2 ^ h))),
      ((Finset.univ.filter fun ι : addrI Fq ℓ h => τ h π ι ≠ ι).card : ℝ) /
          (Fintype.card (addrI Fq ℓ h) : ℝ) ≤
        if addrR Fq ℓ h = 0 then 0
        else (2 : ℝ) / ((addrC Fq ℓ h : ℝ) * (Fintype.card (addrU Fq ℓ h) : ℝ) ^ 2) := by
    intro h π
    by_cases hr0 : addrR Fq ℓ h = 0
    · rw [if_pos hr0]
      have hemp : (Finset.univ.filter fun ι : addrI Fq ℓ h => τ h π ι ≠ ι) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ι _; push Not; exact hzero h hr0 π ι
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    · rw [if_neg hr0]
      have hcardU_pos : (0 : ℝ) < (Fintype.card (addrU Fq ℓ h) : ℝ) := by
        have : Nonempty (addrU Fq ℓ h) := ⟨fun _ => 0⟩
        exact_mod_cast Fintype.card_pos (α := addrU Fq ℓ h)
      have hc_pos : (0 : ℝ) < (addrC Fq ℓ h : ℝ) := by
        have : 0 < addrC Fq ℓ h := lt_of_lt_of_le Nat.zero_lt_one (haddr_c_pos h)
        exact_mod_cast this
      have hcardI_eq : Fintype.card (addrI Fq ℓ h) =
          addrC Fq ℓ h * Fintype.card (addrU Fq ℓ h) ^ (ℓ + addrM) := by
        simp only [addrI, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_add]; ring
      have hcardI_pos : (0 : ℝ) < (Fintype.card (addrI Fq ℓ h) : ℝ) := by
        rw [hcardI_eq]; push_cast; positivity
      -- Partition `addrI Fq ℓ h` by quotient projection
      let Q := Fin (addrR Fq ℓ h) → ((Fin ℓ → Fq) ⧸ P)
      let projQ : addrI Fq ℓ h → Q := fun ι t => Submodule.mkQ P (fun j => ι.1 j t)
      have hsame_iff : ∀ ι₀ ι : addrI Fq ℓ h, addrSameFiber Fq ℓ h P ι₀ ι ↔ projQ ι = projQ ι₀ := by
        intro ι₀ ι
        constructor
        · intro hF; funext t
          dsimp only [projQ]
          rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
          exact hF t
        · intro hQ t
          have := congrFun hQ t
          dsimp only [projQ] at this
          rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at this
          exact this
      have hsupp_sum :
          ((Finset.univ.filter fun ι : addrI Fq ℓ h => τ h π ι ≠ ι).card : ℝ) ≤
          ((2 : ℝ) / ((addrC Fq ℓ h : ℝ) * (Fintype.card (addrU Fq ℓ h) : ℝ) ^ 2)) *
            (Fintype.card (addrI Fq ℓ h) : ℝ) := by
        have h1 : (Finset.univ.filter fun ι : addrI Fq ℓ h => τ h π ι ≠ ι).card =
            ∑ y : Q, ((Finset.univ.filter fun ι : addrI Fq ℓ h => τ h π ι ≠ ι).filter
              fun ι => projQ ι = y).card :=
          Finset.card_eq_sum_card_fiberwise (f := projQ) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)
        have h2 : Fintype.card (addrI Fq ℓ h) =
            ∑ y : Q, (Finset.univ.filter fun ι : addrI Fq ℓ h => projQ ι = y).card := by
          rw [← Finset.card_univ]
          exact Finset.card_eq_sum_card_fiberwise (f := projQ) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)
        rw [h1, h2, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hne : (Finset.univ.filter fun ι : addrI Fq ℓ h => projQ ι = y).Nonempty
        · rcases hne with ⟨ι₀, hι₀⟩
          have hy : projQ ι₀ = y := (Finset.mem_filter.mp hι₀).2
          have hFcard : (Finset.univ.filter fun ι : addrI Fq ℓ h => projQ ι = y).card =
              addrC Fq ℓ h * Fintype.card (addrU Fq ℓ h) ^ (addrM + 2) := by
            rw [← plane_fiber_card P hP ι₀]
            congr 1; ext ι
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hy, ← hsame_iff ι₀ ι]
          have hSlt : ((Finset.univ.filter fun ι : addrI Fq ℓ h => τ h π ι ≠ ι).filter
              fun ι => projQ ι = y).card < 2 * Fintype.card (addrU Fq ℓ h) ^ addrM := by
            have heq : ((Finset.univ.filter fun ι : addrI Fq ℓ h => τ h π ι ≠ ι).filter
                fun ι => projQ ι = y) =
                (Finset.univ.filter fun ι : addrI Fq ℓ h =>
                  addrSameFiber Fq ℓ h P ι₀ ι ∧ τ h π ι ≠ ι) := by
              ext ι
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [← hy, ← hsame_iff ι₀ ι, and_comm]
            rw [heq]; exact hbound h π ι₀
          have hSle : (((Finset.univ.filter fun ι : addrI Fq ℓ h => τ h π ι ≠ ι).filter
              fun ι => projQ ι = y).card : ℝ) ≤
              (2 : ℝ) * (Fintype.card (addrU Fq ℓ h) : ℝ) ^ addrM := by
            exact_mod_cast le_of_lt hSlt
          rw [hFcard]; push_cast
          have halg : (2 : ℝ) / ((addrC Fq ℓ h : ℝ) * (Fintype.card (addrU Fq ℓ h) : ℝ) ^ 2) *
              ((addrC Fq ℓ h : ℝ) * (Fintype.card (addrU Fq ℓ h) : ℝ) ^ (addrM + 2)) =
              (2 : ℝ) * (Fintype.card (addrU Fq ℓ h) : ℝ) ^ addrM := by
            rw [pow_add]; field_simp [hc_pos.ne', hcardU_pos.ne']
          rw [halg]; exact hSle
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          have hsub : ((Finset.univ.filter fun ι : addrI Fq ℓ h => τ h π ι ≠ ι).filter
              fun ι => projQ ι = y) ⊆
              (Finset.univ.filter fun ι : addrI Fq ℓ h => projQ ι = y) := by
            intro ι hι; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hι).2⟩
          rw [hne, Finset.subset_empty] at hsub
          rw [hsub, hne, Finset.card_empty, Nat.cast_zero, mul_zero]
      exact (div_le_iff₀ hcardI_pos).mpr hsupp_sum
  -- Show the `sSup` tends to `0` as `h → ∞`
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by
    have : 2 ≤ q := by omega
    exact_mod_cast this
  have hexR : ∃ R : ℕ, 100 * ℓ ^ 2 ≤ q ^ (addrM * R) ∧ (2 : ℝ) / ((q : ℝ) ^ (2 * R)) < ε := by
    have htend : Tendsto (fun R : ℕ => (2 : ℝ) / ((q : ℝ) ^ (2 * R))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℕ => ((q : ℝ) ^ 2) ^ R) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by nlinarith)
      have h2 : Tendsto (fun R : ℕ => (2 : ℝ) / (((q : ℝ) ^ 2) ^ R)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop h1
      simpa [pow_mul] using h2
    rcases (Metric.tendsto_atTop.mp htend) ε hε with ⟨R₁, hR₁⟩
    let R := max R₁ (100 * ℓ ^ 2 + 1)
    refine ⟨R, ?_, ?_⟩
    · have hRge : 100 * ℓ ^ 2 ≤ R := le_trans (by omega) (le_max_right R₁ _)
      have h1 : R ≤ addrM * R := Nat.le_mul_of_pos_left R addrM_pos
      have h2 : addrM * R < 2 ^ (addrM * R) := Nat.lt_two_pow_self
      have h3 : 2 ^ (addrM * R) ≤ q ^ (addrM * R) := Nat.pow_le_pow_left (by omega) _
      omega
    · have h := hR₁ R (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
  rcases hexR with ⟨R, hR1, hR2⟩
  refine ⟨q ^ (R * (ℓ + addrM)), fun h hh => ?_⟩
  have hH : q ^ (R * (ℓ + addrM)) ≤ 2 ^ h :=
    le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) hh)
  have hlog : R * (ℓ + addrM) ≤ Nat.log q (2 ^ h) :=
    (Nat.le_log_iff_pow_le (by omega) (by positivity)).mpr hH
  have hr0_ge : R ≤ addrR0 Fq ℓ h := by
    change R ≤ Nat.log q (2 ^ h) / (ℓ + addrM)
    exact (Nat.le_div_iff_mul_le (Nat.add_pos_right ℓ addrM_pos)).mpr hlog
  have hcond : 100 * ℓ ^ 2 ≤ q ^ (addrM * addrR0 Fq ℓ h) :=
    le_trans hR1 (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left addrM hr0_ge))
  have hr_eq : addrR Fq ℓ h = addrR0 Fq ℓ h := by
    change (if 100 * ℓ ^ 2 ≤ q ^ (addrM * addrR0 Fq ℓ h) then addrR0 Fq ℓ h else 0) = _
    exact if_pos hcond
  have hr_ne0 : addrR Fq ℓ h ≠ 0 := by
    intro h0
    rw [hr_eq] at h0
    rw [h0, mul_zero, pow_zero] at hcond
    have : 100 * ℓ ^ 2 ≥ 900 := by nlinarith
    omega
  set S : Set ℝ := { t : ℝ | ∃ π : Equiv.Perm (Fin (2 ^ h)),
    t = ((Finset.univ.filter fun ι : addrI Fq ℓ h => τ h π ι ≠ ι).card : ℝ) /
      (Fintype.card (addrI Fq ℓ h) : ℝ) }
  have hSne : S.Nonempty := ⟨_, 1, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro _ ⟨π, rfl⟩
    have hcard_le : ((Finset.univ.filter fun ι : addrI Fq ℓ h => τ h π ι ≠ ι).card : ℝ) ≤
        (Fintype.card (addrI Fq ℓ h) : ℝ) := by
      exact_mod_cast Finset.card_filter_le Finset.univ _
    have hpos : (0 : ℝ) ≤ (Fintype.card (addrI Fq ℓ h) : ℝ) := by positivity
    by_cases h0 : (Fintype.card (addrI Fq ℓ h) : ℝ) = 0
    · rw [h0, div_zero]; norm_num
    · exact (div_le_one (lt_of_le_of_ne hpos (Ne.symm h0))).mpr hcard_le
  have hSnonneg : 0 ≤ sSup S := by
    rcases hSne with ⟨_, π₀, rfl⟩
    exact le_trans (by positivity) (le_csSup hSbdd ⟨π₀, rfl⟩)
  have hSle : sSup S ≤ (2 : ℝ) / ((q : ℝ) ^ (2 * R)) := by
    refine csSup_le hSne ?_
    rintro _ ⟨π, rfl⟩
    have hf := hfrac h π
    rw [if_neg hr_ne0] at hf
    have hcardU : (Fintype.card (addrU Fq ℓ h) : ℝ) = (q : ℝ) ^ addrR0 Fq ℓ h := by
      simp [addrU, q, hr_eq]
    have hc_ge1 : (1 : ℝ) ≤ (addrC Fq ℓ h : ℝ) := by exact_mod_cast haddr_c_pos h
    have hdenom : (q : ℝ) ^ (2 * R) ≤ (addrC Fq ℓ h : ℝ) * (Fintype.card (addrU Fq ℓ h) : ℝ) ^ 2 := by
      rw [hcardU, ← pow_mul, mul_comm (addrR0 Fq ℓ h) 2]
      have hpow : (q : ℝ) ^ (2 * R) ≤ (q : ℝ) ^ (2 * addrR0 Fq ℓ h) :=
        pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left 2 hr0_ge)
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (q : ℝ)) (2 * addrR0 Fq ℓ h)]
    exact le_trans hf (div_le_div_of_nonneg_left (by norm_num) (by positivity) hdenom)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hSnonneg]
  exact lt_of_le_of_lt hSle hR2

/-- Bundled feasibility closure axioms on a fixed plane `P`. -/
private structure PlaneFeas (Fq : Type) [Field Fq] [Fintype Fq] (ℓ : ℕ)
    (G : Subgroup (∀ h : ℕ, Equiv.Perm (Fin (2 ^ h)) → Equiv.Perm (addrI Fq ℓ h)))
    (P : Sub2 Fq ℓ) where
  FeasP : ∀ (k : ℕ),
    (∀ h, Equiv.Perm (Fin (2 ^ h)) → addrI Fq ℓ h → (Fin k → addrU Fq ℓ h × addrU Fq ℓ h)) → Prop
  hA : ∀ (πP : (Fin ℓ → Fq) →ₗ[Fq] Fq × Fq), (∀ v ∈ P.1, πP v = 0 → v = 0) →
    ∀ (k : ℕ) (A : Fin k → (Fin addrM → Fq) →ₗ[Fq] Fq × Fq),
      let aff : ∀ h, Equiv.Perm (Fin (2 ^ h)) → addrI Fq ℓ h →
          (Fin k → addrU Fq ℓ h × addrU Fq ℓ h) :=
        fun _ _ ι i =>
          (fun t => (πP (fun j => ι.1 j t)).1 + (A i (fun s => ι.2.2 s t)).1,
           fun t => (πP (fun j => ι.1 j t)).2 + (A i (fun s => ι.2.2 s t)).2)
      addrIsBalanced Fq ℓ P.1 k aff → FeasP k aff
  hB : ∀ k ν g, g ∈ addrKSet Fq ℓ G P.1 → FeasP k ν →
    FeasP k (fun h π ι => ν h π ((g.1 h π)⁻¹ ι))
  hC : ∀ k, k = 1 ∨ k = 2 * addrDStar → ∀ ν₁ ν₂,
    addrIsBalanced Fq ℓ P.1 k ν₁ → addrIsBalanced Fq ℓ P.1 k ν₂ →
    FeasP k ν₁ → FeasP k ν₂ →
    ∃ g ∈ addrKSet Fq ℓ G P.1, ∀ h π ι, ν₂ h π ι = ν₁ h π ((g.1 h π)⁻¹ ι)
  hD : ∀ ν₁ ν₂,
    addrIsBalanced Fq ℓ P.1 addrDStar ν₁ → addrIsBalanced Fq ℓ P.1 addrDStar ν₂ →
    FeasP addrDStar ν₁ → FeasP addrDStar ν₂ →
    ∃ lam₁ lam₂,
      addrIsBalanced Fq ℓ P.1 (2 * addrDStar) (addrPairNaming Fq ℓ ν₁ lam₁) ∧
      addrIsBalanced Fq ℓ P.1 (2 * addrDStar) (addrPairNaming Fq ℓ ν₂ lam₂) ∧
      FeasP (2 * addrDStar) (addrPairNaming Fq ℓ ν₁ lam₁) ∧
      FeasP (2 * addrDStar) (addrPairNaming Fq ℓ ν₂ lam₂) ∧
      FeasP addrDStar lam₁ ∧ FeasP addrDStar lam₂ ∧
      ∀ h π ι₀, (Finset.univ.filter fun ι : addrI Fq ℓ h =>
        addrSameFiber Fq ℓ h P.1 ι₀ ι ∧ lam₁ h π ι ≠ lam₂ h π ι).card <
          2 * Fintype.card (addrU Fq ℓ h) ^ addrM
  hE : ∀ lam₁ lam₂,
    addrIsBalanced Fq ℓ P.1 addrDStar lam₁ → addrIsBalanced Fq ℓ P.1 addrDStar lam₂ →
    FeasP addrDStar lam₁ → FeasP addrDStar lam₂ →
    (∀ h π ι₀, (Finset.univ.filter fun ι : addrI Fq ℓ h =>
      addrSameFiber Fq ℓ h P.1 ι₀ ι ∧ lam₁ h π ι ≠ lam₂ h π ι).card <
        2 * Fintype.card (addrU Fq ℓ h) ^ addrM) →
    ∃ τ ∈ addrKSet Fq ℓ G P.1,
      (∀ h π ι, lam₂ h π ι = lam₁ h π ((τ.1 h π)⁻¹ ι)) ∧
      (∀ h π ι, lam₁ h π ι = lam₂ h π ι → τ.1 h π ι = ι)

/-- Every vanishing-support element of `G` fixes the entire closed convex hull `orbitHull x`. -/
private lemma vanishing_fixes_orbitHull
    {Fq : Type} [Field Fq] [Fintype Fq] {ℓ : ℕ}
    {G : Subgroup (∀ h : ℕ, Equiv.Perm (Fin (2 ^ h)) → Equiv.Perm (addrI Fq ℓ h))}
    {Y : Type} [MetricSpace Y] [SquaredMidpointSpace Y]
    [MulAction G Y] (hiso : ∀ (g : G) (y₁ y₂ : Y), dist (g • y₁) (g • y₂) = dist y₁ y₂)
    (x : Y)
    (hvan : ∀ (g : G),
      Tendsto (fun h : ℕ =>
        sSup { t : ℝ | ∃ π : Equiv.Perm (Fin (2 ^ h)),
          t = ((Finset.univ.filter fun ι : addrI Fq ℓ h => g.1 h π ι ≠ ι).card : ℝ) /
            (Fintype.card (addrI Fq ℓ h) : ℝ) })
        atTop (𝓝 0) →
      g • x = x)
    (g : G)
    (hg : Tendsto (fun h : ℕ =>
      sSup { t : ℝ | ∃ π : Equiv.Perm (Fin (2 ^ h)),
        t = ((Finset.univ.filter fun ι : addrI Fq ℓ h => g.1 h π ι ≠ ι).card : ℝ) /
          (Fintype.card (addrI Fq ℓ h) : ℝ) })
      atTop (𝓝 0)) :
    ∀ y ∈ orbitHull (G := G) x, g • y = y := by
  refine fixes_orbitHull_of_fixes_orbit hiso x g fun u => ?_
  have hconj_supp : ∀ (h : ℕ) (π : Equiv.Perm (Fin (2 ^ h))),
      (Finset.univ.filter fun ι : addrI Fq ℓ h => (u⁻¹ * g * u).1 h π ι ≠ ι).card =
      (Finset.univ.filter fun ι : addrI Fq ℓ h => g.1 h π ι ≠ ι).card := by
    intro h π
    refine Finset.card_bij (fun ι _ => u.1 h π ι) ?_ ?_ ?_
    · intro ι hι
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι ⊢
      intro heq
      apply hι
      change ((u.1 h π)⁻¹ (g.1 h π (u.1 h π ι))) = ι
      rw [heq]
      change (u.1 h π).symm (u.1 h π ι) = ι
      exact Equiv.symm_apply_apply _ _
    · intro ι₁ _ ι₂ _ heq; exact (u.1 h π).injective heq
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨(u.1 h π)⁻¹ j, ?_,
        by change (u.1 h π) ((u.1 h π).symm j) = j; exact Equiv.apply_symm_apply _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro heq
      apply hj
      have h1 : (u.1 h π) ((u.1 h π)⁻¹ j) = j := by
        change (u.1 h π) ((u.1 h π).symm j) = j; exact Equiv.apply_symm_apply _ _
      change (u.1 h π)⁻¹ (g.1 h π ((u.1 h π) ((u.1 h π)⁻¹ j))) = (u.1 h π)⁻¹ j at heq
      rw [h1] at heq
      exact (u.1 h π)⁻¹.injective heq
  have hconj_eq : (u⁻¹ * g * u) • x = x := by
    apply hvan (u⁻¹ * g * u)
    have hfun : (fun h : ℕ =>
        sSup { t : ℝ | ∃ π : Equiv.Perm (Fin (2 ^ h)),
          t = ((Finset.univ.filter fun ι : addrI Fq ℓ h =>
              (u⁻¹ * g * u).1 h π ι ≠ ι).card : ℝ) / (Fintype.card (addrI Fq ℓ h) : ℝ) }) =
        (fun h : ℕ =>
        sSup { t : ℝ | ∃ π : Equiv.Perm (Fin (2 ^ h)),
          t = ((Finset.univ.filter fun ι : addrI Fq ℓ h =>
              g.1 h π ι ≠ ι).card : ℝ) / (Fintype.card (addrI Fq ℓ h) : ℝ) }) := by
      funext h; congr 1; ext t
      change (∃ π, _) ↔ (∃ π, _)
      constructor <;> rintro ⟨π, rfl⟩ <;> exact ⟨π, by rw [hconj_supp]⟩
    rw [hfun]; exact hg
  have h1 : u • ((u⁻¹ * g * u) • x) = u • x := congrArg (u • ·) hconj_eq
  simpa [mul_smul, mul_assoc] using h1

/-- Incidence energy bound `(1 - q^{-1/2})(A + B) ≤ e_P` for the `(I2)` placement on `FQ × FQ`. -/
private lemma plane_I2_energy_bound
    {Fq FQ : Type} [Field Fq] [Fintype Fq] [Field FQ] [Fintype FQ] [Algebra Fq FQ]
    {ℓ m : ℕ} (hm : 1 ≤ m) (hfinFQ : Module.finrank Fq FQ = m)
    [Fintype (Sub1 Fq ℓ)] (P : Sub2 Fq ℓ)
    (eDir : Fq ⊕ Unit ≃ { L : Sub1 Fq ℓ // L.1 ≤ P.1 })
    {Y : Type} [MetricSpace Y] [SquaredMidpointSpace Y] (hInc : IsIncidenceSpace Fq Y)
    (y0 : Y) (yL : Sub1 Fq ℓ → Y)
    (px : FQ × FQ → Y) (ly : (Fq × FQ) ⊕ FQ → Y)
    (hinc_dist : ∀ (ab : FQ × FQ) (l : (Fq × FQ) ⊕ FQ),
      (match l with
        | Sum.inl (s, b) => ab.2 = algebraMap Fq FQ s * ab.1 + b
        | Sum.inr b => ab.1 = b) →
      dist (px ab) (ly l) =
        match l with
        | Sum.inl (s, _) => dist y0 (yL (eDir (Sum.inl s)).1)
        | Sum.inr _ => dist y0 (yL (eDir (Sum.inr ())).1)) :
    let b₀ : Y := unifBary px
    let A : ℝ := (∑ ab : FQ × FQ, dist b₀ (px ab) ^ 2) / (Fintype.card (FQ × FQ) : ℝ)
    let B : ℝ := (∑ l : (Fq × FQ) ⊕ FQ, dist b₀ (ly l) ^ 2) / (Fintype.card ((Fq × FQ) ⊕ FQ) : ℝ)
    let sub1P : Finset (Sub1 Fq ℓ) := Finset.univ.filter fun L : Sub1 Fq ℓ => L.1 ≤ P.1
    let eP : ℝ := (∑ L ∈ sub1P, dist y0 (yL L) ^ 2) / ((Fintype.card Fq + 1 : ℕ) : ℝ)
    (1 - (Fintype.card Fq : ℝ) ^ (-(1 / 2 : ℝ))) * (A + B) ≤ eP := by
  intro b₀ A B sub1P eP
  let q := Fintype.card Fq
  let Q := Fintype.card FQ
  let inc : (FQ × FQ) → ((Fq × FQ) ⊕ FQ) → Prop := fun ab l =>
    match l with
    | Sum.inl (s, b) => ab.2 = algebraMap Fq FQ s * ab.1 + b
    | Sum.inr b => ab.1 = b
  have hI2 := hInc.2 m hm FQ hfinFQ px ly b₀ (unifBary_min px)
  dsimp only at hI2
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast Fintype.card_pos (α := FQ)
  have hq1pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hline_pts : ∀ l : (Fq × FQ) ⊕ FQ,
      (Finset.univ.filter fun ab : FQ × FQ => inc ab l).card = Q := by
    rintro (⟨s, b⟩ | b)
    · dsimp only [Q]; rw [← Finset.card_univ (α := FQ)]
      refine Finset.card_bij (fun ab _ => ab.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro ab₁ h₁ ab₂ h₂ ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, inc] at h₁ h₂
        exact Prod.ext ha (by rw [h₁, h₂, ha])
      · intro a _
        exact ⟨(a, algebraMap Fq FQ s * a + b), by simp [inc], rfl⟩
    · dsimp only [Q]; rw [← Finset.card_univ (α := FQ)]
      refine Finset.card_bij (fun ab _ => ab.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro ab₁ h₁ ab₂ h₂ hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, inc] at h₁ h₂
        exact Prod.ext (h₁.trans h₂.symm) hb
      · intro a _
        exact ⟨(b, a), by simp [inc], rfl⟩
  have hM_eq : (Finset.univ.filter fun pl : (FQ × FQ) × ((Fq × FQ) ⊕ FQ) =>
      inc pl.1 pl.2).card = (q + 1) * Q ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ l : (Fq × FQ) ⊕ FQ,
        ((Finset.univ.filter fun pl : (FQ × FQ) × ((Fq × FQ) ⊕ FQ) => inc pl.1 pl.2).filter
          fun pl => pl.2 = l).card = Q := by
      intro l
      rw [← hline_pts l]
      refine Finset.card_bij (fun pl _ => pl.1) ?_ ?_ ?_
      · intro pl hpl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpl ⊢
        rw [← hpl.2]; exact hpl.1
      · intro pl₁ h₁ pl₂ h₂ h1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact Prod.ext h1 (h₁.2.trans h₂.2.symm)
      · intro ab hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
        exact ⟨(ab, l), by simp [hab], rfl⟩
    rw [Finset.sum_congr rfl fun l _ => hfib l, Finset.sum_const, Finset.card_univ,
        Fintype.card_sum, Fintype.card_prod, smul_eq_mul]
    dsimp only [q, Q]; ring
  have hsum_e :
      (∑ pl ∈ Finset.univ.filter fun pl : (FQ × FQ) × ((Fq × FQ) ⊕ FQ) => inc pl.1 pl.2,
        dist (px pl.1) (ly pl.2) ^ 2) =
      (Q : ℝ) ^ 2 * ∑ L ∈ sub1P, dist y0 (yL L) ^ 2 := by
    have hgroup :
        (∑ pl ∈ Finset.univ.filter fun pl : (FQ × FQ) × ((Fq × FQ) ⊕ FQ) => inc pl.1 pl.2,
          dist (px pl.1) (ly pl.2) ^ 2) =
        ∑ l : (Fq × FQ) ⊕ FQ,
          ∑ ab ∈ Finset.univ.filter (fun ab : FQ × FQ => inc ab l),
            dist (px ab) (ly l) ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd)
        (t := (Finset.univ : Finset ((Fq × FQ) ⊕ FQ))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun l _ => ?_
      refine Finset.sum_bij (fun pl _ => pl.1) ?_ ?_ ?_ ?_
      · intro pl hpl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpl ⊢
        rw [← hpl.2]; exact hpl.1
      · intro pl₁ h₁ pl₂ h₂ h1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact Prod.ext h1 (h₁.2.trans h₂.2.symm)
      · intro ab hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
        exact ⟨(ab, l), by simp [hab], rfl⟩
      · intro pl hpl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpl
        rw [hpl.2]
    rw [hgroup]
    have hinner : ∀ l : (Fq × FQ) ⊕ FQ,
        (∑ ab ∈ Finset.univ.filter (fun ab : FQ × FQ => inc ab l),
          dist (px ab) (ly l) ^ 2) =
        (Q : ℝ) *
          match l with
          | Sum.inl (s, _) => dist y0 (yL (eDir (Sum.inl s)).1) ^ 2
          | Sum.inr _ => dist y0 (yL (eDir (Sum.inr ())).1) ^ 2 := by
      intro l
      have hpt : ∀ ab ∈ Finset.univ.filter (fun ab : FQ × FQ => inc ab l),
          dist (px ab) (ly l) ^ 2 =
            match l with
            | Sum.inl (s, _) => dist y0 (yL (eDir (Sum.inl s)).1) ^ 2
            | Sum.inr _ => dist y0 (yL (eDir (Sum.inr ())).1) ^ 2 := by
        intro ab hab
        have h := hinc_dist ab l (Finset.mem_filter.mp hab).2
        rcases l with ⟨s, b⟩ | b <;> simp [h]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, hline_pts l, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun l _ => hinner l, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hleft :
        ∑ s : Fq, ∑ _b : FQ, (Q : ℝ) * dist y0 (yL (eDir (Sum.inl s)).1) ^ 2 =
        (Q : ℝ) ^ 2 * ∑ s : Fq, dist y0 (yL (eDir (Sum.inl s)).1) ^ 2 := by
      simp [Q, Finset.mul_sum, pow_two, mul_assoc]
    have hright :
        ∑ _b : FQ, (Q : ℝ) * dist y0 (yL (eDir (Sum.inr ())).1) ^ 2 =
        (Q : ℝ) ^ 2 * dist y0 (yL (eDir (Sum.inr ())).1) ^ 2 := by
      simp [Q, pow_two, mul_assoc]
    rw [hleft, hright, ← mul_add]
    congr 1
    have hsum_dir :
        (∑ s : Fq, dist y0 (yL (eDir (Sum.inl s)).1) ^ 2) +
          dist y0 (yL (eDir (Sum.inr ())).1) ^ 2 =
        ∑ d : Fq ⊕ Unit, dist y0 (yL (eDir d).1) ^ 2 := by
      rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    rw [hsum_dir]
    refine Finset.sum_bij (fun d _ => (eDir d).1) ?_ ?_ ?_ ?_
    · intro d _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eDir d).2⟩
    · intro d₁ _ d₂ _ h; exact eDir.injective (Subtype.ext h)
    · intro L hL
      have hLP : L.1 ≤ P.1 := (Finset.mem_filter.mp hL).2
      exact ⟨eDir.symm ⟨L, hLP⟩, Finset.mem_univ _, by simp⟩
    · intro _ _; rfl
  have he_eq :
      (∑ pl ∈ Finset.univ.filter fun pl : (FQ × FQ) × ((Fq × FQ) ⊕ FQ) => inc pl.1 pl.2,
        dist (px pl.1) (ly pl.2) ^ 2) /
        ((Finset.univ.filter fun pl : (FQ × FQ) × ((Fq × FQ) ⊕ FQ) => inc pl.1 pl.2).card : ℝ) =
      eP := by
    rw [hsum_e, hM_eq]
    push_cast
    dsimp only [eP, q, Q]
    have hQpos' : (0 : ℝ) < (Fintype.card FQ : ℝ) := hQpos
    have hq1pos' : (0 : ℝ) < ((Fintype.card Fq : ℝ) + 1) := by exact_mod_cast hq1pos
    field_simp [hQpos'.ne', hq1pos'.ne']
    push_cast; rfl
  have hmatch : (1 - (Fintype.card Fq : ℝ) ^ (-(1 / 2 : ℝ))) * (A + B) ≤
      (∑ pl ∈ Finset.univ.filter fun pl : (FQ × FQ) × ((Fq × FQ) ⊕ FQ) => inc pl.1 pl.2,
        dist (px pl.1) (ly pl.2) ^ 2) /
        ((Finset.univ.filter fun pl : (FQ × FQ) × ((Fq × FQ) ⊕ FQ) => inc pl.1 pl.2).card : ℝ) := by
    exact hI2
  exact hmatch.trans_eq he_eq

/-- Elementary Cauchy–Schwarz inequality `(∑ f)^2 ≤ |α| * ∑ f^2` on any finite type. -/
private lemma fin_sq_sum_le_card_mul_sum_sq {α : Type} [Fintype α] (f : α → ℝ) :
    (∑ a : α, f a) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ a : α, f a ^ 2 := by
  have h0 : (0 : ℝ) ≤ ∑ a : α, ∑ b : α, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ a : α, ∑ b : α, (f a - f b) ^ 2 =
      2 * (Fintype.card α : ℝ) * (∑ a : α, f a ^ 2) - 2 * (∑ a : α, f a) ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- `L^2` Minkowski shift from `b₀` to `zP` (given `dist zP b₀ ≤ (4 / 100) * √A` and `(I2)`). -/
private lemma plane_minkowski_bound
    {Fq FQ : Type} [Field Fq] [Fintype Fq] [Field FQ] [Fintype FQ]
    (hq : 1000 ≤ Fintype.card Fq)
    {Y : Type} [MetricSpace Y]
    (px : FQ × FQ → Y) (ly : (Fq × FQ) ⊕ FQ → Y) (b₀ zP : Y) (eP : ℝ)
    (hIncI2 :
      let A : ℝ := (∑ ab : FQ × FQ, dist b₀ (px ab) ^ 2) / (Fintype.card (FQ × FQ) : ℝ)
      let B : ℝ := (∑ l : (Fq × FQ) ⊕ FQ, dist b₀ (ly l) ^ 2) /
        (Fintype.card ((Fq × FQ) ⊕ FQ) : ℝ)
      (1 - (Fintype.card Fq : ℝ) ^ (-(1 / 2 : ℝ))) * (A + B) ≤ eP)
    (hzP_b0 :
      let A : ℝ := (∑ ab : FQ × FQ, dist b₀ (px ab) ^ 2) / (Fintype.card (FQ × FQ) : ℝ)
      dist zP b₀ ≤ (4 / 100 : ℝ) * Real.sqrt A) :
    (1 / 2 : ℝ) * ((∑ ab : FQ × FQ, dist zP (px ab) ^ 2) / (Fintype.card (FQ × FQ) : ℝ)) +
      (1 / 2 : ℝ) * ((∑ l : (Fq × FQ) ⊕ FQ, dist zP (ly l) ^ 2) /
        (Fintype.card ((Fq × FQ) ⊕ FQ) : ℝ)) ≤
      (3 / 4 : ℝ) * eP := by
  let A : ℝ := (∑ ab : FQ × FQ, dist b₀ (px ab) ^ 2) / (Fintype.card (FQ × FQ) : ℝ)
  let B : ℝ := (∑ l : (Fq × FQ) ⊕ FQ, dist b₀ (ly l) ^ 2) / (Fintype.card ((Fq × FQ) ⊕ FQ) : ℝ)
  have hPpos : (0 : ℝ) < (Fintype.card (FQ × FQ) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := FQ × FQ)
  have hLpos : (0 : ℝ) < (Fintype.card ((Fq × FQ) ⊕ FQ) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := (Fq × FQ) ⊕ FQ)
  have hA_nn : 0 ≤ A := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hPpos)
  have hB_nn : 0 ≤ B := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hLpos)
  let rD : ℝ := dist zP b₀
  have hPtri :
      (∑ ab : FQ × FQ, dist zP (px ab) ^ 2) / (Fintype.card (FQ × FQ) : ℝ) ≤
      A + 2 * rD * ((∑ ab : FQ × FQ, dist b₀ (px ab)) / (Fintype.card (FQ × FQ) : ℝ)) + rD ^ 2 := by
    have h1 : ∑ ab : FQ × FQ, dist zP (px ab) ^ 2 ≤
        ∑ ab : FQ × FQ, (dist b₀ (px ab) ^ 2 + 2 * rD * dist b₀ (px ab) + rD ^ 2) := by
      refine Finset.sum_le_sum fun ab _ => ?_
      have ht := dist_triangle zP b₀ (px ab)
      nlinarith [dist_nonneg (x := zP) (y := px ab), dist_nonneg (x := zP) (y := b₀),
        dist_nonneg (x := b₀) (y := px ab)]
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hPpos)
    refine le_trans h2 ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    dsimp only [A]
    field_simp [hPpos.ne']
    exact le_rfl
  have hLtri :
      (∑ l : (Fq × FQ) ⊕ FQ, dist zP (ly l) ^ 2) / (Fintype.card ((Fq × FQ) ⊕ FQ) : ℝ) ≤
      B + 2 * rD * ((∑ l : (Fq × FQ) ⊕ FQ, dist b₀ (ly l)) /
        (Fintype.card ((Fq × FQ) ⊕ FQ) : ℝ)) + rD ^ 2 := by
    have h1 : ∑ l : (Fq × FQ) ⊕ FQ, dist zP (ly l) ^ 2 ≤
        ∑ l : (Fq × FQ) ⊕ FQ, (dist b₀ (ly l) ^ 2 + 2 * rD * dist b₀ (ly l) + rD ^ 2) := by
      refine Finset.sum_le_sum fun l _ => ?_
      have ht := dist_triangle zP b₀ (ly l)
      nlinarith [dist_nonneg (x := zP) (y := ly l), dist_nonneg (x := zP) (y := b₀),
        dist_nonneg (x := b₀) (y := ly l)]
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hLpos)
    refine le_trans h2 ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    dsimp only [B]
    field_simp [hLpos.ne']
    exact le_rfl
  have hCS_P : ((∑ ab : FQ × FQ, dist b₀ (px ab)) / (Fintype.card (FQ × FQ) : ℝ)) ^ 2 ≤ A := by
    have hcs := fin_sq_sum_le_card_mul_sum_sq (fun ab : FQ × FQ => dist b₀ (px ab))
    rw [div_pow]; dsimp only [A]
    rw [div_le_div_iff₀ (sq_pos_of_pos hPpos) hPpos]
    nlinarith
  have hCS_L : ((∑ l : (Fq × FQ) ⊕ FQ, dist b₀ (ly l)) /
      (Fintype.card ((Fq × FQ) ⊕ FQ) : ℝ)) ^ 2 ≤ B := by
    have hcs := fin_sq_sum_le_card_mul_sum_sq (fun l : (Fq × FQ) ⊕ FQ => dist b₀ (ly l))
    rw [div_pow]; dsimp only [B]
    rw [div_le_div_iff₀ (sq_pos_of_pos hLpos) hLpos]
    nlinarith
  set mP := (∑ ab : FQ × FQ, dist b₀ (px ab)) / (Fintype.card (FQ × FQ) : ℝ)
  set mL := (∑ l : (Fq × FQ) ⊕ FQ, dist b₀ (ly l)) / (Fintype.card ((Fq × FQ) ⊕ FQ) : ℝ)
  have hmean_le : (mP + mL) / 2 ≤ Real.sqrt ((A + B) / 2) := by
    have hsq : ((mP + mL) / 2) ^ 2 ≤ (A + B) / 2 := by
      nlinarith [sq_nonneg (mP - mL), hCS_P, hCS_L]
    have h := Real.sqrt_le_sqrt hsq
    have hnn : 0 ≤ (mP + mL) / 2 := by
      have hmP : 0 ≤ mP := div_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) (le_of_lt hPpos)
      have hmL : 0 ≤ mL := div_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) (le_of_lt hLpos)
      linarith
    rwa [Real.sqrt_sq hnn] at h
  have hexp : (Real.sqrt ((A + B) / 2) + rD) ^ 2 =
      (A + B) / 2 + 2 * rD * Real.sqrt ((A + B) / 2) + rD ^ 2 := by
    ring_nf; rw [Real.sq_sqrt (by linarith)]; ring
  have hMink :
      (1 / 2 : ℝ) * ((∑ ab : FQ × FQ, dist zP (px ab) ^ 2) / (Fintype.card (FQ × FQ) : ℝ)) +
      (1 / 2 : ℝ) * ((∑ l : (Fq × FQ) ⊕ FQ, dist zP (ly l) ^ 2) /
        (Fintype.card ((Fq × FQ) ⊕ FQ) : ℝ)) ≤
      (Real.sqrt ((A + B) / 2) + rD) ^ 2 := by
    rw [hexp]
    have hrD_nn : 0 ≤ rD := dist_nonneg
    nlinarith
  have hsq_mono : (Real.sqrt ((A + B) / 2) + rD) ^ 2 ≤
      (Real.sqrt ((A + B) / 2) + (4 / 100 : ℝ) * Real.sqrt A) ^ 2 := by
    have h1 : 0 ≤ Real.sqrt ((A + B) / 2) + rD := by
      have : 0 ≤ rD := dist_nonneg; positivity
    nlinarith
  exact le_trans hMink (le_trans hsq_mono ((lemma63_arith (Fintype.card Fq) hq).2.2 A B eP hA_nn hB_nn hIncI2))

/-- Iterated midpoint of `dStar` points in `Y` (`1 ≤ dStar`), parameterized by `dStar` so Lean
never expands `iterMid` along concrete `50000`. -/
private def addrMpt {Y : Type} [MetricSpace Y] [SquaredMidpointSpace Y]
    {dStar : ℕ} (hdStar : 1 ≤ dStar) (f : Fin dStar → Y) : Y :=
  iterMid (n := dStar - 1) (fun i => f ⟨i.1, by omega⟩)

/-- `Fq`-linear independence of the `2 * k` coordinates of a `k`-tuple in `FQ × FQ`. -/
private def addrIsIndep {Fq FQ : Type} [Field Fq] [Field FQ] [Algebra Fq FQ]
    (k : ℕ) (ω : Fin k → FQ × FQ) : Prop :=
  LinearIndependent Fq (fun i : Fin (2 * k) =>
    if hi : i.1 < k then (ω ⟨i.1, hi⟩).1 else (ω ⟨i.1 - k, by omega⟩).2)

/-- Coordinate linear functional `A_{a,b} : (Fin addrM → Fq) →ₗ[Fq] Fq × Fq`. -/
private def addrAPair {Fq FQ : Type} [Field Fq] [Field FQ] [Algebra Fq FQ]
    (eQ : FQ ≃ₗ[Fq] (Fin addrM → Fq)) (ab : FQ × FQ) : (Fin addrM → Fq) →ₗ[Fq] Fq × Fq :=
  { toFun := fun w => (∑ s : Fin addrM, eQ ab.1 s * w s, ∑ s : Fin addrM, eQ ab.2 s * w s)
    map_add' := fun w₁ w₂ => by apply Prod.ext <;> simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun α w => by apply Prod.ext <;> simp [Finset.mul_sum, mul_left_comm] }

private lemma addrAPair_apply {Fq FQ : Type} [Field Fq] [Field FQ] [Algebra Fq FQ]
    (eQ : FQ ≃ₗ[Fq] (Fin addrM → Fq)) (ab : FQ × FQ) (w : Fin addrM → Fq) :
    addrAPair eQ ab w = (∑ s : Fin addrM, eQ ab.1 s * w s, ∑ s : Fin addrM, eQ ab.2 s * w s) := rfl

/-- Probability that a random `k`-tuple in `FQ × FQ` is `Fq`-linearly independent exceeds `1/2`. -/
private lemma addrIsIndep_prob_gt_half {Fq FQ : Type} [Field Fq] [Fintype Fq] [Field FQ] [Fintype FQ]
    [Algebra Fq FQ] (hq : 1000 ≤ Fintype.card Fq) (hfinFQ : Module.finrank Fq FQ = addrM)
    (k : ℕ) (h2k : 2 * k ≤ addrM) :
    (1 / 2 : ℝ) <
      ((Finset.univ.filter fun ω : Fin k → FQ × FQ => addrIsIndep (Fq := Fq) k ω).card : ℝ) /
        ((Fintype.card (FQ × FQ) : ℝ) ^ k) := by
  let ePair : (Fin k → FQ × FQ) ≃ (Fin (2 * k) → FQ) :=
    { toFun := fun ω i => if hi : i.1 < k then (ω ⟨i.1, hi⟩).1 else (ω ⟨i.1 - k, by omega⟩).2
      invFun := fun v i => (v ⟨i.1, by omega⟩, v ⟨i.1 + k, by omega⟩)
      left_inv := fun ω => by
        funext i; apply Prod.ext
        · simp [i.2]
        · have hnot : ¬ (i.1 + k < k) := by omega
          simp [hnot]
      right_inv := fun v => by
        funext i; by_cases hi : i.1 < k
        · simp [hi]
        · simp [hi]; congr 1; ext; dsimp; omega }
  have hcard_eq :
      (Finset.univ.filter fun ω : Fin k → FQ × FQ => addrIsIndep (Fq := Fq) k ω).card =
      (Finset.univ.filter fun v : Fin (2 * k) → FQ => LinearIndependent Fq v).card := by
    refine Finset.card_bij (fun ω _ => ePair ω) ?_ ?_ ?_
    · intro ω hω; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩
    · intro ω₁ _ ω₂ _ h; exact ePair.injective h
    · intro v hv
      exact ⟨ePair.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change LinearIndependent Fq (ePair (ePair.symm v))
        rw [ePair.apply_symm_apply]; exact (Finset.mem_filter.mp hv).2⟩, ePair.apply_symm_apply v⟩
  have hpow_eq : (Fintype.card (FQ × FQ) : ℝ) ^ k = (Fintype.card FQ : ℝ) ^ (2 * k) := by
    rw [Fintype.card_prod]; push_cast; rw [← pow_two, ← pow_mul]
  rw [hcard_eq, hpow_eq]
  exact linearIndependent_prob_gt_half hq addrM (2 * k) hfinFQ h2k

/-- Select an independent `dStar`-tuple `ωStar` close to `b₀` and a reference independent
`(2 * dStar)`-tuple `ωRef` whose half-midpoint distance `δ` satisfies `δ^2 ≤ 8 * A / dStar`. -/
private lemma plane_star_and_delta
    {Fq FQ : Type} [Field Fq] [Fintype Fq] [Field FQ] [Fintype FQ] [Algebra Fq FQ]
    (hq : 1000 ≤ Fintype.card Fq) (hfinFQ : Module.finrank Fq FQ = addrM)
    (dStar : ℕ) (hdStar : 1 ≤ dStar) (h4d : 2 * (2 * dStar) ≤ addrM)
    {Y : Type} [MetricSpace Y] [SquaredMidpointSpace Y]
    (px : FQ × FQ → Y)
    (hconst_pair : ∀ ω₁ ω₂ : Fin (2 * dStar) → FQ × FQ,
      addrIsIndep (Fq := Fq) (2 * dStar) ω₁ →
      addrIsIndep (Fq := Fq) (2 * dStar) ω₂ →
      dist (addrMpt hdStar (fun i => px (ω₁ ⟨i.1, by omega⟩)))
           (addrMpt hdStar (fun i => px (ω₁ ⟨i.1 + dStar, by omega⟩))) =
      dist (addrMpt hdStar (fun i => px (ω₂ ⟨i.1, by omega⟩)))
           (addrMpt hdStar (fun i => px (ω₂ ⟨i.1 + dStar, by omega⟩)))) :
    let b₀ : Y := unifBary px
    let A : ℝ := (∑ ab : FQ × FQ, dist b₀ (px ab) ^ 2) / (Fintype.card (FQ × FQ) : ℝ)
    ∃ (ωStar : Fin dStar → FQ × FQ) (ωRef : Fin (2 * dStar) → FQ × FQ),
      addrIsIndep (Fq := Fq) dStar ωStar ∧
      addrIsIndep (Fq := Fq) (2 * dStar) ωRef ∧
      dist b₀ (addrMpt hdStar (fun i => px (ωStar i))) ^ 2 ≤ 2 * A / (dStar : ℝ) ∧
      dist (addrMpt hdStar (fun i => px (ωRef ⟨i.1, by omega⟩)))
           (addrMpt hdStar (fun i => px (ωRef ⟨i.1 + dStar, by omega⟩))) ^ 2 ≤
        8 * A / (dStar : ℝ) := by
  intro b₀ A
  have hd1 : (dStar - 1) + 1 = dStar := by omega
  have hA_nn : 0 ≤ A :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hvar_dStar :
      (∑ ω : Fin dStar → FQ × FQ, dist b₀ (addrMpt hdStar (fun i => px (ω i))) ^ 2) /
          ((Fintype.card (FQ × FQ) : ℝ) ^ dStar) ≤
        A / (dStar : ℝ) := by
    have h := iterMid_mean_dist_sq_le px (dStar - 1)
    let eIdx : Fin ((dStar - 1) + 1) ≃ Fin dStar := finCongr hd1
    let eFun : (Fin ((dStar - 1) + 1) → FQ × FQ) ≃ (Fin dStar → FQ × FQ) :=
      Equiv.arrowCongr eIdx (Equiv.refl _)
    have hsum_eq :
        ∑ ω : Fin dStar → FQ × FQ, dist b₀ (addrMpt hdStar (fun i => px (ω i))) ^ 2 =
        ∑ ω : Fin ((dStar - 1) + 1) → FQ × FQ, dist b₀ (iterMid (fun i => px (ω i))) ^ 2 := by
      symm
      refine Fintype.sum_equiv eFun _ _ fun ω => ?_
      dsimp only [addrMpt]
      have harg : (fun i : Fin ((dStar - 1) + 1) => px (ω i)) =
          (fun i : Fin ((dStar - 1) + 1) => px (eFun ω ⟨i.1, by omega⟩)) := by
        funext i; congr 1
      rw [harg]
    rw [hsum_eq, ← hd1]
    exact h
  -- Select `ωStar`
  have hprob1 := addrIsIndep_prob_gt_half hq hfinFQ dStar (by omega)
  have hex_star : ∃ ωStar : Fin dStar → FQ × FQ,
      addrIsIndep (Fq := Fq) dStar ωStar ∧
      dist b₀ (addrMpt hdStar (fun i => px (ωStar i))) ^ 2 ≤ 2 * A / (dStar : ℝ) := by
    let S1 := Finset.univ.filter fun ω : Fin dStar → FQ × FQ =>
      addrIsIndep (Fq := Fq) dStar ω
    have htot_pos : (0 : ℝ) < (Fintype.card (FQ × FQ) : ℝ) ^ dStar := by positivity
    have hS1_gt : (Fintype.card (FQ × FQ) : ℝ) ^ dStar / 2 < (S1.card : ℝ) := by
      have := (lt_div_iff₀ htot_pos).mp hprob1; linarith
    have hS1_pos : (0 : ℝ) < (S1.card : ℝ) := lt_trans (half_pos htot_pos) hS1_gt
    by_contra hnone; push Not at hnone
    have hsum_gt : (S1.card : ℝ) * (2 * A / (dStar : ℝ)) <
        ∑ ω ∈ S1, dist b₀ (addrMpt hdStar (fun i => px (ω i))) ^ 2 := by
      have hS1ne : S1.Nonempty := Finset.card_pos.mp (by exact_mod_cast hS1_pos)
      calc
        (S1.card : ℝ) * (2 * A / (dStar : ℝ)) = ∑ _ω ∈ S1, (2 * A / (dStar : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ ω ∈ S1, dist b₀ (addrMpt hdStar (fun i => px (ω i))) ^ 2 :=
          Finset.sum_lt_sum_of_nonempty hS1ne fun ω hω => hnone ω (Finset.mem_filter.mp hω).2
    have hsub_le : ∑ ω ∈ S1, dist b₀ (addrMpt hdStar (fun i => px (ω i))) ^ 2 ≤
        ∑ ω : Fin dStar → FQ × FQ, dist b₀ (addrMpt hdStar (fun i => px (ω i))) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hupper : ∑ ω : Fin dStar → FQ × FQ, dist b₀ (addrMpt hdStar (fun i => px (ω i))) ^ 2 ≤
        (Fintype.card (FQ × FQ) : ℝ) ^ dStar * (A / (dStar : ℝ)) := by
      rw [mul_comm]; exact (div_le_iff₀ htot_pos).mp hvar_dStar
    have hlow : (Fintype.card (FQ × FQ) : ℝ) ^ dStar * (A / (dStar : ℝ)) ≤
        (S1.card : ℝ) * (2 * A / (dStar : ℝ)) := by
      have h1 : (Fintype.card (FQ × FQ) : ℝ) ^ dStar / 2 * (2 * A / (dStar : ℝ)) ≤
          (S1.card : ℝ) * (2 * A / (dStar : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_of_lt hS1_gt) (by positivity)
      have heq_mul : (Fintype.card (FQ × FQ) : ℝ) ^ dStar / 2 * (2 * A / (dStar : ℝ)) =
          (Fintype.card (FQ × FQ) : ℝ) ^ dStar * (A / (dStar : ℝ)) := by ring
      linarith
    linarith
  rcases hex_star with ⟨ωStar, hωStar_ind, hωStar_dist⟩
  -- Select `ωRef` and bound `δ^2 ≤ 8 * A / dStar`
  have hprob2 := addrIsIndep_prob_gt_half hq hfinFQ (2 * dStar) h4d
  let S2 := Finset.univ.filter fun ω : Fin (2 * dStar) → FQ × FQ =>
    addrIsIndep (Fq := Fq) (2 * dStar) ω
  have htot2_pos : (0 : ℝ) < (Fintype.card (FQ × FQ) : ℝ) ^ (2 * dStar) := by positivity
  have hS2_gt : (Fintype.card (FQ × FQ) : ℝ) ^ (2 * dStar) / 2 < (S2.card : ℝ) := by
    have := (lt_div_iff₀ htot2_pos).mp hprob2; linarith
  have hS2_pos : (0 : ℝ) < (S2.card : ℝ) := lt_trans (half_pos htot2_pos) hS2_gt
  have hS2ne : S2.Nonempty := Finset.card_pos.mp (by exact_mod_cast hS2_pos)
  rcases hS2ne with ⟨ωRef, hωRef_mem⟩
  have hωRef_ind : addrIsIndep (Fq := Fq) (2 * dStar) ωRef := (Finset.mem_filter.mp hωRef_mem).2
  let δ : ℝ := dist (addrMpt hdStar (fun i => px (ωRef ⟨i.1, by omega⟩)))
    (addrMpt hdStar (fun i => px (ωRef ⟨i.1 + dStar, by omega⟩)))
  have hδ_sq : δ ^ 2 ≤ 8 * A / (dStar : ℝ) := by
    let split2 : (Fin (2 * dStar) → FQ × FQ) ≃
        (Fin dStar → FQ × FQ) × (Fin dStar → FQ × FQ) :=
      { toFun := fun ω => (fun i => ω ⟨i.1, by omega⟩, fun i => ω ⟨i.1 + dStar, by omega⟩)
        invFun := fun p j =>
          if hj : j.1 < dStar then p.1 ⟨j.1, hj⟩ else p.2 ⟨j.1 - dStar, by omega⟩
        left_inv := fun ω => by
          funext j; by_cases hj : j.1 < dStar
          · simp [hj]
          · simp [hj]; congr 1; ext; dsimp; omega
        right_inv := fun ⟨a, b⟩ => by
          apply Prod.ext
          · funext i; simp [i.2]
          · funext i
            have hnot : ¬ (i.1 + dStar < dStar) := by omega
            simp [hnot] }
    have hsum_all :
        ∑ ω : Fin (2 * dStar) → FQ × FQ,
          dist (addrMpt hdStar (fun i => px (ω ⟨i.1, by omega⟩)))
               (addrMpt hdStar (fun i => px (ω ⟨i.1 + dStar, by omega⟩))) ^ 2 ≤
        (Fintype.card (FQ × FQ) : ℝ) ^ (2 * dStar) * (4 * A / (dStar : ℝ)) := by
      have htri : ∀ ω : Fin (2 * dStar) → FQ × FQ,
          dist (addrMpt hdStar (fun i => px (ω ⟨i.1, by omega⟩)))
               (addrMpt hdStar (fun i => px (ω ⟨i.1 + dStar, by omega⟩))) ^ 2 ≤
          2 * dist b₀ (addrMpt hdStar (fun i => px (ω ⟨i.1, by omega⟩))) ^ 2 +
            2 * dist b₀ (addrMpt hdStar (fun i => px (ω ⟨i.1 + dStar, by omega⟩))) ^ 2 := by
        intro ω
        have ht := dist_triangle (addrMpt hdStar (fun i => px (ω ⟨i.1, by omega⟩))) b₀
          (addrMpt hdStar (fun i => px (ω ⟨i.1 + dStar, by omega⟩)))
        rw [dist_comm (addrMpt hdStar (fun i => px (ω ⟨i.1, by omega⟩))) b₀] at ht
        nlinarith [sq_nonneg (dist b₀ (addrMpt hdStar (fun i => px (ω ⟨i.1, by omega⟩))) -
            dist b₀ (addrMpt hdStar (fun i => px (ω ⟨i.1 + dStar, by omega⟩)))),
          dist_nonneg (x := addrMpt hdStar (fun i => px (ω ⟨i.1, by omega⟩)))
            (y := addrMpt hdStar (fun i => px (ω ⟨i.1 + dStar, by omega⟩)))]
      calc
        ∑ ω : Fin (2 * dStar) → FQ × FQ,
            dist (addrMpt hdStar (fun i => px (ω ⟨i.1, by omega⟩)))
                 (addrMpt hdStar (fun i => px (ω ⟨i.1 + dStar, by omega⟩))) ^ 2
            ≤ ∑ ω : Fin (2 * dStar) → FQ × FQ,
                (2 * dist b₀ (addrMpt hdStar (fun i => px (ω ⟨i.1, by omega⟩))) ^ 2 +
                 2 * dist b₀ (addrMpt hdStar (fun i => px (ω ⟨i.1 + dStar, by omega⟩))) ^ 2) :=
          Finset.sum_le_sum fun ω _ => htri ω
        _ = ∑ p : (Fin dStar → FQ × FQ) × (Fin dStar → FQ × FQ),
              (2 * dist b₀ (addrMpt hdStar (fun i => px (p.1 i))) ^ 2 +
               2 * dist b₀ (addrMpt hdStar (fun i => px (p.2 i))) ^ 2) :=
          Fintype.sum_equiv split2 _ _ fun _ => rfl
        _ = 2 * ((Fintype.card (FQ × FQ) : ℝ) ^ dStar) *
              (∑ ω : Fin dStar → FQ × FQ, dist b₀ (addrMpt hdStar (fun i => px (ω i))) ^ 2) +
            2 * ((Fintype.card (FQ × FQ) : ℝ) ^ dStar) *
              (∑ ω : Fin dStar → FQ × FQ, dist b₀ (addrMpt hdStar (fun i => px (ω i))) ^ 2) := by
          rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          push_cast; ring
        _ ≤ (Fintype.card (FQ × FQ) : ℝ) ^ (2 * dStar) * (4 * A / (dStar : ℝ)) := by
          have h1 : ∑ ω : Fin dStar → FQ × FQ, dist b₀ (addrMpt hdStar (fun i => px (ω i))) ^ 2 ≤
              (Fintype.card (FQ × FQ) : ℝ) ^ dStar * (A / (dStar : ℝ)) := by
            rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hvar_dStar
          have hpow : (Fintype.card (FQ × FQ) : ℝ) ^ (2 * dStar) =
              (Fintype.card (FQ × FQ) : ℝ) ^ dStar *
              (Fintype.card (FQ × FQ) : ℝ) ^ dStar := by
            rw [two_mul, pow_add]
          rw [hpow]
          have hnn : (0 : ℝ) ≤ (Fintype.card (FQ × FQ) : ℝ) ^ dStar := by positivity
          have h4 : (4 * A / (dStar : ℝ)) = 4 * (A / (dStar : ℝ)) := by ring
          rw [h4]
          nlinarith
    have hS2_sum : (S2.card : ℝ) * δ ^ 2 ≤
        (Fintype.card (FQ × FQ) : ℝ) ^ (2 * dStar) * (4 * A / (dStar : ℝ)) := by
      have h1 : (S2.card : ℝ) * δ ^ 2 =
          ∑ ω ∈ S2,
            dist (addrMpt hdStar (fun i => px (ω ⟨i.1, by omega⟩)))
                 (addrMpt hdStar (fun i => px (ω ⟨i.1 + dStar, by omega⟩))) ^ 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun ω hω => ?_
        rw [hconst_pair ω ωRef (Finset.mem_filter.mp hω).2 hωRef_ind]
      rw [h1]
      exact le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) hsum_all
    have h8 : (Fintype.card (FQ × FQ) : ℝ) ^ (2 * dStar) / 2 * (8 * A / (dStar : ℝ)) =
        (Fintype.card (FQ × FQ) : ℝ) ^ (2 * dStar) * (4 * A / (dStar : ℝ)) := by ring
    have hstep : (Fintype.card (FQ × FQ) : ℝ) ^ (2 * dStar) / 2 * δ ^ 2 ≤
        (Fintype.card (FQ × FQ) : ℝ) ^ (2 * dStar) / 2 * (8 * A / (dStar : ℝ)) := by
      nlinarith [sq_nonneg δ]
    have hhalf_pos : (0 : ℝ) < (Fintype.card (FQ × FQ) : ℝ) ^ (2 * dStar) / 2 := half_pos htot2_pos
    exact le_of_mul_le_mul_left hstep hhalf_pos
  exact ⟨ωStar, ωRef, hωStar_ind, hωRef_ind, hωStar_dist, hδ_sq⟩

/-- Orbit diameter bound on `K_P • b₀`: `dist b₀ (g • b₀) ≤ (4 / 100) * √A` for all `g ∈ K_P`. -/
private lemma plane_orbit_diam
    {Fq FQ : Type} [Field Fq] [Fintype Fq] [Field FQ] [Fintype FQ] [Algebra Fq FQ]
    (hq : 1000 ≤ Fintype.card Fq) {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (hfinFQ : Module.finrank Fq FQ = addrM) (eQ : FQ ≃ₗ[Fq] (Fin addrM → Fq))
    {G : Subgroup (∀ h : ℕ, Equiv.Perm (Fin (2 ^ h)) → Equiv.Perm (addrI Fq ℓ h))}
    (P : Sub2 Fq ℓ) (pf : PlaneFeas Fq ℓ G P)
    (πP : (Fin ℓ → Fq) →ₗ[Fq] Fq × Fq) (hπP_inj : ∀ v ∈ P.1, πP v = 0 → v = 0)
    {Y : Type} [MetricSpace Y] [SquaredMidpointSpace Y]
    [MulAction G Y] (hiso : ∀ (g : G) (y₁ y₂ : Y), dist (g • y₁) (g • y₂) = dist y₁ y₂)
    (x y0 : Y) (hy0H : y0 ∈ orbitHull (G := G) x)
    (hvan_hull : ∀ (g : G),
      Tendsto (fun h : ℕ =>
        sSup { t : ℝ | ∃ π : Equiv.Perm (Fin (2 ^ h)),
          t = ((Finset.univ.filter fun ι : addrI Fq ℓ h => g.1 h π ι ≠ ι).card : ℝ) /
            (Fintype.card (addrI Fq ℓ h) : ℝ) })
        atTop (𝓝 0) →
      ∀ y ∈ orbitHull (G := G) x, g • y = y)
    (gOf : FQ × FQ → G)
    (hgOf_mem : ∀ ab : FQ × FQ, gOf ab ∈ addrKSet Fq ℓ G P.1)
    (hgOf_eq : ∀ (ab : FQ × FQ) h π (ι : addrI Fq ℓ h) (_k : Fin 1),
      (fun t => (πP (fun j => ι.1 j t)).1 + (addrAPair eQ ab (fun s => ι.2.2 s t)).1,
       fun t => (πP (fun j => ι.1 j t)).2 + (addrAPair eQ ab (fun s => ι.2.2 s t)).2) =
      (fun t => (πP (fun j => (((gOf ab).1 h π)⁻¹ ι).1 j t)).1,
       fun t => (πP (fun j => (((gOf ab).1 h π)⁻¹ ι).1 j t)).2))
    (hx_wd : ∀ (g₁ g₂ : G), g₁ ∈ addrKSet Fq ℓ G P.1 → g₂ ∈ addrKSet Fq ℓ G P.1 →
      (∀ h π (ι : addrI Fq ℓ h),
        (fun t => (πP (fun j => ((g₁.1 h π)⁻¹ ι).1 j t)).1,
         fun t => (πP (fun j => ((g₁.1 h π)⁻¹ ι).1 j t)).2) =
        (fun t => (πP (fun j => ((g₂.1 h π)⁻¹ ι).1 j t)).1,
         fun t => (πP (fun j => ((g₂.1 h π)⁻¹ ι).1 j t)).2)) →
      g₁ • y0 = g₂ • y0) :
    let px : FQ × FQ → Y := fun ab => gOf ab • y0
    let b₀ : Y := unifBary px
    let A : ℝ := (∑ ab : FQ × FQ, dist b₀ (px ab) ^ 2) / (Fintype.card (FQ × FQ) : ℝ)
    ∀ g ∈ addrKSet Fq ℓ G P.1, dist b₀ (g • b₀) ≤ (4 / 100 : ℝ) * Real.sqrt A := by
  intro px b₀ A
  have hdPos : 1 ≤ addrDStar := addrDStar_pos
  have hpxH : ∀ ab : FQ × FQ, px ab ∈ orbitHull (G := G) x := fun ab =>
    orbitHull_smul_mem hiso x (gOf ab) hy0H
  have hMpt_iso : ∀ (g : G) (f : Fin addrDStar → Y),
      g • addrMpt hdPos f = addrMpt hdPos (fun i => g • f i) :=
    fun g f => iterMid_iso (fun y => g • y) (hiso g) _
  have hMpt_hull : ∀ f : Fin addrDStar → Y, (∀ i, f i ∈ orbitHull (G := G) x) →
      addrMpt hdPos f ∈ orbitHull (G := G) x :=
    fun f hf => iterMid_mem_hull x _ fun i => hf _
  let tupleNu : ∀ k : ℕ, (Fin k → FQ × FQ) →
      ∀ h, Equiv.Perm (Fin (2 ^ h)) → addrI Fq ℓ h → (Fin k → addrU Fq ℓ h × addrU Fq ℓ h) :=
    fun k ω h _ ι i =>
      (fun t => (πP (fun j => ι.1 j t)).1 + (addrAPair eQ (ω i) (fun s => ι.2.2 s t)).1,
       fun t => (πP (fun j => ι.1 j t)).2 + (addrAPair eQ (ω i) (fun s => ι.2.2 s t)).2)
  have htuple_bf : ∀ (k : ℕ) (ω : Fin k → FQ × FQ), addrIsIndep (Fq := Fq) k ω →
      addrIsBalanced Fq ℓ P.1 k (tupleNu k ω) ∧ pf.FeasP k (tupleNu k ω) := by
    intro k ω hind
    have hsurj := linearIndependent_implies_eval_surj eQ ω hind
    have hbal : addrIsBalanced Fq ℓ P.1 k (tupleNu k ω) := fun h _ ι₀ w₁ w₂ =>
      affNaming_balanced_of_surj P.1 πP (fun i => addrAPair eQ (ω i)) hsurj ι₀ w₁ w₂
    exact ⟨hbal, pf.hA πP hπP_inj k (fun i => addrAPair eQ (ω i)) hbal⟩
  have hconst_pair : ∀ ω₁ ω₂ : Fin (2 * addrDStar) → FQ × FQ,
      addrIsIndep (Fq := Fq) (2 * addrDStar) ω₁ →
      addrIsIndep (Fq := Fq) (2 * addrDStar) ω₂ →
      dist (addrMpt hdPos (fun i => px (ω₁ ⟨i.1, by omega⟩)))
           (addrMpt hdPos (fun i => px (ω₁ ⟨i.1 + addrDStar, by omega⟩))) =
      dist (addrMpt hdPos (fun i => px (ω₂ ⟨i.1, by omega⟩)))
           (addrMpt hdPos (fun i => px (ω₂ ⟨i.1 + addrDStar, by omega⟩))) := by
    intro ω₁ ω₂ h1 h2
    have hbf1 := htuple_bf (2 * addrDStar) ω₁ h1
    have hbf2 := htuple_bf (2 * addrDStar) ω₂ h2
    rcases pf.hC (2 * addrDStar) (Or.inr rfl) (tupleNu (2 * addrDStar) ω₂)
      (tupleNu (2 * addrDStar) ω₁) hbf2.1 hbf1.1 hbf2.2 hbf1.2 with ⟨hP_el, hhP_mem, hhP_eq⟩
    have hshift : ∀ j : Fin (2 * addrDStar), px (ω₁ j) = hP_el • px (ω₂ j) := by
      intro j
      dsimp only [px]; rw [← mul_smul]
      refine hx_wd (gOf (ω₁ j)) (hP_el * gOf (ω₂ j)) (hgOf_mem _)
        (addrKSet_mul P.1 hhP_mem (hgOf_mem _)) fun h π ι => ?_
      rw [← hgOf_eq (ω₁ j) h π ι 0]
      have hc : ((hP_el * gOf (ω₂ j)).1 h π)⁻¹ ι =
          ((gOf (ω₂ j)).1 h π)⁻¹ ((hP_el.1 h π)⁻¹ ι) := by simp [Equiv.Perm.mul_apply]
      rw [hc, ← hgOf_eq (ω₂ j) h π ((hP_el.1 h π)⁻¹ ι) 0]
      exact congrFun (hhP_eq h π ι) j
    have ha : addrMpt hdPos (fun i => px (ω₁ ⟨i.1, by omega⟩)) =
        hP_el • addrMpt hdPos (fun i => px (ω₂ ⟨i.1, by omega⟩)) := by
      rw [hMpt_iso]; congr 1; funext i; exact hshift ⟨i.1, by omega⟩
    have hb : addrMpt hdPos (fun i => px (ω₁ ⟨i.1 + addrDStar, by omega⟩)) =
        hP_el • addrMpt hdPos (fun i => px (ω₂ ⟨i.1 + addrDStar, by omega⟩)) := by
      rw [hMpt_iso]; congr 1; funext i; exact hshift ⟨i.1 + addrDStar, by omega⟩
    rw [ha, hb, hiso hP_el]
  rcases plane_star_and_delta hq hfinFQ addrDStar hdPos four_mul_addrDStar_le_addrM px hconst_pair with
    ⟨ωStar, ωRef, hωStar_ind, hωRef_ind, hωStar_dist, hδ_sq⟩
  have hωStar_bf := htuple_bf addrDStar ωStar hωStar_ind
  have hωRef_bf := htuple_bf (2 * addrDStar) ωRef hωRef_ind
  have hA_nn : 0 ≤ A := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  intro g hg
  let ν₁ := tupleNu addrDStar ωStar
  let ν₂ := fun h π ι => ν₁ h π ((g.1 h π)⁻¹ ι)
  have hν₂_bal : addrIsBalanced Fq ℓ P.1 addrDStar ν₂ := fun h π ι₀ w₁ w₂ =>
    isBalanced_comp_perm P.1 (g.1 h π) (hg h π) (ν₁ h π) (hωStar_bf.1 h π) ι₀ w₁ w₂
  have hν₂_feas : pf.FeasP addrDStar ν₂ := pf.hB addrDStar ν₁ g hg hωStar_bf.2
  rcases pf.hD ν₁ ν₂ hωStar_bf.1 hν₂_bal hωStar_bf.2 hν₂_feas with
    ⟨lam₁, lam₂, hbal1, hbal2, hfeas1, hfeas2, hfl1, hfl2, hdiff_lt⟩
  have hlam₁_bal : addrIsBalanced Fq ℓ P.1 addrDStar lam₁ :=
    isBalanced_snd_of_pair addrDStar (addrR Fq ℓ) (addrC Fq ℓ) addrM P.1 ν₁ lam₁ hbal1
  have hlam₂_bal : addrIsBalanced Fq ℓ P.1 addrDStar lam₂ :=
    isBalanced_snd_of_pair addrDStar (addrR Fq ℓ) (addrC Fq ℓ) addrM P.1 ν₂ lam₂ hbal2
  rcases pf.hE lam₁ lam₂ hlam₁_bal hlam₂_bal hfl1 hfl2 hdiff_lt with
    ⟨τ, hτ_mem, hτ_match, hτ_fix⟩
  rcases pf.hC (2 * addrDStar) (Or.inr rfl) (tupleNu (2 * addrDStar) ωRef)
    (addrPairNaming Fq ℓ ν₁ lam₁) hωRef_bf.1 hbal1 hωRef_bf.2 hfeas1 with ⟨h₁, hh₁_mem, hh₁_eq⟩
  rcases pf.hC (2 * addrDStar) (Or.inr rfl) (tupleNu (2 * addrDStar) ωRef)
    (addrPairNaming Fq ℓ ν₂ lam₂) hωRef_bf.1 hbal2 hωRef_bf.2 hfeas2 with ⟨h₂, hh₂_mem, hh₂_eq⟩
  have hτ_van : Tendsto (fun h : ℕ =>
      sSup { t : ℝ | ∃ π : Equiv.Perm (Fin (2 ^ h)),
        t = ((Finset.univ.filter fun ι : addrI Fq ℓ h => τ.1 h π ι ≠ ι).card : ℝ) /
          (Fintype.card (addrI Fq ℓ h) : ℝ) }) atTop (𝓝 0) := by
    refine vanishing_support_of_plane_fiber_bound Fq hq ℓ hℓ P.1 P.2 τ.1 ?_ ?_
    · intro h π ι₀
      calc
        (Finset.univ.filter fun ι : addrI Fq ℓ h => addrSameFiber Fq ℓ h P.1 ι₀ ι ∧ τ.1 h π ι ≠ ι).card
            ≤ (Finset.univ.filter fun ι : addrI Fq ℓ h =>
                addrSameFiber Fq ℓ h P.1 ι₀ ι ∧ lam₁ h π ι ≠ lam₂ h π ι).card :=
          Finset.card_le_card fun ι hι => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι ⊢
            exact ⟨hι.1, fun heq => hι.2 (hτ_fix h π ι heq)⟩
        _ < 2 * Fintype.card (addrU Fq ℓ h) ^ addrM := hdiff_lt h π ι₀
    · intro h hr0 π ι
      refine hτ_fix h π ι ?_
      funext i; apply Prod.ext <;> funext t <;> (exfalso; have := t.2; omega)
  have hτ_fixes_hull := hvan_hull τ hτ_van
  have h1_fst : addrMpt hdPos (fun i => px (ωStar i)) =
      h₁ • addrMpt hdPos (fun i => px (ωRef ⟨i.1, by omega⟩)) := by
    rw [hMpt_iso]; congr 1; funext i
    dsimp only [px]; rw [← mul_smul]
    refine hx_wd (gOf (ωStar i)) (h₁ * gOf (ωRef ⟨i.1, by omega⟩)) (hgOf_mem _)
      (addrKSet_mul P.1 hh₁_mem (hgOf_mem _)) fun h π ι => ?_
    rw [← hgOf_eq (ωStar i) h π ι 0]
    have hc : ((h₁ * gOf (ωRef ⟨i.1, by omega⟩)).1 h π)⁻¹ ι =
        ((gOf (ωRef ⟨i.1, by omega⟩)).1 h π)⁻¹ ((h₁.1 h π)⁻¹ ι) := by simp [Equiv.Perm.mul_apply]
    rw [hc, ← hgOf_eq (ωRef ⟨i.1, by omega⟩) h π ((h₁.1 h π)⁻¹ ι) 0]
    have hcoord := congrFun (hh₁_eq h π ι) ⟨i.1, by omega⟩
    simpa [addrPairNaming, ν₁, tupleNu, i.2] using hcoord
  have h2_fst : g • addrMpt hdPos (fun i => px (ωStar i)) =
      h₂ • addrMpt hdPos (fun i => px (ωRef ⟨i.1, by omega⟩)) := by
    rw [hMpt_iso, hMpt_iso]; congr 1; funext i
    dsimp only [px]; rw [← mul_smul, ← mul_smul]
    refine hx_wd (g * gOf (ωStar i)) (h₂ * gOf (ωRef ⟨i.1, by omega⟩))
      (addrKSet_mul P.1 hg (hgOf_mem _)) (addrKSet_mul P.1 hh₂_mem (hgOf_mem _)) fun h π ι => ?_
    have hc1 : ((g * gOf (ωStar i)).1 h π)⁻¹ ι =
        ((gOf (ωStar i)).1 h π)⁻¹ ((g.1 h π)⁻¹ ι) := by simp [Equiv.Perm.mul_apply]
    have hc2 : ((h₂ * gOf (ωRef ⟨i.1, by omega⟩)).1 h π)⁻¹ ι =
        ((gOf (ωRef ⟨i.1, by omega⟩)).1 h π)⁻¹ ((h₂.1 h π)⁻¹ ι) := by simp [Equiv.Perm.mul_apply]
    rw [hc1, hc2, ← hgOf_eq (ωStar i) h π _ 0, ← hgOf_eq (ωRef ⟨i.1, by omega⟩) h π _ 0]
    have hcoord := congrFun (hh₂_eq h π ι) ⟨i.1, by omega⟩
    simpa [addrPairNaming, ν₂, ν₁, tupleNu, i.2] using hcoord
  have h2_snd_eq_tau : h₂ • addrMpt hdPos (fun i => px (ωRef ⟨i.1 + addrDStar, by omega⟩)) =
      τ • (h₁ • addrMpt hdPos (fun i => px (ωRef ⟨i.1 + addrDStar, by omega⟩))) := by
    rw [hMpt_iso, hMpt_iso, hMpt_iso]; congr 1; funext i
    dsimp only [px]; rw [← mul_smul, ← mul_smul, ← mul_smul]
    refine hx_wd (h₂ * gOf (ωRef ⟨i.1 + addrDStar, by omega⟩))
      (τ * h₁ * gOf (ωRef ⟨i.1 + addrDStar, by omega⟩))
      (addrKSet_mul P.1 hh₂_mem (hgOf_mem _))
      (addrKSet_mul P.1 (addrKSet_mul P.1 hτ_mem hh₁_mem) (hgOf_mem _)) fun h π ι => ?_
    have hc1 : ((h₂ * gOf (ωRef ⟨i.1 + addrDStar, by omega⟩)).1 h π)⁻¹ ι =
        ((gOf (ωRef ⟨i.1 + addrDStar, by omega⟩)).1 h π)⁻¹ ((h₂.1 h π)⁻¹ ι) := by
      simp [Equiv.Perm.mul_apply]
    have hc2 : ((τ * h₁ * gOf (ωRef ⟨i.1 + addrDStar, by omega⟩)).1 h π)⁻¹ ι =
        ((gOf (ωRef ⟨i.1 + addrDStar, by omega⟩)).1 h π)⁻¹ ((h₁.1 h π)⁻¹ ((τ.1 h π)⁻¹ ι)) := by
      simp [Equiv.Perm.mul_apply]
    rw [hc1, hc2, ← hgOf_eq (ωRef ⟨i.1 + addrDStar, by omega⟩) h π _ 0,
        ← hgOf_eq (ωRef ⟨i.1 + addrDStar, by omega⟩) h π _ 0]
    have hnot : ¬ (i.1 + addrDStar < addrDStar) := by omega
    have hsub : (⟨i.1 + addrDStar - addrDStar, by omega⟩ : Fin addrDStar) = i :=
      Fin.ext (by dsimp; omega)
    have hc_h2 := congrFun (hh₂_eq h π ι) ⟨i.1 + addrDStar, by omega⟩
    have hc_h1 := congrFun (hh₁_eq h π ((τ.1 h π)⁻¹ ι)) ⟨i.1 + addrDStar, by omega⟩
    have hc_tau := congrFun (hτ_match h π ι) i
    have heq2 : lam₂ h π ι i =
        tupleNu (2 * addrDStar) ωRef h π ((h₂.1 h π)⁻¹ ι) ⟨i.1 + addrDStar, by omega⟩ := by
      simpa [addrPairNaming, hnot, hsub] using hc_h2
    have heq1 : lam₁ h π ((τ.1 h π)⁻¹ ι) i =
        tupleNu (2 * addrDStar) ωRef h π ((h₁.1 h π)⁻¹ ((τ.1 h π)⁻¹ ι)) ⟨i.1 + addrDStar, by omega⟩ := by
      simpa [addrPairNaming, hnot, hsub] using hc_h1
    exact heq2.symm.trans (hc_tau.trans heq1)
  have hmid_eq : h₂ • addrMpt hdPos (fun i => px (ωRef ⟨i.1 + addrDStar, by omega⟩)) =
      h₁ • addrMpt hdPos (fun i => px (ωRef ⟨i.1 + addrDStar, by omega⟩)) := by
    rw [h2_snd_eq_tau]
    exact hτ_fixes_hull _ (orbitHull_smul_mem hiso x h₁ (hMpt_hull _ fun i => hpxH _))
  -- 5-point triangle inequality chain
  let Mstar := addrMpt hdPos (fun i => px (ωStar i))
  let Lmid := h₁ • addrMpt hdPos (fun i => px (ωRef ⟨i.1 + addrDStar, by omega⟩))
  let δ := dist (addrMpt hdPos (fun i => px (ωRef ⟨i.1, by omega⟩)))
    (addrMpt hdPos (fun i => px (ωRef ⟨i.1 + addrDStar, by omega⟩)))
  have hd1_le : dist b₀ Mstar ≤ Real.sqrt (2 * A / (addrDStar : ℝ)) := by
    have h1 := Real.sqrt_le_sqrt hωStar_dist; rwa [Real.sqrt_sq dist_nonneg] at h1
  have hd2_eq : dist Mstar Lmid = δ := by dsimp only [Mstar, Lmid, δ]; rw [h1_fst]; exact hiso h₁ _ _
  have hd3_eq : dist Lmid (g • Mstar) = δ := by
    dsimp only [Mstar, Lmid, δ]; rw [← hmid_eq, h2_fst, dist_comm]; exact hiso h₂ _ _
  have hd4_le : dist (g • Mstar) (g • b₀) ≤ Real.sqrt (2 * A / (addrDStar : ℝ)) := by
    rw [hiso g, dist_comm]; exact hd1_le
  have hδ_le : δ ≤ Real.sqrt (8 * A / (addrDStar : ℝ)) := by
    have h1 := Real.sqrt_le_sqrt hδ_sq; rwa [Real.sqrt_sq dist_nonneg] at h1
  have hchain : dist b₀ (g • b₀) ≤ 2 * Real.sqrt (2 * A / (addrDStar : ℝ)) + 2 * δ := by
    have t1 := dist_triangle b₀ Mstar (g • b₀)
    have t2 := dist_triangle Mstar Lmid (g • b₀)
    have t3 := dist_triangle Lmid (g • Mstar) (g • b₀)
    linarith
  have harith := (lemma63_arith (Fintype.card Fq) hq).2.1 A hA_nn
  have hdCast : (addrDStar : ℝ) = (50000 : ℝ) := by rw [addrDStar_eq]; norm_num
  rw [hdCast] at hchain hδ_le
  linarith

/-- Main plane-target construction for Lemma 6.3: given a plane `P`, a `K_0`-fixed `y0 ∈ orbitHull x`,
and `K_L`-fixed `yL L ∈ orbitHull x`, produces a `K_P`-fixed `zP ∈ orbitHull x` with
`(1/2) d(zP, y0)^2 + (1/2) 𝔼_{L ≤ P} d(zP, yL)^2 ≤ (3/4) 𝔼_{L ≤ P} d(y0, yL)^2`. -/
private lemma build_plane_target
    {Fq : Type} [Field Fq] [Fintype Fq] (hq : 1000 ≤ Fintype.card Fq)
    {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {G : Subgroup (∀ h : ℕ, Equiv.Perm (Fin (2 ^ h)) → Equiv.Perm (addrI Fq ℓ h))}
    [Fintype (Sub1 Fq ℓ)] (P : Sub2 Fq ℓ) (pf : PlaneFeas Fq ℓ G P)
    {Y : Type} [MetricSpace Y] [SquaredMidpointSpace Y] (hInc : IsIncidenceSpace Fq Y)
    [MulAction G Y] (hiso : ∀ (g : G) (y₁ y₂ : Y), dist (g • y₁) (g • y₂) = dist y₁ y₂)
    (x : Y)
    (hvan : ∀ (g : G),
      Tendsto (fun h : ℕ =>
        sSup { t : ℝ | ∃ π : Equiv.Perm (Fin (2 ^ h)),
          t = ((Finset.univ.filter fun ι : addrI Fq ℓ h => g.1 h π ι ≠ ι).card : ℝ) /
            (Fintype.card (addrI Fq ℓ h) : ℝ) })
        atTop (𝓝 0) →
      g • x = x)
    (y0 : Y) (yL : Sub1 Fq ℓ → Y)
    (hy0H : y0 ∈ orbitHull (G := G) x)
    (_hyLH : ∀ L : Sub1 Fq ℓ, yL L ∈ orbitHull (G := G) x)
    (hy0fix : ∀ g ∈ addrKSet Fq ℓ G ⊥, g • y0 = y0)
    (hyLfix : ∀ L : Sub1 Fq ℓ, ∀ g ∈ addrKSet Fq ℓ G L.1, g • yL L = yL L) :
    ∃ zP : Y,
      zP ∈ orbitHull (G := G) x ∧
      (∀ g ∈ addrKSet Fq ℓ G P.1, g • zP = zP) ∧
      let sub1P := Finset.univ.filter fun L : Sub1 Fq ℓ => L.1 ≤ P.1
      let eP : ℝ := (∑ L ∈ sub1P, dist y0 (yL L) ^ 2) / ((Fintype.card Fq + 1 : ℕ) : ℝ)
      (1 / 2 : ℝ) * dist zP y0 ^ 2 +
        (1 / 2 : ℝ) * ((∑ L ∈ sub1P, dist zP (yL L) ^ 2) / ((Fintype.card Fq + 1 : ℕ) : ℝ)) ≤
        (3 / 4 : ℝ) * eP := by
  have hvan_hull := vanishing_fixes_orbitHull hiso x hvan
  rcases exists_plane_proj P.1 P.2 with ⟨πP, hπP_inj, _⟩
  let eDir : Fq ⊕ Unit ≃ { L : Sub1 Fq ℓ // L.1 ≤ P.1 } := sub1InPlaneEquiv P.1 P.2 πP hπP_inj
  -- Base naming `p` (in affine form with `A = 0` so `affNaming_balanced_one` & `pf.hA` apply)
  let p : ∀ h, Equiv.Perm (Fin (2 ^ h)) → addrI Fq ℓ h → (Fin 1 → addrU Fq ℓ h × addrU Fq ℓ h) :=
    fun h _ ι _ =>
      (fun t => (πP (fun j => ι.1 j t)).1 + ((0 : (Fin addrM → Fq) →ₗ[Fq] Fq × Fq) (fun s => ι.2.2 s t)).1,
       fun t => (πP (fun j => ι.1 j t)).2 + ((0 : (Fin addrM → Fq) →ₗ[Fq] Fq × Fq) (fun s => ι.2.2 s t)).2)
  have hp_simp : ∀ h π (ι : addrI Fq ℓ h) (k : Fin 1),
      p h π ι k = (fun t => (πP (fun j => ι.1 j t)).1, fun t => (πP (fun j => ι.1 j t)).2) := by
    intro h π ι k; simp [p]
  have hp_bal : addrIsBalanced Fq ℓ P.1 1 p := fun h _ ι₀ w₁ w₂ =>
    affNaming_balanced_one P.1 P.2 πP hπP_inj (fun _ => 0) ι₀ w₁ w₂
  have hp_feas : pf.FeasP 1 p := pf.hA πP hπP_inj 1 (fun _ => 0) hp_bal
  -- Stabilizers of `p` and `θ_d ∘ p` in `K_P`
  have hstab0 : ∀ g ∈ addrKSet Fq ℓ G P.1,
      (∀ h π (ι : addrI Fq ℓ h),
        (fun t => (πP (fun j => ((g.1 h π)⁻¹ ι).1 j t)).1,
         fun t => (πP (fun j => ((g.1 h π)⁻¹ ι).1 j t)).2) =
        (fun t => (πP (fun j => ι.1 j t)).1, fun t => (πP (fun j => ι.1 j t)).2)) →
      g ∈ addrKSet Fq ℓ G ⊥ := by
    intro g hg hp_eq h π ι t
    rw [Submodule.mem_bot]
    have hdiffP : (fun j => (g.1 h π ι).1 j t - ι.1 j t) ∈ P.1 := hg h π ι t
    have hpe := hp_eq h π (g.1 h π ι)
    have hinv : (g.1 h π)⁻¹ (g.1 h π ι) = ι := by
      change (g.1 h π).symm (g.1 h π ι) = ι; exact Equiv.symm_apply_apply _ _
    rw [hinv] at hpe
    have h1 := congrFun (congrArg Prod.fst hpe) t
    have h2 := congrFun (congrArg Prod.snd hpe) t
    have hvec : (fun j => (g.1 h π ι).1 j t - ι.1 j t) =
        (fun j => (g.1 h π ι).1 j t) - (fun j => ι.1 j t) := rfl
    have hπ0 : πP (fun j => (g.1 h π ι).1 j t - ι.1 j t) = 0 := by
      rw [hvec, map_sub]
      apply Prod.ext
      · simp only [Prod.fst_sub, Prod.fst_zero, sub_eq_zero]; exact h1.symm
      · simp only [Prod.snd_sub, Prod.snd_zero, sub_eq_zero]; exact h2.symm
    exact hπP_inj _ hdiffP hπ0
  let thetaDir : Fq ⊕ Unit → (∀ h, addrU Fq ℓ h × addrU Fq ℓ h → addrU Fq ℓ h) := fun d _ xy t =>
    match d with
    | Sum.inl s => xy.2 t - s * xy.1 t
    | Sum.inr () => xy.1 t
  have hstabL : ∀ (d : Fq ⊕ Unit) (g : G), g ∈ addrKSet Fq ℓ G P.1 →
      (∀ h π (ι : addrI Fq ℓ h),
        thetaDir d h (p h π ((g.1 h π)⁻¹ ι) 0) = thetaDir d h (p h π ι 0)) →
      g ∈ addrKSet Fq ℓ G (eDir d).1.1 := by
    intro d g hg hθ h π ι t
    have hdiffP : (fun j => (g.1 h π ι).1 j t - ι.1 j t) ∈ P.1 := hg h π ι t
    have hker := sub1InPlaneEquiv_ker P.1 P.2 πP hπP_inj _ hdiffP
    have hθe := congrFun (hθ h π (g.1 h π ι)) t
    have hinv : (g.1 h π)⁻¹ (g.1 h π ι) = ι := by
      change (g.1 h π).symm (g.1 h π ι) = ι; exact Equiv.symm_apply_apply _ _
    rw [hinv] at hθe
    have hvec : (fun j => (g.1 h π ι).1 j t - ι.1 j t) =
        (fun j => (g.1 h π ι).1 j t) - (fun j => ι.1 j t) := rfl
    rcases d with s | ⟨⟩
    · rw [hker.1 s, hvec, map_sub]
      simp only [thetaDir, hp_simp h π, Prod.fst_sub, Prod.snd_sub] at hθe ⊢
      linear_combination -hθe
    · rw [hker.2, hvec, map_sub]
      simp only [thetaDir, hp_simp h π, Prod.fst_sub] at hθe ⊢
      linear_combination -hθe
  have hx_wd : ∀ (g₁ g₂ : G), g₁ ∈ addrKSet Fq ℓ G P.1 → g₂ ∈ addrKSet Fq ℓ G P.1 →
      (∀ h π (ι : addrI Fq ℓ h),
        (fun t => (πP (fun j => ((g₁.1 h π)⁻¹ ι).1 j t)).1,
         fun t => (πP (fun j => ((g₁.1 h π)⁻¹ ι).1 j t)).2) =
        (fun t => (πP (fun j => ((g₂.1 h π)⁻¹ ι).1 j t)).1,
         fun t => (πP (fun j => ((g₂.1 h π)⁻¹ ι).1 j t)).2)) →
      g₁ • y0 = g₂ • y0 := by
    intro g₁ g₂ h1 h2 heq
    have hprod : g₁⁻¹ * g₂ ∈ addrKSet Fq ℓ G ⊥ := by
      refine hstab0 (g₁⁻¹ * g₂) (addrKSet_mul P.1 (addrKSet_inv P.1 h1) h2) fun h π ι => ?_
      have hrew : ((g₁⁻¹ * g₂).1 h π)⁻¹ ι = (g₂.1 h π)⁻¹ (g₁.1 h π ι) := by
        simp [Equiv.Perm.mul_apply]
      rw [hrew, ← heq h π (g₁.1 h π ι)]
      have : (g₁.1 h π)⁻¹ (g₁.1 h π ι) = ι := by
        change (g₁.1 h π).symm (g₁.1 h π ι) = ι; exact Equiv.symm_apply_apply _ _
      rw [this]
    have hfix := hy0fix (g₁⁻¹ * g₂) hprod
    have := congrArg (g₁ • ·) hfix
    simpa [mul_smul] using this.symm
  have hyL_wd : ∀ (d : Fq ⊕ Unit) (g₁ g₂ : G), g₁ ∈ addrKSet Fq ℓ G P.1 → g₂ ∈ addrKSet Fq ℓ G P.1 →
      (∀ h π (ι : addrI Fq ℓ h),
        thetaDir d h (p h π ((g₁.1 h π)⁻¹ ι) 0) = thetaDir d h (p h π ((g₂.1 h π)⁻¹ ι) 0)) →
      g₁ • yL (eDir d).1 = g₂ • yL (eDir d).1 := by
    intro d g₁ g₂ h1 h2 heq
    have hprod : g₁⁻¹ * g₂ ∈ addrKSet Fq ℓ G (eDir d).1.1 := by
      refine hstabL d (g₁⁻¹ * g₂) (addrKSet_mul P.1 (addrKSet_inv P.1 h1) h2) fun h π ι => ?_
      have hrew : ((g₁⁻¹ * g₂).1 h π)⁻¹ ι = (g₂.1 h π)⁻¹ (g₁.1 h π ι) := by
        simp [Equiv.Perm.mul_apply]
      rw [hrew, ← heq h π (g₁.1 h π ι)]
      have : (g₁.1 h π)⁻¹ (g₁.1 h π ι) = ι := by
        change (g₁.1 h π).symm (g₁.1 h π ι) = ι; exact Equiv.symm_apply_apply _ _
      rw [this]
    have hfix := hyLfix (eDir d).1 (g₁⁻¹ * g₂) hprod
    have := congrArg (g₁ • ·) hfix
    simpa [mul_smul] using this.symm
  -- Build degree-`addrM` extension `FQ` and `gOf : FQ × FQ → G`
  rcases exists_fin_field_ext Fq addrM addrM_pos with
    ⟨FQ, instFieldFQ, instFinFQ, instAlgFQ, hfinFQ⟩
  let _ : Field FQ := instFieldFQ
  let _ : Fintype FQ := instFinFQ
  let _ : Algebra Fq FQ := instAlgFQ
  let eQ : FQ ≃ₗ[Fq] (Fin addrM → Fq) :=
    LinearEquiv.ofFinrankEq FQ (Fin addrM → Fq) (by rw [hfinFQ, Module.finrank_fin_fun])
  let nu : FQ × FQ → ∀ h, Equiv.Perm (Fin (2 ^ h)) → addrI Fq ℓ h →
      (Fin 1 → addrU Fq ℓ h × addrU Fq ℓ h) :=
    fun ab h _ ι _ =>
      (fun t => (πP (fun j => ι.1 j t)).1 + (addrAPair eQ ab (fun s => ι.2.2 s t)).1,
       fun t => (πP (fun j => ι.1 j t)).2 + (addrAPair eQ ab (fun s => ι.2.2 s t)).2)
  have hnu_ex : ∀ ab : FQ × FQ, ∃ g ∈ addrKSet Fq ℓ G P.1,
      ∀ h π ι, nu ab h π ι = p h π ((g.1 h π)⁻¹ ι) := by
    intro ab
    have hbal : addrIsBalanced Fq ℓ P.1 1 (nu ab) := fun h _ ι₀ w₁ w₂ =>
      affNaming_balanced_one P.1 P.2 πP hπP_inj (fun _ => addrAPair eQ ab) ι₀ w₁ w₂
    exact pf.hC 1 (Or.inl rfl) p (nu ab) hp_bal hbal hp_feas
      (pf.hA πP hπP_inj 1 (fun _ => addrAPair eQ ab) hbal)
  let gOf : FQ × FQ → G := fun ab => Classical.choose (hnu_ex ab)
  have hgOf_mem : ∀ ab : FQ × FQ, gOf ab ∈ addrKSet Fq ℓ G P.1 := fun ab =>
    (Classical.choose_spec (hnu_ex ab)).1
  have hgOf_eq_p : ∀ (ab : FQ × FQ) h π ι, nu ab h π ι = p h π (((gOf ab).1 h π)⁻¹ ι) :=
    fun ab => (Classical.choose_spec (hnu_ex ab)).2
  have hgOf_eq : ∀ (ab : FQ × FQ) h π (ι : addrI Fq ℓ h) (k : Fin 1),
      (fun t => (πP (fun j => ι.1 j t)).1 + (addrAPair eQ ab (fun s => ι.2.2 s t)).1,
       fun t => (πP (fun j => ι.1 j t)).2 + (addrAPair eQ ab (fun s => ι.2.2 s t)).2) =
      (fun t => (πP (fun j => (((gOf ab).1 h π)⁻¹ ι).1 j t)).1,
       fun t => (πP (fun j => (((gOf ab).1 h π)⁻¹ ι).1 j t)).2) := by
    intro ab h π ι k
    have h1 := congrFun (hgOf_eq_p ab h π ι) k
    rw [hp_simp h π _ k] at h1; exact h1
  -- Placement `(px, ly)`, barycenter `b₀`, `(I2)` bound, and orbit diameter bound
  let px : FQ × FQ → Y := fun ab => gOf ab • y0
  let ly : (Fq × FQ) ⊕ FQ → Y := fun l =>
    match l with
    | Sum.inl (s, b) => gOf (0, b) • yL (eDir (Sum.inl s)).1
    | Sum.inr b => gOf (b, 0) • yL (eDir (Sum.inr ())).1
  have hinc_dist : ∀ (ab : FQ × FQ) (l : (Fq × FQ) ⊕ FQ),
      (match l with
        | Sum.inl (s, b) => ab.2 = algebraMap Fq FQ s * ab.1 + b
        | Sum.inr b => ab.1 = b) →
      dist (px ab) (ly l) =
        match l with
        | Sum.inl (s, _) => dist y0 (yL (eDir (Sum.inl s)).1)
        | Sum.inr _ => dist y0 (yL (eDir (Sum.inr ())).1) := by
    intro ab l hinc
    rcases l with ⟨s, b⟩ | b
    · have hly_eq : ly (Sum.inl (s, b)) = gOf ab • yL (eDir (Sum.inl s)).1 := by
        dsimp only [ly]
        refine hyL_wd (Sum.inl s) (gOf (0, b)) (gOf ab) (hgOf_mem _) (hgOf_mem _) fun h π ι => ?_
        rw [← hgOf_eq_p (0, b) h π ι, ← hgOf_eq_p ab h π ι]
        funext t
        dsimp only [thetaDir, nu]
        rw [addrAPair_apply, addrAPair_apply]
        have hlin : eQ ab.2 = s • eQ ab.1 + eQ b := by
          have hb_eq : ab.2 = s • ab.1 + b := by rw [Algebra.smul_def]; exact hinc
          rw [hb_eq, map_add, map_smul]
        have hsum_eq : ∑ i : Fin addrM, eQ ab.2 i * ι.2.2 i t =
            s * (∑ i : Fin addrM, eQ ab.1 i * ι.2.2 i t) + ∑ i : Fin addrM, eQ b i * ι.2.2 i t := by
          rw [hlin]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
            Finset.mul_sum, mul_assoc]
        simp only [map_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
        rw [hsum_eq]; ring
      rw [hly_eq]; exact hiso (gOf ab) y0 _
    · have hly_eq : ly (Sum.inr b) = gOf ab • yL (eDir (Sum.inr ())).1 := by
        dsimp only [ly]
        refine hyL_wd (Sum.inr ()) (gOf (b, 0)) (gOf ab) (hgOf_mem _) (hgOf_mem _) fun h π ι => ?_
        rw [← hgOf_eq_p (b, 0) h π ι, ← hgOf_eq_p ab h π ι]
        funext t
        dsimp only [thetaDir, nu]
        rw [addrAPair_apply, addrAPair_apply]
        have ha : ab.1 = b := hinc
        rw [ha]
      rw [hly_eq]; exact hiso (gOf ab) y0 _
  let b₀ : Y := unifBary px
  let A : ℝ := (∑ ab : FQ × FQ, dist b₀ (px ab) ^ 2) / (Fintype.card (FQ × FQ) : ℝ)
  have hb₀H : b₀ ∈ orbitHull (G := G) x :=
    orbitHull_unifBary_mem x px fun ab => orbitHull_smul_mem hiso x (gOf ab) hy0H
  have hIncI2 := plane_I2_energy_bound addrM_pos hfinFQ P eDir hInc y0 yL px ly hinc_dist
  have horbit_diam : ∀ g ∈ addrKSet Fq ℓ G P.1, dist b₀ (g • b₀) ≤ (4 / 100 : ℝ) * Real.sqrt A :=
    plane_orbit_diam hq hℓ hfinFQ eQ P pf πP hπP_inj hiso x y0 hy0H hvan_hull gOf hgOf_mem
      hgOf_eq hx_wd
  -- Take circumcenter `zP` of the bounded orbit `K_P • b₀`
  let Orb : Set Y := { y : Y | ∃ g ∈ addrKSet Fq ℓ G P.1, y = g • b₀ }
  have hOrb_ne : Orb.Nonempty := ⟨b₀, 1, addrKSet_one P.1, (one_smul G b₀).symm⟩
  have hOrb_bdd : Bornology.IsBounded Orb := by
    rw [Metric.isBounded_iff_subset_closedBall b₀]
    refine ⟨(4 / 100 : ℝ) * Real.sqrt A, ?_⟩
    rintro y ⟨g, hg, rfl⟩
    rw [Metric.mem_closedBall, dist_comm]; exact horbit_diam g hg
  have hOrb_H : Orb ⊆ orbitHull (G := G) x := by
    rintro y ⟨g, _, rfl⟩; exact orbitHull_smul_mem hiso x g hb₀H
  let zP : Y := globCircum Orb hOrb_ne hOrb_bdd
  have hzP_H : zP ∈ orbitHull (G := G) x := orbitHull_globCircum_mem x Orb hOrb_ne hOrb_bdd hOrb_H
  have hzP_fix : ∀ g ∈ addrKSet Fq ℓ G P.1, g • zP = zP := by
    intro g hg
    refine iso_fixes_globCircum Orb hOrb_ne hOrb_bdd (fun y => g • y) (hiso g) ?_
    ext y; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨g * u, addrKSet_mul P.1 hg hu, (mul_smul g u b₀).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(g⁻¹ * u) • b₀, ⟨g⁻¹ * u, addrKSet_mul P.1 (addrKSet_inv P.1 hg) hu, rfl⟩,
        by simp [mul_smul]⟩
  have hzP_b0 : dist zP b₀ ≤ (4 / 100 : ℝ) * Real.sqrt A := by
    rw [dist_comm]
    exact globCircum_dist_le Orb hOrb_ne hOrb_bdd b₀ ((4 / 100 : ℝ) * Real.sqrt A) (by positivity)
      (fun w hw => by rcases hw with ⟨g, hg, rfl⟩; exact horbit_diam g hg)
  -- Convert `dist zP y0 ^ 2` and `𝔼_{L ≤ P} dist zP (yL L) ^ 2` to averages over `px, ly`
  let sub1P := Finset.univ.filter fun L : Sub1 Fq ℓ => L.1 ≤ P.1
  let eP : ℝ := (∑ L ∈ sub1P, dist y0 (yL L) ^ 2) / ((Fintype.card Fq + 1 : ℕ) : ℝ)
  have hzP_y0_avg :
      dist zP y0 ^ 2 = (∑ ab : FQ × FQ, dist zP (px ab) ^ 2) / (Fintype.card (FQ × FQ) : ℝ) := by
    have hpos : (0 : ℝ) < (Fintype.card (FQ × FQ) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := FQ × FQ)
    have heq : ∀ ab : FQ × FQ, dist zP (px ab) = dist zP y0 := fun ab => by
      dsimp only [px]
      conv_lhs => rw [← hzP_fix (gOf ab) (hgOf_mem ab)]
      exact hiso (gOf ab) zP y0
    simp_rw [heq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']
  have hzP_ly_avg :
      (∑ L ∈ sub1P, dist zP (yL L) ^ 2) / ((Fintype.card Fq + 1 : ℕ) : ℝ) =
      (∑ l : (Fq × FQ) ⊕ FQ, dist zP (ly l) ^ 2) / (Fintype.card ((Fq × FQ) ⊕ FQ) : ℝ) := by
    have hly_d : ∀ l : (Fq × FQ) ⊕ FQ,
        dist zP (ly l) =
          match l with
          | Sum.inl (s, _) => dist zP (yL (eDir (Sum.inl s)).1)
          | Sum.inr _ => dist zP (yL (eDir (Sum.inr ())).1) := by
      rintro (⟨s, b⟩ | b)
      · dsimp only [ly]
        conv_lhs => rw [← hzP_fix (gOf (0, b)) (hgOf_mem _)]
        exact hiso (gOf (0, b)) zP _
      · dsimp only [ly]
        conv_lhs => rw [← hzP_fix (gOf (b, 0)) (hgOf_mem _)]
        exact hiso (gOf (b, 0)) zP _
    let Q := Fintype.card FQ
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast Fintype.card_pos (α := FQ)
    have hq1pos : (0 : ℝ) < ((Fintype.card Fq + 1 : ℕ) : ℝ) := by positivity
    have hcard_L :
        (Fintype.card ((Fq × FQ) ⊕ FQ) : ℝ) = ((Fintype.card Fq + 1 : ℕ) : ℝ) * (Q : ℝ) := by
      rw [Fintype.card_sum, Fintype.card_prod]; push_cast [Q]; ring
    have hsum_L : ∑ l : (Fq × FQ) ⊕ FQ, dist zP (ly l) ^ 2 =
        (Q : ℝ) * ∑ L ∈ sub1P, dist zP (yL L) ^ 2 := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp_rw [hly_d]
      have hleft : ∑ s : Fq, ∑ _b : FQ, dist zP (yL (eDir (Sum.inl s)).1) ^ 2 =
          (Q : ℝ) * ∑ s : Fq, dist zP (yL (eDir (Sum.inl s)).1) ^ 2 := by
        simp [Q, Finset.mul_sum]
      have hright : ∑ _b : FQ, dist zP (yL (eDir (Sum.inr ())).1) ^ 2 =
          (Q : ℝ) * dist zP (yL (eDir (Sum.inr ())).1) ^ 2 := by simp [Q]
      rw [hleft, hright, ← mul_add]
      congr 1
      have hdir : (∑ s : Fq, dist zP (yL (eDir (Sum.inl s)).1) ^ 2) +
            dist zP (yL (eDir (Sum.inr ())).1) ^ 2 =
          ∑ d : Fq ⊕ Unit, dist zP (yL (eDir d).1) ^ 2 := by
        rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
      rw [hdir]
      refine Finset.sum_bij (fun d _ => (eDir d).1) ?_ ?_ ?_ ?_
      · intro d _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eDir d).2⟩
      · intro d₁ _ d₂ _ h; exact eDir.injective (Subtype.ext h)
      · intro L hL
        have hLP : L.1 ≤ P.1 := (Finset.mem_filter.mp hL).2
        exact ⟨eDir.symm ⟨L, hLP⟩, Finset.mem_univ _, by simp⟩
      · intro _ _; rfl
    rw [hsum_L, hcard_L]
    field_simp [hQpos.ne', hq1pos.ne']
  refine ⟨zP, hzP_H, hzP_fix, ?_⟩
  change (1 / 2 : ℝ) * dist zP y0 ^ 2 +
      (1 / 2 : ℝ) * ((∑ L ∈ sub1P, dist zP (yL L) ^ 2) / ((Fintype.card Fq + 1 : ℕ) : ℝ)) ≤
      (3 / 4 : ℝ) * eP
  rw [hzP_y0_avg, hzP_ly_avg]
  exact plane_minkowski_bound hq px ly b₀ zP eP hIncI2 hzP_b0

end PlaneTarget

/-! ## Section 4.6: Contraction, Cauchy convergence, and Lemma 6.3 (Part 3) -/

section ContractionAndFixedPoint

/-- Finite `L^2` Minkowski inequality `√(∑ (u + v)^2) ≤ √(∑ u^2) + √(∑ v^2)`. -/
private lemma fin_l2_minkowski {α : Type} [Fintype α] (u v : α → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) :
    Real.sqrt (∑ a : α, (u a + v a) ^ 2) ≤
      Real.sqrt (∑ a : α, u a ^ 2) + Real.sqrt (∑ a : α, v a ^ 2) := by
  have hcs : (∑ a : α, u a * v a) ^ 2 ≤ (∑ a : α, u a ^ 2) * (∑ a : α, v a ^ 2) := by
    have h0 : (0 : ℝ) ≤ ∑ a : α, ∑ b : α, (u a * v b - u b * v a) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ a : α, ∑ b : α, (u a * v b - u b * v a) ^ 2 =
        2 * (∑ a : α, u a ^ 2) * (∑ a : α, v a ^ 2) - 2 * (∑ a : α, u a * v a) ^ 2 := by
      have hterm : ∀ a b : α, (u a * v b - u b * v a) ^ 2 =
          u a ^ 2 * v b ^ 2 + u b ^ 2 * v a ^ 2 - 2 * ((u a * v a) * (u b * v b)) := by
        intro a b; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    linarith
  have hU : 0 ≤ ∑ a : α, u a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV : 0 ≤ ∑ a : α, v a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hUV : 0 ≤ ∑ a : α, u a * v a := Finset.sum_nonneg fun a _ => mul_nonneg (hu a) (hv a)
  have hdot : ∑ a : α, u a * v a ≤ Real.sqrt (∑ a : α, u a ^ 2) * Real.sqrt (∑ a : α, v a ^ 2) := by
    rw [← Real.sqrt_mul hU, ← Real.sqrt_sq hUV]
    exact Real.sqrt_le_sqrt hcs
  have hsq : ∑ a : α, (u a + v a) ^ 2 ≤
      (Real.sqrt (∑ a : α, u a ^ 2) + Real.sqrt (∑ a : α, v a ^ 2)) ^ 2 := by
    have hexp1 : ∑ a : α, (u a + v a) ^ 2 =
        (∑ a : α, u a ^ 2) + 2 * (∑ a : α, u a * v a) + (∑ a : α, v a ^ 2) := by
      simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hexp2 : (Real.sqrt (∑ a : α, u a ^ 2) + Real.sqrt (∑ a : α, v a ^ 2)) ^ 2 =
        (∑ a : α, u a ^ 2) + 2 * (Real.sqrt (∑ a : α, u a ^ 2) * Real.sqrt (∑ a : α, v a ^ 2)) +
        (∑ a : α, v a ^ 2) := by
      ring_nf; rw [Real.sq_sqrt hU, Real.sq_sqrt hV]
    linarith
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

/-- A sequence in a metric space with geometrically decaying consecutive steps is Cauchy. -/
private lemma cauchySeq_of_step_geom {Y : Type} [MetricSpace Y] (u : ℕ → Y)
    (C r : ℝ) (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ n : ℕ, dist (u (n + 1)) (u n) ≤ C * r ^ n) :
    CauchySeq u := by
  have hdist_le : ∀ m n : ℕ, m ≤ n → dist (u m) (u n) ≤ C * r ^ m / (1 - r) := by
    intro m n hmn
    have htele : ∀ k : ℕ, dist (u m) (u (m + k)) ≤ ∑ j ∈ Finset.range k, C * r ^ (m + j) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← add_assoc]
        have ht := dist_triangle (u m) (u (m + k)) (u (m + k + 1))
        have hs := hstep (m + k)
        rw [dist_comm] at hs
        linarith
    have hgeom : ∀ k : ℕ, ∑ j ∈ Finset.range k, C * r ^ (m + j) ≤ C * r ^ m / (1 - r) := by
      intro k
      have hfac : ∑ j ∈ Finset.range k, C * r ^ (m + j) =
          (C * r ^ m) * ∑ j ∈ Finset.range k, r ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
      rw [hfac, geom_sum_eq (ne_of_lt hr1)]
      have h1r : 0 < 1 - r := by linarith
      have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
      have hle : (r ^ k - 1) / (r - 1) ≤ 1 / (1 - r) := by
        rw [show (r ^ k - 1) / (r - 1) = (1 - r ^ k) / (1 - r) by
          have : r - 1 = -(1 - r) := by ring
          have : r ^ k - 1 = -(1 - r ^ k) := by ring
          rw [‹r - 1 = -(1 - r)›, ‹r ^ k - 1 = -(1 - r ^ k)›, neg_div_neg_eq]]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1r)
      calc
        C * r ^ m * ((r ^ k - 1) / (r - 1)) ≤ C * r ^ m * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg hC (pow_nonneg hr0 m))
        _ = C * r ^ m / (1 - r) := by ring
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact le_trans (htele k) (hgeom k)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have h1r : 0 < 1 - r := by linarith
  have htend : Tendsto (fun N : ℕ => C * r ^ N / (1 - r)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    simpa using (h1.const_mul C).div_const (1 - r)
  rcases (Metric.tendsto_atTop.mp htend) ε hε with ⟨N, hN⟩
  refine ⟨N, fun m hm n hn => ?_⟩
  have hN_lt : C * r ^ N / (1 - r) < ε := by
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (mul_nonneg hC (pow_nonneg hr0 N)) (le_of_lt h1r))] at h
    exact h
  have hpow_mono : ∀ k, N ≤ k → C * r ^ k / (1 - r) ≤ C * r ^ N / (1 - r) := fun k hk =>
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 (le_of_lt hr1) hk) hC) (le_of_lt h1r)
  rcases le_total m n with hle | hle
  · exact lt_of_le_of_lt (hdist_le m n hle) (lt_of_le_of_lt (hpow_mono m hm) hN_lt)
  · rw [dist_comm]
    exact lt_of_le_of_lt (hdist_le n m hle) (lt_of_le_of_lt (hpow_mono n hn) hN_lt)

/-! Flag sum regrouping lemmas. -/

private lemma flag_sum_by_L {Fq : Type} [Field Fq] {ℓ : ℕ}
    [Fintype (Sub1 Fq ℓ)] [Fintype (Sub2 Fq ℓ)] [Fintype (Flag Fq ℓ)]
    (f : Sub1 Fq ℓ → Sub2 Fq ℓ → ℝ) :
    ∑ fl : Flag Fq ℓ, f fl.1.1 fl.1.2 =
      ∑ L : Sub1 Fq ℓ, ∑ P ∈ Finset.univ.filter (fun P : Sub2 Fq ℓ => L.1 ≤ P.1), f L P := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun fl : Flag Fq ℓ => fl.1.1)
    (t := (Finset.univ : Finset (Sub1 Fq ℓ))) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun L _ => ?_
  refine Finset.sum_bij (fun fl _ => fl.1.2) ?_ ?_ ?_ ?_
  · intro fl hfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfl ⊢
    rw [← hfl]; exact fl.2
  · intro fl₁ h₁ fl₂ h₂ hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact Subtype.ext (Prod.ext (h₁.trans h₂.symm) hP)
  · intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    exact ⟨⟨(L, P), hP⟩, by simp, rfl⟩
  · intro fl hfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfl
    rw [hfl]

private lemma flag_sum_by_P {Fq : Type} [Field Fq] {ℓ : ℕ}
    [Fintype (Sub1 Fq ℓ)] [Fintype (Sub2 Fq ℓ)] [Fintype (Flag Fq ℓ)]
    (f : Sub1 Fq ℓ → Sub2 Fq ℓ → ℝ) :
    ∑ fl : Flag Fq ℓ, f fl.1.1 fl.1.2 =
      ∑ P : Sub2 Fq ℓ, ∑ L ∈ Finset.univ.filter (fun L : Sub1 Fq ℓ => L.1 ≤ P.1), f L P := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun fl : Flag Fq ℓ => fl.1.2)
    (t := (Finset.univ : Finset (Sub2 Fq ℓ))) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun P _ => ?_
  refine Finset.sum_bij (fun fl _ => fl.1.1) ?_ ?_ ?_ ?_
  · intro fl hfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfl ⊢
    rw [← hfl]; exact fl.2
  · intro fl₁ h₁ fl₂ h₂ hL
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact Subtype.ext (Prod.ext hL (h₁.trans h₂.symm))
  · intro L hL
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
    exact ⟨⟨(L, P), hL⟩, by simp, rfl⟩
  · intro fl hfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfl
    rw [hfl]

private lemma flag_avg_L {Fq : Type} [Field Fq] [Fintype Fq] {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    [Fintype (Sub1 Fq ℓ)] [Fintype (Sub2 Fq ℓ)] [Fintype (Flag Fq ℓ)]
    (f : Sub1 Fq ℓ → ℝ) :
    (∑ fl : Flag Fq ℓ, f fl.1.1) / (Fintype.card (Flag Fq ℓ) : ℝ) =
      (∑ L : Sub1 Fq ℓ, f L) / (Fintype.card (Sub1 Fq ℓ) : ℝ) := by
  rcases flag_double_count (Fq := Fq) hℓ with ⟨hd1, _, _, hdegL, _, hdFL, hLcnt, _⟩
  let degL : ℕ := Fintype.card (Flag Fq ℓ) / Fintype.card (Sub1 Fq ℓ)
  have hdFL' : Fintype.card (Flag Fq ℓ) = Fintype.card (Sub1 Fq ℓ) * degL := hdFL
  rw [flag_sum_by_L (fun L _ => f L)]
  have hinner : ∀ L : Sub1 Fq ℓ,
      ∑ _P ∈ Finset.univ.filter (fun P : Sub2 Fq ℓ => L.1 ≤ P.1), f L = (degL : ℝ) * f L := by
    intro L; rw [Finset.sum_const, hLcnt L, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun L _ => hinner L, ← Finset.mul_sum, hdFL']
  push_cast
  have hd1_pos : (0 : ℝ) < (Fintype.card (Sub1 Fq ℓ) : ℝ) := by exact_mod_cast hd1
  have hdegL_pos : (0 : ℝ) < (degL : ℝ) := by exact_mod_cast hdegL
  field_simp [hd1_pos.ne', hdegL_pos.ne']

private lemma flag_avg_P {Fq : Type} [Field Fq] [Fintype Fq] {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    [Fintype (Sub1 Fq ℓ)] [Fintype (Sub2 Fq ℓ)] [Fintype (Flag Fq ℓ)]
    (g : Sub2 Fq ℓ → ℝ) :
    (∑ fl : Flag Fq ℓ, g fl.1.2) / (Fintype.card (Flag Fq ℓ) : ℝ) =
      (∑ P : Sub2 Fq ℓ, g P) / (Fintype.card (Sub2 Fq ℓ) : ℝ) := by
  rcases flag_double_count (Fq := Fq) hℓ with ⟨_, hd2, _, _, hdFP, _, _, hPcnt⟩
  rw [flag_sum_by_P (fun _ P => g P)]
  have hinner : ∀ P : Sub2 Fq ℓ,
      ∑ _L ∈ Finset.univ.filter (fun L : Sub1 Fq ℓ => L.1 ≤ P.1), g P =
        ((Fintype.card Fq + 1 : ℕ) : ℝ) * g P := by
    intro P; rw [Finset.sum_const, hPcnt P, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun P _ => hinner P, ← Finset.mul_sum, hdFP]
  push_cast
  have hd2_pos : (0 : ℝ) < (Fintype.card (Sub2 Fq ℓ) : ℝ) := by exact_mod_cast hd2
  have hq1_pos : (0 : ℝ) < ((Fintype.card Fq : ℝ) + 1) := by positivity
  field_simp [hd2_pos.ne', hq1_pos.ne']

/-! Bare flag configurations `(y_0, y_L, y_P)`, flag energy `E`, and flag `L^2` distance `D`. -/

private structure FlagCfg (Fq : Type) [Field Fq] (ℓ : ℕ) (Y : Type) where
  y0 : Y
  yL : Sub1 Fq ℓ → Y
  yP : Sub2 Fq ℓ → Y

private def constCfg {Fq : Type} [Field Fq] {ℓ : ℕ} {Y : Type} (u : Y) : FlagCfg Fq ℓ Y :=
  ⟨u, fun _ => u, fun _ => u⟩

private def segCfg {Fq : Type} [Field Fq] {ℓ : ℕ} {Y : Type} [MetricSpace Y]
    [SquaredMidpointSpace Y] (c z : FlagCfg Fq ℓ Y) : FlagCfg Fq ℓ Y :=
  ⟨SquaredMidpointSpace.seg c.y0 z.y0 (1 / 2),
   fun L => SquaredMidpointSpace.seg (c.yL L) (z.yL L) (1 / 2),
   fun P => SquaredMidpointSpace.seg (c.yP P) (z.yP P) (1 / 2)⟩

private def e0L {Fq : Type} [Field Fq] {ℓ : ℕ} [Fintype (Flag Fq ℓ)]
    {Y : Type} [MetricSpace Y] (c : FlagCfg Fq ℓ Y) : ℝ :=
  (∑ fl : Flag Fq ℓ, dist c.y0 (c.yL fl.1.1) ^ 2) / (Fintype.card (Flag Fq ℓ) : ℝ)

private def e0P {Fq : Type} [Field Fq] {ℓ : ℕ} [Fintype (Flag Fq ℓ)]
    {Y : Type} [MetricSpace Y] (c : FlagCfg Fq ℓ Y) : ℝ :=
  (∑ fl : Flag Fq ℓ, dist c.y0 (c.yP fl.1.2) ^ 2) / (Fintype.card (Flag Fq ℓ) : ℝ)

private def eLP {Fq : Type} [Field Fq] {ℓ : ℕ} [Fintype (Flag Fq ℓ)]
    {Y : Type} [MetricSpace Y] (c : FlagCfg Fq ℓ Y) : ℝ :=
  (∑ fl : Flag Fq ℓ, dist (c.yL fl.1.1) (c.yP fl.1.2) ^ 2) / (Fintype.card (Flag Fq ℓ) : ℝ)

private def flagEnergy {Fq : Type} [Field Fq] {ℓ : ℕ} [Fintype (Flag Fq ℓ)]
    {Y : Type} [MetricSpace Y] (c : FlagCfg Fq ℓ Y) : ℝ :=
  (e0L c + e0P c + eLP c) / 3

private def flagDistSq {Fq : Type} [Field Fq] {ℓ : ℕ} [Fintype (Flag Fq ℓ)]
    {Y : Type} [MetricSpace Y] (c₁ c₂ : FlagCfg Fq ℓ Y) : ℝ :=
  (∑ fl : Flag Fq ℓ,
    (dist c₁.y0 c₂.y0 ^ 2 + dist (c₁.yL fl.1.1) (c₂.yL fl.1.1) ^ 2 +
      dist (c₁.yP fl.1.2) (c₂.yP fl.1.2) ^ 2)) / (3 * (Fintype.card (Flag Fq ℓ) : ℝ))

private def flagDist {Fq : Type} [Field Fq] {ℓ : ℕ} [Fintype (Flag Fq ℓ)]
    {Y : Type} [MetricSpace Y] (c₁ c₂ : FlagCfg Fq ℓ Y) : ℝ :=
  Real.sqrt (flagDistSq c₁ c₂)

private lemma flagEnergy_nonneg {Fq : Type} [Field Fq] {ℓ : ℕ} [Fintype (Flag Fq ℓ)]
    {Y : Type} [MetricSpace Y] (c : FlagCfg Fq ℓ Y) : 0 ≤ flagEnergy c := by
  dsimp only [flagEnergy, e0L, e0P, eLP]
  have h1 : 0 ≤ (∑ fl : Flag Fq ℓ, dist c.y0 (c.yL fl.1.1) ^ 2) / (Fintype.card (Flag Fq ℓ) : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have h2 : 0 ≤ (∑ fl : Flag Fq ℓ, dist c.y0 (c.yP fl.1.2) ^ 2) / (Fintype.card (Flag Fq ℓ) : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have h3 : 0 ≤ (∑ fl : Flag Fq ℓ, dist (c.yL fl.1.1) (c.yP fl.1.2) ^ 2) / (Fintype.card (Flag Fq ℓ) : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  linarith

private lemma flagDist_symm {Fq : Type} [Field Fq] {ℓ : ℕ} [Fintype (Flag Fq ℓ)]
    {Y : Type} [MetricSpace Y] (c₁ c₂ : FlagCfg Fq ℓ Y) :
    flagDist c₁ c₂ = flagDist c₂ c₁ := by
  dsimp only [flagDist, flagDistSq]
  congr 2
  refine Finset.sum_congr rfl fun fl _ => by rw [dist_comm c₁.y0, dist_comm (c₁.yL _), dist_comm (c₁.yP _)]

private lemma flagDist_const {Fq : Type} [Field Fq] {ℓ : ℕ} [Fintype (Flag Fq ℓ)]
    (hF : 0 < Fintype.card (Flag Fq ℓ)) {Y : Type} [MetricSpace Y] (u v : Y) :
    flagDist (Fq := Fq) (ℓ := ℓ) (constCfg u) (constCfg v) = dist u v := by
  dsimp only [flagDist, flagDistSq, constCfg]
  have hFpos : (0 : ℝ) < (Fintype.card (Flag Fq ℓ) : ℝ) := by exact_mod_cast hF
  have hsum : (∑ _fl : Flag Fq ℓ, (dist u v ^ 2 + dist u v ^ 2 + dist u v ^ 2)) /
      (3 * (Fintype.card (Flag Fq ℓ) : ℝ)) = dist u v ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hFpos.ne']; ring
  rw [hsum, Real.sqrt_sq dist_nonneg]

private lemma flagDist_triangle {Fq : Type} [Field Fq] {ℓ : ℕ} [Fintype (Flag Fq ℓ)]
    (hF : 0 < Fintype.card (Flag Fq ℓ)) {Y : Type} [MetricSpace Y]
    (c₁ c₂ c₃ : FlagCfg Fq ℓ Y) :
    flagDist c₁ c₃ ≤ flagDist c₁ c₂ + flagDist c₂ c₃ := by
  let eval : FlagCfg Fq ℓ Y → Flag Fq ℓ × Fin 3 → Y := fun c p =>
    match p.2 with
    | ⟨0, _⟩ => c.y0
    | ⟨1, _⟩ => c.yL p.1.1.1
    | ⟨2, _⟩ => c.yP p.1.1.2
  have hsum_eq : ∀ a b : FlagCfg Fq ℓ Y,
      ∑ p : Flag Fq ℓ × Fin 3, dist (eval a p) (eval b p) ^ 2 =
      ∑ fl : Flag Fq ℓ,
        (dist a.y0 b.y0 ^ 2 + dist (a.yL fl.1.1) (b.yL fl.1.1) ^ 2 +
          dist (a.yP fl.1.2) (b.yP fl.1.2) ^ 2) := by
    intro a b
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun fl _ => by
      rw [Fin.sum_univ_three]
  have hdenom : (0 : ℝ) < 3 * (Fintype.card (Flag Fq ℓ) : ℝ) := by
    have : (0 : ℝ) < (Fintype.card (Flag Fq ℓ) : ℝ) := by exact_mod_cast hF
    linarith
  have htri : ∑ p : Flag Fq ℓ × Fin 3, dist (eval c₁ p) (eval c₃ p) ^ 2 ≤
      ∑ p : Flag Fq ℓ × Fin 3, (dist (eval c₁ p) (eval c₂ p) + dist (eval c₂ p) (eval c₃ p)) ^ 2 := by
    refine Finset.sum_le_sum fun p _ => ?_
    have ht := dist_triangle (eval c₁ p) (eval c₂ p) (eval c₃ p)
    nlinarith [dist_nonneg (x := eval c₁ p) (y := eval c₃ p)]
  have hmink := fin_l2_minkowski (fun p : Flag Fq ℓ × Fin 3 => dist (eval c₁ p) (eval c₂ p))
    (fun p => dist (eval c₂ p) (eval c₃ p)) (fun _ => dist_nonneg) (fun _ => dist_nonneg)
  have hrt : Real.sqrt (∑ p : Flag Fq ℓ × Fin 3, dist (eval c₁ p) (eval c₃ p) ^ 2) ≤
      Real.sqrt (∑ p : Flag Fq ℓ × Fin 3, dist (eval c₁ p) (eval c₂ p) ^ 2) +
      Real.sqrt (∑ p : Flag Fq ℓ × Fin 3, dist (eval c₂ p) (eval c₃ p) ^ 2) :=
    le_trans (Real.sqrt_le_sqrt htri) hmink
  have hdiv := div_le_div_of_nonneg_right hrt (Real.sqrt_nonneg (3 * (Fintype.card (Flag Fq ℓ) : ℝ)))
  have hrew : ∀ a b : FlagCfg Fq ℓ Y,
      Real.sqrt (∑ p : Flag Fq ℓ × Fin 3, dist (eval a p) (eval b p) ^ 2) /
        Real.sqrt (3 * (Fintype.card (Flag Fq ℓ) : ℝ)) = flagDist a b := by
    intro a b
    rw [← Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _), hsum_eq]
    rfl
  rw [add_div, hrew, hrew, hrew] at hdiv
  exact hdiv

/-- Contraction and displacement of one midpoint step `c' = seg c z (1/2)`. -/
private lemma flag_seg_contract_and_move {Fq : Type} [Field Fq] {ℓ : ℕ} [Fintype (Flag Fq ℓ)]
    (hF : 0 < Fintype.card (Flag Fq ℓ))
    {Y : Type} [MetricSpace Y] [SquaredMidpointSpace Y]
    (c z : FlagCfg Fq ℓ Y)
    (ht0 : (1 / 2 : ℝ) * ((∑ fl : Flag Fq ℓ,
      (dist z.y0 (c.yL fl.1.1) ^ 2 + dist z.y0 (c.yP fl.1.2) ^ 2)) / (Fintype.card (Flag Fq ℓ) : ℝ)) ≤
      (3 / 4 : ℝ) * eLP c)
    (htL : (1 / 2 : ℝ) * ((∑ fl : Flag Fq ℓ,
      (dist (z.yL fl.1.1) c.y0 ^ 2 + dist (z.yL fl.1.1) (c.yP fl.1.2) ^ 2)) /
        (Fintype.card (Flag Fq ℓ) : ℝ)) ≤
      (3 / 4 : ℝ) * e0P c)
    (htP : (1 / 2 : ℝ) * ((∑ fl : Flag Fq ℓ,
      (dist (z.yP fl.1.2) c.y0 ^ 2 + dist (z.yP fl.1.2) (c.yL fl.1.1) ^ 2)) /
        (Fintype.card (Flag Fq ℓ) : ℝ)) ≤
      (3 / 4 : ℝ) * e0L c) :
    flagEnergy (segCfg c z) ≤ (3 / 4 : ℝ) * flagEnergy c ∧
    flagDist (segCfg c z) c ≤ (1 / 2 : ℝ) * (1 + Real.sqrt 3 / 2) * Real.sqrt (flagEnergy c) := by
  have hFpos : (0 : ℝ) < (Fintype.card (Flag Fq ℓ) : ℝ) := by exact_mod_cast hF
  -- Contraction via Busemann convexity on opposite segments
  have hbuse : ∀ a a' b b' : Y,
      dist (SquaredMidpointSpace.seg a a' (1 / 2)) (SquaredMidpointSpace.seg b b' (1 / 2)) ^ 2 ≤
        (1 / 2 : ℝ) * dist a b' ^ 2 + (1 / 2 : ℝ) * dist a' b ^ 2 := by
    intro a a' b b'
    have hsym : SquaredMidpointSpace.seg b b' (1 / 2) = SquaredMidpointSpace.seg b' b (1 / 2) := by
      have := sm_seg_symm b b' (1 / 2) (by norm_num) (by norm_num)
      norm_num at this; exact this
    rw [hsym]
    have hb := sm_busemann a a' b' b (1 / 2) (by norm_num) (by norm_num)
    norm_num at hb
    nlinarith [sq_nonneg (dist a b' - dist a' b),
      dist_nonneg (x := SquaredMidpointSpace.seg a a' (1 / 2))
        (y := SquaredMidpointSpace.seg b' b (1 / 2))]
  have hcontract : flagEnergy (segCfg c z) ≤ (3 / 4 : ℝ) * flagEnergy c := by
    have hsum_le :
        (∑ fl : Flag Fq ℓ,
          (dist (segCfg c z).y0 ((segCfg c z).yL fl.1.1) ^ 2 +
           dist (segCfg c z).y0 ((segCfg c z).yP fl.1.2) ^ 2 +
           dist ((segCfg c z).yL fl.1.1) ((segCfg c z).yP fl.1.2) ^ 2)) ≤
        (1 / 2 : ℝ) * (∑ fl : Flag Fq ℓ, (dist z.y0 (c.yL fl.1.1) ^ 2 + dist z.y0 (c.yP fl.1.2) ^ 2)) +
        (1 / 2 : ℝ) * (∑ fl : Flag Fq ℓ, (dist (z.yL fl.1.1) c.y0 ^ 2 + dist (z.yL fl.1.1) (c.yP fl.1.2) ^ 2)) +
        (1 / 2 : ℝ) * (∑ fl : Flag Fq ℓ, (dist (z.yP fl.1.2) c.y0 ^ 2 + dist (z.yP fl.1.2) (c.yL fl.1.1) ^ 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun fl _ => ?_
      have h1 := hbuse c.y0 z.y0 (c.yL fl.1.1) (z.yL fl.1.1)
      have h2 := hbuse c.y0 z.y0 (c.yP fl.1.2) (z.yP fl.1.2)
      have h3 := hbuse (c.yL fl.1.1) (z.yL fl.1.1) (c.yP fl.1.2) (z.yP fl.1.2)
      rw [dist_comm c.y0 (z.yL fl.1.1)] at h1
      rw [dist_comm c.y0 (z.yP fl.1.2)] at h2
      rw [dist_comm (c.yL fl.1.1) (z.yP fl.1.2)] at h3
      dsimp only [segCfg]
      linarith
    have hdiv := div_le_div_of_nonneg_right hsum_le (le_of_lt hFpos)
    have hlhs : flagEnergy (segCfg c z) =
        ((∑ fl : Flag Fq ℓ,
          (dist (segCfg c z).y0 ((segCfg c z).yL fl.1.1) ^ 2 +
           dist (segCfg c z).y0 ((segCfg c z).yP fl.1.2) ^ 2 +
           dist ((segCfg c z).yL fl.1.1) ((segCfg c z).yP fl.1.2) ^ 2)) /
          (Fintype.card (Flag Fq ℓ) : ℝ)) / 3 := by
      dsimp only [flagEnergy, e0L, e0P, eLP]
      simp only [Finset.sum_add_distrib]; ring
    rw [hlhs]
    simp only [add_div, mul_div_assoc] at hdiv
    dsimp only [flagEnergy]
    linarith
  -- Displacement bound via `L^2` Minkowski on `Flag × Fin 6`
  have hhalf : flagDist (segCfg c z) c = (1 / 2 : ℝ) * flagDist c z := by
    dsimp only [flagDist, flagDistSq, segCfg]
    have hstep_dist : ∀ u v : Y, dist (SquaredMidpointSpace.seg u v (1 / 2)) u = (1 / 2 : ℝ) * dist u v := by
      intro u v; rw [dist_comm]; exact SquaredMidpointSpace.seg_dist_left u v (1 / 2) (by norm_num) (by norm_num)
    have hsum :
        (∑ fl : Flag Fq ℓ,
          (dist (SquaredMidpointSpace.seg c.y0 z.y0 (1 / 2)) c.y0 ^ 2 +
           dist (SquaredMidpointSpace.seg (c.yL fl.1.1) (z.yL fl.1.1) (1 / 2)) (c.yL fl.1.1) ^ 2 +
           dist (SquaredMidpointSpace.seg (c.yP fl.1.2) (z.yP fl.1.2) (1 / 2)) (c.yP fl.1.2) ^ 2)) /
          (3 * (Fintype.card (Flag Fq ℓ) : ℝ)) =
        ((1 / 2 : ℝ) ^ 2) *
          ((∑ fl : Flag Fq ℓ,
            (dist c.y0 z.y0 ^ 2 + dist (c.yL fl.1.1) (z.yL fl.1.1) ^ 2 +
              dist (c.yP fl.1.2) (z.yP fl.1.2) ^ 2)) / (3 * (Fintype.card (Flag Fq ℓ) : ℝ))) := by
      simp_rw [hstep_dist, mul_pow, ← mul_add, ← Finset.mul_sum]; ring
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  have hcz : flagDist c z ≤ (1 + Real.sqrt 3 / 2) * Real.sqrt (flagEnergy c) := by
    let lhs6 : Flag Fq ℓ × Fin 6 → ℝ := fun ⟨fl, k⟩ =>
      match k with
      | ⟨0, _⟩ => dist c.y0 z.y0
      | ⟨1, _⟩ => dist c.y0 z.y0
      | ⟨2, _⟩ => dist (c.yL fl.1.1) (z.yL fl.1.1)
      | ⟨3, _⟩ => dist (c.yL fl.1.1) (z.yL fl.1.1)
      | ⟨4, _⟩ => dist (c.yP fl.1.2) (z.yP fl.1.2)
      | ⟨5, _⟩ => dist (c.yP fl.1.2) (z.yP fl.1.2)
    let u6 : Flag Fq ℓ × Fin 6 → ℝ := fun ⟨fl, k⟩ =>
      match k with
      | ⟨0, _⟩ => dist c.y0 (c.yL fl.1.1)
      | ⟨1, _⟩ => dist c.y0 (c.yP fl.1.2)
      | ⟨2, _⟩ => dist (c.yL fl.1.1) c.y0
      | ⟨3, _⟩ => dist (c.yL fl.1.1) (c.yP fl.1.2)
      | ⟨4, _⟩ => dist (c.yP fl.1.2) c.y0
      | ⟨5, _⟩ => dist (c.yP fl.1.2) (c.yL fl.1.1)
    let v6 : Flag Fq ℓ × Fin 6 → ℝ := fun ⟨fl, k⟩ =>
      match k with
      | ⟨0, _⟩ => dist z.y0 (c.yL fl.1.1)
      | ⟨1, _⟩ => dist z.y0 (c.yP fl.1.2)
      | ⟨2, _⟩ => dist (z.yL fl.1.1) c.y0
      | ⟨3, _⟩ => dist (z.yL fl.1.1) (c.yP fl.1.2)
      | ⟨4, _⟩ => dist (z.yP fl.1.2) c.y0
      | ⟨5, _⟩ => dist (z.yP fl.1.2) (c.yL fl.1.1)
    have hle6 : ∀ p : Flag Fq ℓ × Fin 6, lhs6 p ^ 2 ≤ (u6 p + v6 p) ^ 2 := by
      rintro ⟨fl, k⟩
      have h0 : 0 ≤ lhs6 (fl, k) := by
        fin_cases k <;> exact dist_nonneg
      have htri : lhs6 (fl, k) ≤ u6 (fl, k) + v6 (fl, k) := by
        fin_cases k
        · simpa [lhs6, u6, v6, dist_comm z.y0] using dist_triangle c.y0 (c.yL fl.1.1) z.y0
        · simpa [lhs6, u6, v6, dist_comm z.y0] using dist_triangle c.y0 (c.yP fl.1.2) z.y0
        · simpa [lhs6, u6, v6, dist_comm (z.yL fl.1.1)] using dist_triangle (c.yL fl.1.1) c.y0 (z.yL fl.1.1)
        · simpa [lhs6, u6, v6, dist_comm (z.yL fl.1.1)] using
            dist_triangle (c.yL fl.1.1) (c.yP fl.1.2) (z.yL fl.1.1)
        · simpa [lhs6, u6, v6, dist_comm (z.yP fl.1.2)] using dist_triangle (c.yP fl.1.2) c.y0 (z.yP fl.1.2)
        · simpa [lhs6, u6, v6, dist_comm (z.yP fl.1.2)] using
            dist_triangle (c.yP fl.1.2) (c.yL fl.1.1) (z.yP fl.1.2)
      nlinarith
    have hu6_nn : ∀ p, 0 ≤ u6 p := by rintro ⟨fl, k⟩; fin_cases k <;> exact dist_nonneg
    have hv6_nn : ∀ p, 0 ≤ v6 p := by rintro ⟨fl, k⟩; fin_cases k <;> exact dist_nonneg
    have hsum_lhs : ∑ p : Flag Fq ℓ × Fin 6, lhs6 p ^ 2 =
        6 * (Fintype.card (Flag Fq ℓ) : ℝ) * flagDistSq c z := by
      rw [Fintype.sum_prod_type]
      dsimp only [flagDistSq]
      have hinner : ∀ fl : Flag Fq ℓ, ∑ k : Fin 6, lhs6 (fl, k) ^ 2 =
          2 * (dist c.y0 z.y0 ^ 2 + dist (c.yL fl.1.1) (z.yL fl.1.1) ^ 2 +
            dist (c.yP fl.1.2) (z.yP fl.1.2) ^ 2) := fun fl => by
        rw [Fin.sum_univ_six]; dsimp only [lhs6]; ring
      simp_rw [hinner, ← Finset.mul_sum]
      field_simp [hFpos.ne']; ring
    have hsum_u : ∑ p : Flag Fq ℓ × Fin 6, u6 p ^ 2 =
        6 * (Fintype.card (Flag Fq ℓ) : ℝ) * flagEnergy c := by
      rw [Fintype.sum_prod_type]
      dsimp only [flagEnergy, e0L, e0P, eLP]
      have hinner : ∀ fl : Flag Fq ℓ, ∑ k : Fin 6, u6 (fl, k) ^ 2 =
          2 * (dist c.y0 (c.yL fl.1.1) ^ 2 + dist c.y0 (c.yP fl.1.2) ^ 2 +
            dist (c.yL fl.1.1) (c.yP fl.1.2) ^ 2) := fun fl => by
        rw [Fin.sum_univ_six]; dsimp only [u6]
        rw [dist_comm (c.yL fl.1.1) c.y0, dist_comm (c.yP fl.1.2) c.y0,
            dist_comm (c.yP fl.1.2) (c.yL fl.1.1)]; ring
      simp_rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib]
      field_simp [hFpos.ne']; ring
    have hsum_v : ∑ p : Flag Fq ℓ × Fin 6, v6 p ^ 2 ≤
        6 * (Fintype.card (Flag Fq ℓ) : ℝ) * ((3 / 4 : ℝ) * flagEnergy c) := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ fl : Flag Fq ℓ, ∑ k : Fin 6, v6 (fl, k) ^ 2 =
          (dist z.y0 (c.yL fl.1.1) ^ 2 + dist z.y0 (c.yP fl.1.2) ^ 2) +
          (dist (z.yL fl.1.1) c.y0 ^ 2 + dist (z.yL fl.1.1) (c.yP fl.1.2) ^ 2) +
          (dist (z.yP fl.1.2) c.y0 ^ 2 + dist (z.yP fl.1.2) (c.yL fl.1.1) ^ 2) := fun fl => by
        rw [Fin.sum_univ_six]; dsimp only [v6]; ring
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have ha : ∑ fl : Flag Fq ℓ, (dist z.y0 (c.yL fl.1.1) ^ 2 + dist z.y0 (c.yP fl.1.2) ^ 2) ≤
          2 * (Fintype.card (Flag Fq ℓ) : ℝ) * ((3 / 4 : ℝ) * eLP c) := by
        have := (div_le_iff₀ hFpos).mp (by linarith :
          (∑ fl : Flag Fq ℓ, (dist z.y0 (c.yL fl.1.1) ^ 2 + dist z.y0 (c.yP fl.1.2) ^ 2)) /
            (Fintype.card (Flag Fq ℓ) : ℝ) ≤ 2 * ((3 / 4 : ℝ) * eLP c))
        linarith
      have hb : ∑ fl : Flag Fq ℓ, (dist (z.yL fl.1.1) c.y0 ^ 2 + dist (z.yL fl.1.1) (c.yP fl.1.2) ^ 2) ≤
          2 * (Fintype.card (Flag Fq ℓ) : ℝ) * ((3 / 4 : ℝ) * e0P c) := by
        have := (div_le_iff₀ hFpos).mp (by linarith :
          (∑ fl : Flag Fq ℓ, (dist (z.yL fl.1.1) c.y0 ^ 2 + dist (z.yL fl.1.1) (c.yP fl.1.2) ^ 2)) /
            (Fintype.card (Flag Fq ℓ) : ℝ) ≤ 2 * ((3 / 4 : ℝ) * e0P c))
        linarith
      have hc : ∑ fl : Flag Fq ℓ, (dist (z.yP fl.1.2) c.y0 ^ 2 + dist (z.yP fl.1.2) (c.yL fl.1.1) ^ 2) ≤
          2 * (Fintype.card (Flag Fq ℓ) : ℝ) * ((3 / 4 : ℝ) * e0L c) := by
        have := (div_le_iff₀ hFpos).mp (by linarith :
          (∑ fl : Flag Fq ℓ, (dist (z.yP fl.1.2) c.y0 ^ 2 + dist (z.yP fl.1.2) (c.yL fl.1.1) ^ 2)) /
            (Fintype.card (Flag Fq ℓ) : ℝ) ≤ 2 * ((3 / 4 : ℝ) * e0L c))
        linarith
      dsimp only [flagEnergy]
      linarith
    have h6F : (0 : ℝ) < 6 * (Fintype.card (Flag Fq ℓ) : ℝ) := by linarith
    have hmink := le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ => hle6 p))
      (fin_l2_minkowski u6 v6 hu6_nn hv6_nn)
    rw [hsum_lhs, hsum_u] at hmink
    have hmink2 : Real.sqrt (6 * (Fintype.card (Flag Fq ℓ) : ℝ) * flagDistSq c z) ≤
        Real.sqrt (6 * (Fintype.card (Flag Fq ℓ) : ℝ) * flagEnergy c) +
        Real.sqrt (6 * (Fintype.card (Flag Fq ℓ) : ℝ) * ((3 / 4 : ℝ) * flagEnergy c)) :=
      le_trans hmink (add_le_add le_rfl (Real.sqrt_le_sqrt hsum_v))
    rw [Real.sqrt_mul (le_of_lt h6F), Real.sqrt_mul (le_of_lt h6F),
        Real.sqrt_mul (le_of_lt h6F), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)] at hmink2
    have hrt34 : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hrt34] at hmink2
    have hrt_pos : 0 < Real.sqrt (6 * (Fintype.card (Flag Fq ℓ) : ℝ)) := Real.sqrt_pos.mpr h6F
    have hfac : Real.sqrt (6 * (Fintype.card (Flag Fq ℓ) : ℝ)) * flagDist c z ≤
        Real.sqrt (6 * (Fintype.card (Flag Fq ℓ) : ℝ)) *
          ((1 + Real.sqrt 3 / 2) * Real.sqrt (flagEnergy c)) := by
      dsimp only [flagDist]; linarith
    exact le_of_mul_le_mul_left hfac hrt_pos
  refine ⟨hcontract, ?_⟩
  rw [hhalf]; linarith

/-- Valid invariant flag state: a `FlagCfg` whose coordinates lie in `orbitHull x` and are fixed
by their respective stabilizer subgroups `K_0, K_L, K_P`. -/
private structure FlagState (Fq : Type) [Field Fq] [Fintype Fq] (ℓ : ℕ)
    (G : Subgroup (∀ h : ℕ, Equiv.Perm (Fin (2 ^ h)) → Equiv.Perm (addrI Fq ℓ h)))
    (Y : Type) [MetricSpace Y] [SquaredMidpointSpace Y] [MulAction G Y] (x : Y) where
  cfg : FlagCfg Fq ℓ Y
  hy0H : cfg.y0 ∈ orbitHull (G := G) x
  hyLH : ∀ L, cfg.yL L ∈ orbitHull (G := G) x
  hyPH : ∀ P, cfg.yP P ∈ orbitHull (G := G) x
  hy0fix : ∀ g ∈ addrKSet Fq ℓ G ⊥, g • cfg.y0 = cfg.y0
  hyLfix : ∀ L, ∀ g ∈ addrKSet Fq ℓ G L.1, g • cfg.yL L = cfg.yL L
  hyPfix : ∀ P, ∀ g ∈ addrKSet Fq ℓ G P.1, g • cfg.yP P = cfg.yP P

/-- One contracting step from a valid `FlagState` to the next valid `FlagState`. -/
private lemma flagStep_exists
    {Fq : Type} [Field Fq] [Fintype Fq] (hq : 1000 ≤ Fintype.card Fq)
    {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    [Fintype (Sub1 Fq ℓ)] [Fintype (Sub2 Fq ℓ)] [Fintype (Flag Fq ℓ)]
    {G : Subgroup (∀ h : ℕ, Equiv.Perm (Fin (2 ^ h)) → Equiv.Perm (addrI Fq ℓ h))}
    (pf : ∀ P : Sub2 Fq ℓ, PlaneFeas Fq ℓ G P)
    {Y : Type} [MetricSpace Y] [SquaredMidpointSpace Y] (hInc : IsIncidenceSpace Fq Y)
    [MulAction G Y] (hiso : ∀ (g : G) (y₁ y₂ : Y), dist (g • y₁) (g • y₂) = dist y₁ y₂)
    (x : Y)
    (hvan : ∀ (g : G),
      Tendsto (fun h : ℕ =>
        sSup { t : ℝ | ∃ π : Equiv.Perm (Fin (2 ^ h)),
          t = ((Finset.univ.filter fun ι : addrI Fq ℓ h => g.1 h π ι ≠ ι).card : ℝ) /
            (Fintype.card (addrI Fq ℓ h) : ℝ) })
        atTop (𝓝 0) →
      g • x = x)
    (st : FlagState Fq ℓ G Y x) :
    ∃ st' : FlagState Fq ℓ G Y x,
      flagEnergy st'.cfg ≤ (3 / 4 : ℝ) * flagEnergy st.cfg ∧
      flagDist st'.cfg st.cfg ≤ (1 / 2 : ℝ) * (1 + Real.sqrt 3 / 2) * Real.sqrt (flagEnergy st.cfg) := by
  rcases flag_double_count (Fq := Fq) hℓ with ⟨hd1, _, hdF, hdegL, _, _, hLcnt, hPcnt⟩
  have hFpos : (0 : ℝ) < (Fintype.card (Flag Fq ℓ) : ℝ) := by exact_mod_cast hdF
  -- (1) Target `z0 := unifBary st.cfg.yL`
  have : Nonempty (Sub1 Fq ℓ) := sub1_nonempty (by omega)
  let z0 : Y := unifBary st.cfg.yL
  have hz0H : z0 ∈ orbitHull (G := G) x := orbitHull_unifBary_mem x st.cfg.yL st.hyLH
  have hz0fix : ∀ g ∈ addrKSet Fq ℓ G ⊥, g • z0 = z0 := fun g hg =>
    iso_fixes_unifBary st.cfg.yL (fun y => g • y) (hiso g) fun L =>
      st.hyLfix L g (addrKSet_mono bot_le hg)
  have ht0 : (1 / 2 : ℝ) * ((∑ fl : Flag Fq ℓ,
      (dist z0 (st.cfg.yL fl.1.1) ^ 2 + dist z0 (st.cfg.yP fl.1.2) ^ 2)) /
        (Fintype.card (Flag Fq ℓ) : ℝ)) ≤
      (3 / 4 : ℝ) * eLP st.cfg := by
    have hI1_raw := hInc.1 ℓ hℓ st.cfg.yL st.cfg.yP z0 (by
      intro z; convert unifBary_min st.cfg.yL z)
    have hI1 :
        (1 - (Fintype.card Fq : ℝ) ^ (-(1 / 2 : ℝ))) *
          ((∑ L : Sub1 Fq ℓ, dist z0 (st.cfg.yL L) ^ 2) / (Fintype.card (Sub1 Fq ℓ) : ℝ) +
           (∑ P : Sub2 Fq ℓ, dist z0 (st.cfg.yP P) ^ 2) / (Fintype.card (Sub2 Fq ℓ) : ℝ)) ≤
        (∑ pl ∈ Finset.univ.filter fun pl : Sub1 Fq ℓ × Sub2 Fq ℓ => pl.1.1 ≤ pl.2.1,
          dist (st.cfg.yL pl.1) (st.cfg.yP pl.2) ^ 2) /
          ((Finset.univ.filter fun pl : Sub1 Fq ℓ × Sub2 Fq ℓ => pl.1.1 ≤ pl.2.1).card : ℝ) := by
      convert hI1_raw
    have hflag_card : (Finset.univ.filter fun pl : Sub1 Fq ℓ × Sub2 Fq ℓ => pl.1.1 ≤ pl.2.1).card =
        Fintype.card (Flag Fq ℓ) := (Fintype.card_subtype _).symm
    have hflag_sum :
        (∑ pl ∈ Finset.univ.filter fun pl : Sub1 Fq ℓ × Sub2 Fq ℓ => pl.1.1 ≤ pl.2.1,
          dist (st.cfg.yL pl.1) (st.cfg.yP pl.2) ^ 2) =
        ∑ fl : Flag Fq ℓ, dist (st.cfg.yL fl.1.1) (st.cfg.yP fl.1.2) ^ 2 := by
      symm
      refine Finset.sum_bij (fun fl _ => fl.1)
        (fun fl _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fl.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun pl hpl => ⟨⟨pl, (Finset.mem_filter.mp hpl).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hflag_card, hflag_sum] at hI1
    rw [← flag_avg_L hℓ (fun L => dist z0 (st.cfg.yL L) ^ 2),
        ← flag_avg_P hℓ (fun P => dist z0 (st.cfg.yP P) ^ 2),
        ← add_div, ← Finset.sum_add_distrib] at hI1
    have h910 := (lemma63_arith (Fintype.card Fq) hq).1
    have hnn : 0 ≤ (∑ fl : Flag Fq ℓ,
        (dist z0 (st.cfg.yL fl.1.1) ^ 2 + dist z0 (st.cfg.yP fl.1.2) ^ 2)) /
          (Fintype.card (Flag Fq ℓ) : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (le_of_lt hFpos)
    dsimp only [eLP]
    nlinarith
  -- (2) Target `zL L := unifBary (P ≥ L ↦ st.cfg.yP P)`
  have hSL_ne : ∀ L : Sub1 Fq ℓ, Nonempty { P : Sub2 Fq ℓ // L.1 ≤ P.1 } := by
    intro L
    have hpos : 0 < (Finset.univ.filter fun P : Sub2 Fq ℓ => L.1 ≤ P.1).card := by
      rw [hLcnt L]; exact hdegL
    rcases Finset.card_pos.mp hpos with ⟨P, hP⟩
    exact ⟨⟨P, (Finset.mem_filter.mp hP).2⟩⟩
  let zL : Sub1 Fq ℓ → Y := fun L =>
    haveI := hSL_ne L
    unifBary (fun P : { P : Sub2 Fq ℓ // L.1 ≤ P.1 } => st.cfg.yP P.1)
  have hzLH : ∀ L : Sub1 Fq ℓ, zL L ∈ orbitHull (G := G) x := fun L => by
    have := hSL_ne L
    exact orbitHull_unifBary_mem x (fun P : { P : Sub2 Fq ℓ // L.1 ≤ P.1 } => st.cfg.yP P.1)
      fun P => st.hyPH P.1
  have hzLfix : ∀ L : Sub1 Fq ℓ, ∀ g ∈ addrKSet Fq ℓ G L.1, g • zL L = zL L := fun L g hg => by
    have := hSL_ne L
    exact iso_fixes_unifBary (fun P : { P : Sub2 Fq ℓ // L.1 ≤ P.1 } => st.cfg.yP P.1)
      (fun y => g • y) (hiso g) fun P => st.hyPfix P.1 g (addrKSet_mono P.2 hg)
  have htL : (1 / 2 : ℝ) * ((∑ fl : Flag Fq ℓ,
      (dist (zL fl.1.1) st.cfg.y0 ^ 2 + dist (zL fl.1.1) (st.cfg.yP fl.1.2) ^ 2)) /
        (Fintype.card (Flag Fq ℓ) : ℝ)) ≤
      (3 / 4 : ℝ) * e0P st.cfg := by
    have hperL : ∀ L : Sub1 Fq ℓ,
        ∑ P ∈ Finset.univ.filter (fun P : Sub2 Fq ℓ => L.1 ≤ P.1),
          (dist (zL L) st.cfg.y0 ^ 2 + dist (zL L) (st.cfg.yP P) ^ 2) ≤
        ∑ P ∈ Finset.univ.filter (fun P : Sub2 Fq ℓ => L.1 ≤ P.1),
          dist st.cfg.y0 (st.cfg.yP P) ^ 2 := by
      intro L
      have := hSL_ne L
      have hv := unifBary_var (fun P : { P : Sub2 Fq ℓ // L.1 ≤ P.1 } => st.cfg.yP P.1) st.cfg.y0
      have hcard : Fintype.card { P : Sub2 Fq ℓ // L.1 ≤ P.1 } =
          (Finset.univ.filter fun P : Sub2 Fq ℓ => L.1 ≤ P.1).card := Fintype.card_subtype _
      have hpos : (0 : ℝ) < (Fintype.card { P : Sub2 Fq ℓ // L.1 ≤ P.1 } : ℝ) := by
        rw [hcard, hLcnt L]; exact_mod_cast hdegL
      have hsum1 : ∀ f : Sub2 Fq ℓ → ℝ,
          ∑ P : { P : Sub2 Fq ℓ // L.1 ≤ P.1 }, f P.1 =
          ∑ P ∈ Finset.univ.filter (fun P : Sub2 Fq ℓ => L.1 ≤ P.1), f P := fun f => by
        refine Finset.sum_bij (fun P _ => P.1)
          (fun P _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun P hP => ⟨⟨P, (Finset.mem_filter.mp hP).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hsum1 (fun P => dist (unifBary fun Q : { Q : Sub2 Fq ℓ // L.1 ≤ Q.1 } => st.cfg.yP Q.1) (st.cfg.yP P) ^ 2),
          hsum1 (fun P => dist st.cfg.y0 (st.cfg.yP P) ^ 2)] at hv
      have hmul := mul_le_mul_of_nonneg_right hv (le_of_lt hpos)
      rw [add_mul, div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne'] at hmul
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, dist_comm (zL L) st.cfg.y0]
      rw [hcard] at hmul; linarith
    have htot := Finset.sum_le_sum fun L (_ : L ∈ Finset.univ) => hperL L
    rw [← flag_sum_by_L (fun L P => dist (zL L) st.cfg.y0 ^ 2 + dist (zL L) (st.cfg.yP P) ^ 2),
        ← flag_sum_by_L (fun _ P => dist st.cfg.y0 (st.cfg.yP P) ^ 2)] at htot
    have hdiv := div_le_div_of_nonneg_right htot (le_of_lt hFpos)
    have he0P_nn : 0 ≤ e0P st.cfg :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hFpos)
    dsimp only [e0P] at he0P_nn ⊢
    linarith
  -- (3) Target `zP P` via `build_plane_target`
  have hzP_ex : ∀ P : Sub2 Fq ℓ, ∃ zP : Y,
      zP ∈ orbitHull (G := G) x ∧
      (∀ g ∈ addrKSet Fq ℓ G P.1, g • zP = zP) ∧
      let sub1P := Finset.univ.filter fun L : Sub1 Fq ℓ => L.1 ≤ P.1
      let eP : ℝ := (∑ L ∈ sub1P, dist st.cfg.y0 (st.cfg.yL L) ^ 2) / ((Fintype.card Fq + 1 : ℕ) : ℝ)
      (1 / 2 : ℝ) * dist zP st.cfg.y0 ^ 2 +
        (1 / 2 : ℝ) * ((∑ L ∈ sub1P, dist zP (st.cfg.yL L) ^ 2) / ((Fintype.card Fq + 1 : ℕ) : ℝ)) ≤
        (3 / 4 : ℝ) * eP :=
    fun P => build_plane_target hq hℓ P (pf P) hInc hiso x hvan st.cfg.y0 st.cfg.yL
      st.hy0H st.hyLH st.hy0fix st.hyLfix
  let zP : Sub2 Fq ℓ → Y := fun P => Classical.choose (hzP_ex P)
  have hzPH : ∀ P : Sub2 Fq ℓ, zP P ∈ orbitHull (G := G) x := fun P =>
    (Classical.choose_spec (hzP_ex P)).1
  have hzPfix : ∀ P : Sub2 Fq ℓ, ∀ g ∈ addrKSet Fq ℓ G P.1, g • zP P = zP P := fun P =>
    (Classical.choose_spec (hzP_ex P)).2.1
  have htP : (1 / 2 : ℝ) * ((∑ fl : Flag Fq ℓ,
      (dist (zP fl.1.2) st.cfg.y0 ^ 2 + dist (zP fl.1.2) (st.cfg.yL fl.1.1) ^ 2)) /
        (Fintype.card (Flag Fq ℓ) : ℝ)) ≤
      (3 / 4 : ℝ) * e0L st.cfg := by
    have hq1_pos : (0 : ℝ) < ((Fintype.card Fq + 1 : ℕ) : ℝ) := by positivity
    have hperP : ∀ P : Sub2 Fq ℓ,
        (1 / 2 : ℝ) * ∑ L ∈ Finset.univ.filter (fun L : Sub1 Fq ℓ => L.1 ≤ P.1),
          (dist (zP P) st.cfg.y0 ^ 2 + dist (zP P) (st.cfg.yL L) ^ 2) ≤
        (3 / 4 : ℝ) * ∑ L ∈ Finset.univ.filter (fun L : Sub1 Fq ℓ => L.1 ≤ P.1),
          dist st.cfg.y0 (st.cfg.yL L) ^ 2 := by
      intro P
      have hspec := (Classical.choose_spec (hzP_ex P)).2.2
      dsimp only at hspec
      have hmul := mul_le_mul_of_nonneg_right hspec (le_of_lt hq1_pos)
      rw [add_mul, mul_assoc (1 / 2 : ℝ) (_ / _), div_mul_cancel₀ _ hq1_pos.ne',
          mul_assoc (3 / 4 : ℝ), div_mul_cancel₀ _ hq1_pos.ne'] at hmul
      rw [Finset.sum_add_distrib, Finset.sum_const, hPcnt P, nsmul_eq_mul]
      linarith
    have htot := Finset.sum_le_sum fun P (_ : P ∈ Finset.univ) => hperP P
    rw [← Finset.mul_sum, ← Finset.mul_sum,
        ← flag_sum_by_P (fun L P => dist (zP P) st.cfg.y0 ^ 2 + dist (zP P) (st.cfg.yL L) ^ 2),
        ← flag_sum_by_P (fun L _ => dist st.cfg.y0 (st.cfg.yL L) ^ 2)] at htot
    have hdiv := div_le_div_of_nonneg_right htot (le_of_lt hFpos)
    rw [mul_div_assoc, mul_div_assoc] at hdiv
    exact hdiv
  -- Package `st' := seg st z (1/2)`
  let zCfg : FlagCfg Fq ℓ Y := ⟨z0, zL, zP⟩
  let st' : FlagState Fq ℓ G Y x :=
    { cfg := segCfg st.cfg zCfg
      hy0H := orbitHull_seg_convex x _ st.hy0H _ hz0H (1 / 2) (by norm_num) (by norm_num)
      hyLH := fun L => orbitHull_seg_convex x _ (st.hyLH L) _ (hzLH L) (1 / 2) (by norm_num) (by norm_num)
      hyPH := fun P => orbitHull_seg_convex x _ (st.hyPH P) _ (hzPH P) (1 / 2) (by norm_num) (by norm_num)
      hy0fix := fun g hg => by
        dsimp only [segCfg, zCfg]
        rw [iso_seg (fun y => g • y) (hiso g) _ _ (1 / 2) (by norm_num) (by norm_num),
            st.hy0fix g hg, hz0fix g hg]
      hyLfix := fun L g hg => by
        dsimp only [segCfg, zCfg]
        rw [iso_seg (fun y => g • y) (hiso g) _ _ (1 / 2) (by norm_num) (by norm_num),
            st.hyLfix L g hg, hzLfix L g hg]
      hyPfix := fun P g hg => by
        dsimp only [segCfg, zCfg]
        rw [iso_seg (fun y => g • y) (hiso g) _ _ (1 / 2) (by norm_num) (by norm_num),
            st.hyPfix P g hg, hzPfix P g hg] }
  exact ⟨st', flag_seg_contract_and_move hdF st.cfg zCfg ht0 htL htP⟩

/-- Initial `FlagState` formed by taking the circumcenter of each bounded orbit `K_V • x`. -/
private lemma init_flag_state
    {Fq : Type} [Field Fq] [Fintype Fq] {ℓ : ℕ}
    [Fintype (Flag Fq ℓ)] (hF : 0 < Fintype.card (Flag Fq ℓ))
    {G : Subgroup (∀ h : ℕ, Equiv.Perm (Fin (2 ^ h)) → Equiv.Perm (addrI Fq ℓ h))}
    {Y : Type} [MetricSpace Y] [SquaredMidpointSpace Y]
    [MulAction G Y] (hiso : ∀ (g : G) (y₁ y₂ : Y), dist (g • y₁) (g • y₂) = dist y₁ y₂)
    (x : Y)
    (hbdd : ∀ (V : Submodule Fq (Fin ℓ → Fq)), Module.finrank Fq V ≤ 2 →
      ∀ g ∈ addrKSet Fq ℓ G V, dist x (g • x) ≤ 1) :
    ∃ st0 : FlagState Fq ℓ G Y x,
      flagDist (constCfg x) st0.cfg ≤ 1 ∧ flagEnergy st0.cfg ≤ 4 := by
  have hmk : ∀ (V : Submodule Fq (Fin ℓ → Fq)), Module.finrank Fq V ≤ 2 →
      ∃ yV : Y, yV ∈ orbitHull (G := G) x ∧
        (∀ g ∈ addrKSet Fq ℓ G V, g • yV = yV) ∧ dist x yV ≤ 1 := by
    intro V hV
    let Orb : Set Y := { y : Y | ∃ g ∈ addrKSet Fq ℓ G V, y = g • x }
    have hne : Orb.Nonempty := ⟨x, 1, addrKSet_one V, (one_smul G x).symm⟩
    have hbd : Bornology.IsBounded Orb := by
      rw [Metric.isBounded_iff_subset_closedBall x]
      refine ⟨1, ?_⟩
      rintro y ⟨g, hg, rfl⟩
      rw [Metric.mem_closedBall, dist_comm]
      exact hbdd V hV g hg
    have hH : Orb ⊆ orbitHull (G := G) x := by
      rintro y ⟨g, _, rfl⟩; exact orbitHull_mem_orbit x g
    let yV := globCircum Orb hne hbd
    refine ⟨yV, orbitHull_globCircum_mem x Orb hne hbd hH, ?_, ?_⟩
    · intro g hg
      refine iso_fixes_globCircum Orb hne hbd (fun y => g • y) (hiso g) ?_
      ext y; constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨g * u, addrKSet_mul V hg hu, (mul_smul g u x).symm⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(g⁻¹ * u) • x, ⟨g⁻¹ * u, addrKSet_mul V (addrKSet_inv V hg) hu, rfl⟩,
          by simp [mul_smul]⟩
    · exact globCircum_dist_le Orb hne hbd x 1 (by norm_num)
        (fun w hw => by rcases hw with ⟨g, hg, rfl⟩; exact hbdd V hV g hg)
  rcases hmk ⊥ (by simp) with ⟨y0, hy0H, hy0fix, hy0d⟩
  let yL : Sub1 Fq ℓ → Y := fun L => Classical.choose (hmk L.1 (by omega))
  let yP : Sub2 Fq ℓ → Y := fun P => Classical.choose (hmk P.1 (by omega))
  have hyLH : ∀ L, yL L ∈ orbitHull (G := G) x := fun L => (Classical.choose_spec (hmk L.1 (by omega))).1
  have hyLfix : ∀ L, ∀ g ∈ addrKSet Fq ℓ G L.1, g • yL L = yL L := fun L =>
    (Classical.choose_spec (hmk L.1 (by omega))).2.1
  have hyLd : ∀ L, dist x (yL L) ≤ 1 := fun L => (Classical.choose_spec (hmk L.1 (by omega))).2.2
  have hyPH : ∀ P, yP P ∈ orbitHull (G := G) x := fun P => (Classical.choose_spec (hmk P.1 (by omega))).1
  have hyPfix : ∀ P, ∀ g ∈ addrKSet Fq ℓ G P.1, g • yP P = yP P := fun P =>
    (Classical.choose_spec (hmk P.1 (by omega))).2.1
  have hyPd : ∀ P, dist x (yP P) ≤ 1 := fun P => (Classical.choose_spec (hmk P.1 (by omega))).2.2
  let st0 : FlagState Fq ℓ G Y x := ⟨⟨y0, yL, yP⟩, hy0H, hyLH, hyPH, hy0fix, hyLfix, hyPfix⟩
  have hFpos : (0 : ℝ) < (Fintype.card (Flag Fq ℓ) : ℝ) := by exact_mod_cast hF
  refine ⟨st0, ?_, ?_⟩
  · dsimp only [flagDist, flagDistSq, constCfg, st0]
    have hsq : (∑ fl : Flag Fq ℓ,
        (dist x y0 ^ 2 + dist x (yL fl.1.1) ^ 2 + dist x (yP fl.1.2) ^ 2)) /
        (3 * (Fintype.card (Flag Fq ℓ) : ℝ)) ≤ 1 := by
      have hsum : ∑ fl : Flag Fq ℓ, (dist x y0 ^ 2 + dist x (yL fl.1.1) ^ 2 + dist x (yP fl.1.2) ^ 2) ≤
          ∑ _fl : Flag Fq ℓ, (3 : ℝ) := by
        refine Finset.sum_le_sum fun fl _ => ?_
        have h1 : dist x y0 ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := x) (y := y0)]
        have h2 : dist x (yL fl.1.1) ^ 2 ≤ 1 := by nlinarith [hyLd fl.1.1, dist_nonneg (x := x) (y := yL fl.1.1)]
        have h3 : dist x (yP fl.1.2) ^ 2 ≤ 1 := by nlinarith [hyPd fl.1.2, dist_nonneg (x := x) (y := yP fl.1.2)]
        linarith
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      rw [div_le_iff₀ (by linarith)]
      linarith
    calc
      Real.sqrt _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq
      _ = 1 := Real.sqrt_one
  · have hpair : ∀ u v : Y, dist x u ≤ 1 → dist x v ≤ 1 → dist u v ^ 2 ≤ 4 := by
      intro u v hu hv
      have ht := dist_triangle u x v
      rw [dist_comm u x] at ht
      nlinarith [dist_nonneg (x := u) (y := v)]
    have he1 : e0L st0.cfg ≤ 4 := by
      dsimp only [e0L, st0]
      rw [div_le_iff₀ hFpos]
      have := Finset.sum_le_sum fun (fl : Flag Fq ℓ) (_ : fl ∈ Finset.univ) =>
        hpair y0 (yL fl.1.1) hy0d (hyLd fl.1.1)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      linarith
    have he2 : e0P st0.cfg ≤ 4 := by
      dsimp only [e0P, st0]
      rw [div_le_iff₀ hFpos]
      have := Finset.sum_le_sum fun (fl : Flag Fq ℓ) (_ : fl ∈ Finset.univ) =>
        hpair y0 (yP fl.1.2) hy0d (hyPd fl.1.2)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      linarith
    have he3 : eLP st0.cfg ≤ 4 := by
      dsimp only [eLP, st0]
      rw [div_le_iff₀ hFpos]
      have := Finset.sum_le_sum fun (fl : Flag Fq ℓ) (_ : fl ∈ Finset.univ) =>
        hpair (yL fl.1.1) (yP fl.1.2) (hyLd fl.1.1) (hyPd fl.1.2)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      linarith
    dsimp only [flagEnergy]; linarith

/-- **Lemma 6.3 (Part 3)**: Bounded-distance fixed point for any admissible address group `G`. -/
private lemma address_group_fixed_point_admissible
    (Fq : Type) [Field Fq] [Fintype Fq] (hq : 1000 ≤ Fintype.card Fq)
    (ℓ : ℕ) (hℓ : 3 ≤ ℓ)
    (G : Subgroup (∀ h : ℕ, Equiv.Perm (Fin (2 ^ h)) → Equiv.Perm (addrI Fq ℓ h)))
    (hgen : Subgroup.closure
      (⋃ (V : Submodule Fq (Fin ℓ → Fq)) (_ : Module.finrank Fq V ≤ 2), addrKSet Fq ℓ G V) = ⊤)
    (pf : ∀ P : Sub2 Fq ℓ, PlaneFeas Fq ℓ G P)
    (Y : Type) [MetricSpace Y] [SquaredMidpointSpace Y] (hInc : IsIncidenceSpace Fq Y)
    [MulAction G Y] (hiso : ∀ (g : G) (y₁ y₂ : Y), dist (g • y₁) (g • y₂) = dist y₁ y₂)
    (x : Y)
    (hbdd : ∀ (V : Submodule Fq (Fin ℓ → Fq)), Module.finrank Fq V ≤ 2 →
      ∀ g ∈ addrKSet Fq ℓ G V, dist x (g • x) ≤ 1)
    (hvan : ∀ (g : G),
      Tendsto (fun h : ℕ =>
        sSup { r : ℝ | ∃ π : Equiv.Perm (Fin (2 ^ h)),
          r = ((Finset.univ.filter fun ι : addrI Fq ℓ h => g.1 h π ι ≠ ι).card : ℝ) /
            (Fintype.card (addrI Fq ℓ h) : ℝ) })
        atTop (𝓝 0) →
      g • x = x) :
    (∃ yStar : Y, (∀ g : G, g • yStar = yStar) ∧ dist x yStar < 50) ∧
    (∀ g : G, dist x (g • x) ≤ 100) := by
  have : Finite (Submodule Fq (Fin ℓ → Fq)) :=
    Finite.of_injective (SetLike.coe : Submodule Fq (Fin ℓ → Fq) → Set (Fin ℓ → Fq))
      SetLike.coe_injective
  let _ : Fintype (Sub1 Fq ℓ) := Fintype.ofFinite (Sub1 Fq ℓ)
  let _ : Fintype (Sub2 Fq ℓ) := Fintype.ofFinite (Sub2 Fq ℓ)
  let _ : Fintype (Flag Fq ℓ) := Fintype.ofFinite (Flag Fq ℓ)
  rcases flag_double_count (Fq := Fq) hℓ with ⟨_, _, hdF, hdegL, _, _, hLcnt, hPcnt⟩
  have hFpos : (0 : ℝ) < (Fintype.card (Flag Fq ℓ) : ℝ) := by exact_mod_cast hdF
  -- Initialize `st0` and iterate `step`
  rcases init_flag_state hdF hiso x hbdd with ⟨st0, hst0_dist, hst0_E⟩
  let step : FlagState Fq ℓ G Y x → FlagState Fq ℓ G Y x := fun st =>
    Classical.choose (flagStep_exists hq hℓ pf hInc hiso x hvan st)
  have hstep_E : ∀ st, flagEnergy (step st).cfg ≤ (3 / 4 : ℝ) * flagEnergy st.cfg := fun st =>
    (Classical.choose_spec (flagStep_exists hq hℓ pf hInc hiso x hvan st)).1
  have hstep_D : ∀ st,
      flagDist (step st).cfg st.cfg ≤
        (1 / 2 : ℝ) * (1 + Real.sqrt 3 / 2) * Real.sqrt (flagEnergy st.cfg) := fun st =>
    (Classical.choose_spec (flagStep_exists hq hℓ pf hInc hiso x hvan st)).2
  let seq : ℕ → FlagState Fq ℓ G Y x := fun n => step^[n] st0
  have hseq_E : ∀ n : ℕ, flagEnergy (seq n).cfg ≤ 4 * (3 / 4 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simpa [seq] using hst0_E
    | succ n ih =>
      have hsucc : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n st0
      rw [hsucc, pow_succ]
      exact le_trans (hstep_E (seq n)) (by linarith)
  let r : ℝ := Real.sqrt 3 / 2
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hr_lt78 : r < 7 / 8 := by
    dsimp only [r]
    have hrt : Real.sqrt 3 < 7 / 4 := by
      have hsq : (3 : ℝ) < (7 / 4 : ℝ) ^ 2 := by norm_num
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) hsq
    linarith
  have hr1 : r < 1 := by linarith
  have hseq_D : ∀ n : ℕ, flagDist (seq (n + 1)).cfg (seq n).cfg ≤ (1 + r) * r ^ n := by
    intro n
    have hsucc : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n st0
    rw [hsucc]
    have hrt : Real.sqrt (flagEnergy (seq n).cfg) ≤ 2 * r ^ n := by
      have h1 := Real.sqrt_le_sqrt (hseq_E n)
      have h4 : Real.sqrt (4 * (3 / 4 : ℝ) ^ n) = 2 * r ^ n := by
        rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
            show (3 / 4 : ℝ) ^ n = (r ^ n) ^ 2 by
              rw [← pow_mul, mul_comm n 2, pow_mul]
              congr 1; dsimp only [r]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
            Real.sqrt_sq (pow_nonneg hr0 n)]
      exact h1.trans_eq h4
    have hstepn := hstep_D (seq n)
    have hpos : 0 ≤ (1 / 2 : ℝ) * (1 + r) := by linarith
    calc
      flagDist (step (seq n)).cfg (seq n).cfg
          ≤ (1 / 2 : ℝ) * (1 + r) * Real.sqrt (flagEnergy (seq n).cfg) := hstepn
      _ ≤ (1 / 2 : ℝ) * (1 + r) * (2 * r ^ n) := mul_le_mul_of_nonneg_left hrt hpos
      _ = (1 + r) * r ^ n := by ring
  -- Coordinatewise control by `flagDist`
  let Cflag : ℝ := Real.sqrt (3 * (Fintype.card (Flag Fq ℓ) : ℝ))
  have hCflag_nn : 0 ≤ Cflag := Real.sqrt_nonneg _
  have hfl_ex_L : ∀ L : Sub1 Fq ℓ, ∃ fl : Flag Fq ℓ, fl.1.1 = L := fun L => by
    have hpos : 0 < (Finset.univ.filter fun P : Sub2 Fq ℓ => L.1 ≤ P.1).card := by
      rw [hLcnt L]; exact hdegL
    rcases Finset.card_pos.mp hpos with ⟨P, hP⟩
    exact ⟨⟨(L, P), (Finset.mem_filter.mp hP).2⟩, rfl⟩
  have hfl_ex_P : ∀ P : Sub2 Fq ℓ, ∃ fl : Flag Fq ℓ, fl.1.2 = P := fun P => by
    have hpos : 0 < (Finset.univ.filter fun L : Sub1 Fq ℓ => L.1 ≤ P.1).card := by
      rw [hPcnt P]; omega
    rcases Finset.card_pos.mp hpos with ⟨L, hL⟩
    exact ⟨⟨(L, P), (Finset.mem_filter.mp hL).2⟩, rfl⟩
  have hcoord_le : ∀ (c₁ c₂ : FlagCfg Fq ℓ Y),
      dist c₁.y0 c₂.y0 ≤ Cflag * flagDist c₁ c₂ ∧
      (∀ L : Sub1 Fq ℓ, dist (c₁.yL L) (c₂.yL L) ≤ Cflag * flagDist c₁ c₂) ∧
      (∀ P : Sub2 Fq ℓ, dist (c₁.yP P) (c₂.yP P) ≤ Cflag * flagDist c₁ c₂) := by
    intro c₁ c₂
    have hmul : Cflag * flagDist c₁ c₂ =
        Real.sqrt (∑ fl : Flag Fq ℓ,
          (dist c₁.y0 c₂.y0 ^ 2 + dist (c₁.yL fl.1.1) (c₂.yL fl.1.1) ^ 2 +
            dist (c₁.yP fl.1.2) (c₂.yP fl.1.2) ^ 2)) := by
      dsimp only [Cflag, flagDist, flagDistSq]
      rw [← Real.sqrt_mul (by linarith), mul_div_cancel₀ _ (by linarith)]
    have hle_sum : ∀ fl : Flag Fq ℓ,
        dist c₁.y0 c₂.y0 ^ 2 + dist (c₁.yL fl.1.1) (c₂.yL fl.1.1) ^ 2 +
          dist (c₁.yP fl.1.2) (c₂.yP fl.1.2) ^ 2 ≤
        ∑ fl' : Flag Fq ℓ,
          (dist c₁.y0 c₂.y0 ^ 2 + dist (c₁.yL fl'.1.1) (c₂.yL fl'.1.1) ^ 2 +
            dist (c₁.yP fl'.1.2) (c₂.yP fl'.1.2) ^ 2) := fun fl =>
      Finset.single_le_sum
        (f := fun fl' : Flag Fq ℓ => dist c₁.y0 c₂.y0 ^ 2 +
          dist (c₁.yL fl'.1.1) (c₂.yL fl'.1.1) ^ 2 + dist (c₁.yP fl'.1.2) (c₂.yP fl'.1.2) ^ 2)
        (fun _ _ => add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
        (Finset.mem_univ fl)
    have hneF : Nonempty (Flag Fq ℓ) := Fintype.card_pos_iff.mp hdF
    refine ⟨?_, ?_, ?_⟩
    · rcases hneF with ⟨fl⟩
      rw [hmul]
      conv_lhs => rw [← Real.sqrt_sq dist_nonneg]
      have h1 : dist c₁.y0 c₂.y0 ^ 2 ≤
          dist c₁.y0 c₂.y0 ^ 2 + dist (c₁.yL fl.1.1) (c₂.yL fl.1.1) ^ 2 +
            dist (c₁.yP fl.1.2) (c₂.yP fl.1.2) ^ 2 := by
        linarith [sq_nonneg (dist (c₁.yL fl.1.1) (c₂.yL fl.1.1)),
          sq_nonneg (dist (c₁.yP fl.1.2) (c₂.yP fl.1.2))]
      exact Real.sqrt_le_sqrt (le_trans h1 (hle_sum fl))
    · intro L; rcases hfl_ex_L L with ⟨fl, rfl⟩
      rw [hmul]
      conv_lhs => rw [← Real.sqrt_sq dist_nonneg]
      have h1 : dist (c₁.yL fl.1.1) (c₂.yL fl.1.1) ^ 2 ≤
          dist c₁.y0 c₂.y0 ^ 2 + dist (c₁.yL fl.1.1) (c₂.yL fl.1.1) ^ 2 +
            dist (c₁.yP fl.1.2) (c₂.yP fl.1.2) ^ 2 := by
        linarith [sq_nonneg (dist c₁.y0 c₂.y0), sq_nonneg (dist (c₁.yP fl.1.2) (c₂.yP fl.1.2))]
      exact Real.sqrt_le_sqrt (le_trans h1 (hle_sum fl))
    · intro P; rcases hfl_ex_P P with ⟨fl, rfl⟩
      rw [hmul]
      conv_lhs => rw [← Real.sqrt_sq dist_nonneg]
      have h1 : dist (c₁.yP fl.1.2) (c₂.yP fl.1.2) ^ 2 ≤
          dist c₁.y0 c₂.y0 ^ 2 + dist (c₁.yL fl.1.1) (c₂.yL fl.1.1) ^ 2 +
            dist (c₁.yP fl.1.2) (c₂.yP fl.1.2) ^ 2 := by
        linarith [sq_nonneg (dist c₁.y0 c₂.y0), sq_nonneg (dist (c₁.yL fl.1.1) (c₂.yL fl.1.1))]
      exact Real.sqrt_le_sqrt (le_trans h1 (hle_sum fl))
  -- Cauchy convergence of every coordinate
  have hcauchy0 : CauchySeq (fun n => (seq n).cfg.y0) :=
    cauchySeq_of_step_geom _ (Cflag * (1 + r)) r (mul_nonneg hCflag_nn (by linarith)) hr0 hr1 fun n =>
      le_trans (hcoord_le _ _).1 (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hseq_D n) hCflag_nn)
  have hcauchyL : ∀ L : Sub1 Fq ℓ, CauchySeq (fun n => (seq n).cfg.yL L) := fun L =>
    cauchySeq_of_step_geom _ (Cflag * (1 + r)) r (mul_nonneg hCflag_nn (by linarith)) hr0 hr1 fun n =>
      le_trans ((hcoord_le _ _).2.1 L) (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hseq_D n) hCflag_nn)
  have hcauchyP : ∀ P : Sub2 Fq ℓ, CauchySeq (fun n => (seq n).cfg.yP P) := fun P =>
    cauchySeq_of_step_geom _ (Cflag * (1 + r)) r (mul_nonneg hCflag_nn (by linarith)) hr0 hr1 fun n =>
      le_trans ((hcoord_le _ _).2.2 P) (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hseq_D n) hCflag_nn)
  rcases cauchySeq_tendsto_of_complete hcauchy0 with ⟨y0Star, hy0lim⟩
  let yLStar : Sub1 Fq ℓ → Y := fun L => Classical.choose (cauchySeq_tendsto_of_complete (hcauchyL L))
  have hyLlim : ∀ L, Tendsto (fun n => (seq n).cfg.yL L) atTop (𝓝 (yLStar L)) := fun L =>
    Classical.choose_spec (cauchySeq_tendsto_of_complete (hcauchyL L))
  let yPStar : Sub2 Fq ℓ → Y := fun P => Classical.choose (cauchySeq_tendsto_of_complete (hcauchyP P))
  have hyPlim : ∀ P, Tendsto (fun n => (seq n).cfg.yP P) atTop (𝓝 (yPStar P)) := fun P =>
    Classical.choose_spec (cauchySeq_tendsto_of_complete (hcauchyP P))
  -- Limit configuration has zero energy ⇒ `yLStar L = y0Star` and `yPStar P = y0Star`
  let limCfg : FlagCfg Fq ℓ Y := ⟨y0Star, yLStar, yPStar⟩
  have hE_lim : Tendsto (fun n => flagEnergy (seq n).cfg) atTop (𝓝 (flagEnergy limCfg)) := by
    dsimp only [flagEnergy, e0L, e0P, eLP, limCfg]
    refine (((Tendsto.div_const (tendsto_finsetSum _ fun fl _ =>
        ((hy0lim.dist (hyLlim fl.1.1)).pow 2)) _).add
      (Tendsto.div_const (tendsto_finsetSum _ fun fl _ =>
        ((hy0lim.dist (hyPlim fl.1.2)).pow 2)) _)).add
      (Tendsto.div_const (tendsto_finsetSum _ fun fl _ =>
        (((hyLlim fl.1.1).dist (hyPlim fl.1.2)).pow 2)) _)).div_const 3
  have hE_zero : flagEnergy limCfg = 0 := by
    have h0_lim : Tendsto (fun n : ℕ => (4 : ℝ) * (3 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).const_mul 4
    have hle0 : flagEnergy limCfg ≤ 0 := le_of_tendsto_of_tendsto hE_lim h0_lim (Eventually.of_forall hseq_E)
    exact le_antisymm hle0 (flagEnergy_nonneg limCfg)
  have hEqL : ∀ L : Sub1 Fq ℓ, yLStar L = y0Star := by
    intro L
    rcases hfl_ex_L L with ⟨fl, hfl⟩
    have he0L_0 : e0L limCfg = 0 := by
      have h1 : 0 ≤ e0L limCfg := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hFpos)
      have h2 : 0 ≤ e0P limCfg := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hFpos)
      have h3 : 0 ≤ eLP limCfg := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hFpos)
      dsimp only [flagEnergy] at hE_zero; linarith
    have hsum0 : ∑ fl' : Flag Fq ℓ, dist y0Star (yLStar fl'.1.1) ^ 2 = 0 := by
      dsimp only [e0L, limCfg] at he0L_0
      exact (div_eq_zero_iff.mp he0L_0).resolve_right hFpos.ne'
    have hterm : dist y0Star (yLStar fl.1.1) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 fl (Finset.mem_univ fl)
    rw [hfl] at hterm
    exact (dist_eq_zero.mp (sq_eq_zero_iff.mp hterm)).symm
  have hEqP : ∀ P : Sub2 Fq ℓ, yPStar P = y0Star := by
    intro P
    rcases hfl_ex_P P with ⟨fl, hfl⟩
    have he0P_0 : e0P limCfg = 0 := by
      have h1 : 0 ≤ e0L limCfg := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hFpos)
      have h2 : 0 ≤ e0P limCfg := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hFpos)
      have h3 : 0 ≤ eLP limCfg := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hFpos)
      dsimp only [flagEnergy] at hE_zero; linarith
    have hsum0 : ∑ fl' : Flag Fq ℓ, dist y0Star (yPStar fl'.1.2) ^ 2 = 0 := by
      dsimp only [e0P, limCfg] at he0P_0
      exact (div_eq_zero_iff.mp he0P_0).resolve_right hFpos.ne'
    have hterm : dist y0Star (yPStar fl.1.2) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 fl (Finset.mem_univ fl)
    rw [hfl] at hterm
    exact (dist_eq_zero.mp (sq_eq_zero_iff.mp hterm)).symm
  -- `y0Star` is fixed by every `K_V` (`finrank V ≤ 2`), hence by all of `G`
  have hfix_KV : ∀ (V : Submodule Fq (Fin ℓ → Fq)), Module.finrank Fq V ≤ 2 →
      ∀ g ∈ addrKSet Fq ℓ G V, g • y0Star = y0Star := by
    intro V hV g hg
    have hcont : Continuous (fun y : Y => g • y) := iso_continuous (fun y => g • y) (hiso g)
    have hfin : Module.finrank Fq V = 0 ∨ Module.finrank Fq V = 1 ∨ Module.finrank Fq V = 2 := by omega
    rcases hfin with h0 | h1 | h2
    · have hVbot : V = ⊥ := Submodule.finrank_eq_zero.mp h0
      rw [hVbot] at hg
      have hlim1 : Tendsto (fun n => g • (seq n).cfg.y0) atTop (𝓝 (g • y0Star)) :=
        (hcont.tendsto y0Star).comp hy0lim
      have hlim2 : Tendsto (fun n => g • (seq n).cfg.y0) atTop (𝓝 y0Star) := by
        simpa only [fun n => (seq n).hy0fix g hg] using hy0lim
      exact tendsto_nhds_unique hlim1 hlim2
    · let L : Sub1 Fq ℓ := ⟨V, h1⟩
      have hlim1 : Tendsto (fun n => g • (seq n).cfg.yL L) atTop (𝓝 (g • yLStar L)) :=
        (hcont.tendsto (yLStar L)).comp (hyLlim L)
      have hlim2 : Tendsto (fun n => g • (seq n).cfg.yL L) atTop (𝓝 (yLStar L)) := by
        simpa only [fun n => (seq n).hyLfix L g hg] using hyLlim L
      have hfixL : g • yLStar L = yLStar L := tendsto_nhds_unique hlim1 hlim2
      simpa [hEqL L] using hfixL
    · let P : Sub2 Fq ℓ := ⟨V, h2⟩
      have hlim1 : Tendsto (fun n => g • (seq n).cfg.yP P) atTop (𝓝 (g • yPStar P)) :=
        (hcont.tendsto (yPStar P)).comp (hyPlim P)
      have hlim2 : Tendsto (fun n => g • (seq n).cfg.yP P) atTop (𝓝 (yPStar P)) := by
        simpa only [fun n => (seq n).hyPfix P g hg] using hyPlim P
      have hfixP : g • yPStar P = yPStar P := tendsto_nhds_unique hlim1 hlim2
      simpa [hEqP P] using hfixP
  have hfix_G : ∀ g : G, g • y0Star = y0Star := by
    let Stab : Subgroup G :=
      { carrier := { g : G | g • y0Star = y0Star }
        mul_mem' := fun ha hb => by change (_ * _) • y0Star = y0Star; rw [mul_smul, hb, ha]
        one_mem' := one_smul G y0Star
        inv_mem' := fun {a} ha => by
          change a⁻¹ • y0Star = y0Star
          have := congrArg (a⁻¹ • ·) ha
          simpa [inv_smul_smul] using this.symm }
    have hsub : (⋃ (V : Submodule Fq (Fin ℓ → Fq)) (_ : Module.finrank Fq V ≤ 2),
        addrKSet Fq ℓ G V) ⊆ (Stab : Set G) := by
      intro g hg
      simp only [Set.mem_iUnion] at hg
      rcases hg with ⟨V, hV, hgV⟩
      exact hfix_KV V hV g hgV
    have htop : (⊤ : Subgroup G) ≤ Stab := by
      rw [← hgen, Subgroup.closure_le]
      exact hsub
    intro g; exact htop (Subgroup.mem_top g)
  -- Distance bound `dist x y0Star ≤ 16 < 50`
  have hdist_le16 : dist x y0Star ≤ 16 := by
    have hstep_bound : ∀ n : ℕ, flagDist (constCfg x) (seq n).cfg ≤ 16 := by
      intro n
      have htri : flagDist (constCfg x) (seq n).cfg ≤
          1 + ∑ k ∈ Finset.range n, (1 + r) * r ^ k := by
        induction n with
        | zero => simpa [seq] using hst0_dist
        | succ n ih =>
          rw [Finset.sum_range_succ]
          have ht := flagDist_triangle hdF (constCfg x) (seq n).cfg (seq (n + 1)).cfg
          rw [flagDist_symm (seq n).cfg (seq (n + 1)).cfg] at ht
          have hs := hseq_D n
          linarith
      have hgeom : ∑ k ∈ Finset.range n, (1 + r) * r ^ k ≤ 15 := by
        rw [← Finset.mul_sum, geom_sum_eq (ne_of_lt hr1)]
        have h1r : 0 < 1 - r := by linarith
        have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
        have hfrac : (r ^ n - 1) / (r - 1) ≤ 1 / (1 - r) := by
          rw [show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
            have h1 : r - 1 = -(1 - r) := by ring
            have h2 : r ^ n - 1 = -(1 - r ^ n) := by ring
            rw [h1, h2, neg_div_neg_eq]]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1r)
        have h15 : (1 + r) * (1 / (1 - r)) ≤ 15 := by
          rw [mul_one_div, div_le_iff₀ h1r]; linarith
        exact le_trans (mul_le_mul_of_nonneg_left hfrac (by linarith)) h15
      linarith
    have hDlim : Tendsto (fun n => flagDist (constCfg x) (seq n).cfg) atTop
        (𝓝 (flagDist (constCfg x) limCfg)) := by
      dsimp only [flagDist, flagDistSq, constCfg, limCfg]
      refine Real.continuous_sqrt.continuousAt.tendsto.comp ?_
      refine Tendsto.div_const (tendsto_finsetSum _ fun fl _ => ?_) _
      exact (((tendsto_const_nhds.dist hy0lim).pow 2).add
        ((tendsto_const_nhds.dist (hyLlim fl.1.1)).pow 2)).add
        ((tendsto_const_nhds.dist (hyPlim fl.1.2)).pow 2)
    have hlim_eq : flagDist (constCfg x) limCfg = dist x y0Star := by
      have heq_cfg : limCfg = constCfg y0Star := by
        dsimp only [limCfg, constCfg]
        congr 1
        · funext L; exact hEqL L
        · funext P; exact hEqP P
      rw [heq_cfg, flagDist_const hdF]
    rw [← hlim_eq]
    exact le_of_tendsto hDlim (Eventually.of_forall hstep_bound)
  refine ⟨⟨y0Star, hfix_G, by linarith⟩, fun g => ?_⟩
  have h1 := dist_triangle x y0Star (g • x)
  have h2 : dist y0Star (g • x) = dist x y0Star := by
    conv_lhs => rw [← hfix_G g]
    rw [hiso g, dist_comm]
  linarith

end ContractionAndFixedPoint

/-! ## Section 5: Part (4) — Unconditional specialization to `G_full` -/

section FullAddressGroup

/-- Full fiber-preserving address group `G_full` generated by all `V`-fiber-preserving families
with `finrank V ≤ 2`. -/
private abbrev addrGFull (Fq : Type) [Field Fq] [Fintype Fq] (ℓ : ℕ) :
    Subgroup (∀ h : ℕ, Equiv.Perm (Fin (2 ^ h)) → Equiv.Perm (addrI Fq ℓ h)) :=
  Subgroup.closure
    (⋃ (V : Submodule Fq (Fin ℓ → Fq)) (_ : Module.finrank Fq V ≤ 2),
      { g : ∀ h : ℕ, Equiv.Perm (Fin (2 ^ h)) → Equiv.Perm (addrI Fq ℓ h) |
        ∀ h π ι, addrSameFiber Fq ℓ h V ι (g h π ι) })

/-- `addrGFull` is generated by `⋃_{finrank V ≤ 2} K_full(V)`. -/
private lemma addrGFull_gen (Fq : Type) [Field Fq] [Fintype Fq] (ℓ : ℕ) :
    Subgroup.closure
      (⋃ (V : Submodule Fq (Fin ℓ → Fq)) (_ : Module.finrank Fq V ≤ 2),
        addrKSet Fq ℓ (addrGFull Fq ℓ) V) = ⊤ := by
  let H : Subgroup (addrGFull Fq ℓ) :=
    Subgroup.closure
      (⋃ (V : Submodule Fq (Fin ℓ → Fq)) (_ : Module.finrank Fq V ≤ 2),
        addrKSet Fq ℓ (addrGFull Fq ℓ) V)
  rw [eq_top_iff]
  intro g _
  have hsub : addrGFull Fq ℓ ≤ H.map (addrGFull Fq ℓ).subtype := by
    rw [Subgroup.closure_le]
    intro f hf
    simp only [Set.mem_iUnion] at hf
    rcases hf with ⟨V, hV, hfV⟩
    have hfG : f ∈ addrGFull Fq ℓ :=
      Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨V, Set.mem_iUnion.mpr ⟨hV, hfV⟩⟩)
    refine ⟨⟨f, hfG⟩, ?_, rfl⟩
    exact Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨V, Set.mem_iUnion.mpr ⟨hV, hfV⟩⟩)
  rcases hsub g.2 with ⟨u, huH, hug⟩
  have hEq : u = g := Subtype.ext hug
  exact hEq ▸ huH

/-- On `G_full`, any two `P`-balanced `k`-namings are matched by a permutation `g ∈ K_full(P)`
that fixes every point where the two namings already agree (proves both axioms (c) and (e)). -/
private lemma full_match_balanced {Fq : Type} [Field Fq] [Fintype Fq] {ℓ : ℕ}
    (P : Sub2 Fq ℓ) (k : ℕ)
    (ν₁ ν₂ : ∀ h, Equiv.Perm (Fin (2 ^ h)) → addrI Fq ℓ h → (Fin k → addrU Fq ℓ h × addrU Fq ℓ h))
    (h1 : addrIsBalanced Fq ℓ P.1 k ν₁) (h2 : addrIsBalanced Fq ℓ P.1 k ν₂) :
    ∃ g ∈ addrKSet Fq ℓ (addrGFull Fq ℓ) P.1,
      (∀ h π ι, ν₂ h π ι = ν₁ h π ((g.1 h π)⁻¹ ι)) ∧
      (∀ h π ι, ν₁ h π ι = ν₂ h π ι → g.1 h π ι = ι) := by
  have hper : ∀ (h : ℕ) (π : Equiv.Perm (Fin (2 ^ h))),
      ∃ σ : Equiv.Perm (addrI Fq ℓ h),
        (∀ ι, addrSameFiber Fq ℓ h P.1 ι (σ ι)) ∧
        (∀ ι, ν₂ h π ι = ν₁ h π (σ⁻¹ ι)) ∧
        (∀ ι, ν₁ h π ι = ν₂ h π ι → σ ι = ι) := by
    intro h π
    let Q := Fin (addrR Fq ℓ h) → ((Fin ℓ → Fq) ⧸ P.1)
    let projQ : addrI Fq ℓ h → Q := fun ι t => Submodule.mkQ P.1 (fun j => ι.1 j t)
    have hsame_iff : ∀ ι₀ ι : addrI Fq ℓ h, addrSameFiber Fq ℓ h P.1 ι₀ ι ↔ projQ ι = projQ ι₀ := by
      intro ι₀ ι
      constructor
      · intro hF; funext t; dsimp only [projQ]
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]; exact hF t
      · intro hQ t; have := congrFun hQ t; dsimp only [projQ] at this
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at this; exact this
    let W := Fin k → addrU Fq ℓ h × addrU Fq ℓ h
    let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    have hWpos : 0 < Fintype.card W := by
      have : Nonempty W := ⟨fun _ => (fun _ => 0, fun _ => 0)⟩
      exact Fintype.card_pos
    have hfib_ex : ∀ y : Q,
        ∃ τ : Equiv.Perm { ι : addrI Fq ℓ h // projQ ι = y },
          (∀ ι : { ι : addrI Fq ℓ h // projQ ι = y }, ν₂ h π ι.1 = ν₁ h π (τ⁻¹ ι).1) ∧
          (∀ ι : { ι : addrI Fq ℓ h // projQ ι = y }, ν₁ h π ι.1 = ν₂ h π ι.1 → τ ι = ι) := by
      intro y
      let Fy := { ι : addrI Fq ℓ h // projQ ι = y }
      by_cases hne : Nonempty Fy
      · rcases hne with ⟨ι₀⟩
        let w₀ : W := fun _ => (fun _ => 0, fun _ => 0)
        let T₁ : ℕ := (Finset.univ.filter fun ι : Fy => ν₁ h π ι.1 = w₀).card
        let T₂ : ℕ := (Finset.univ.filter fun ι : Fy => ν₂ h π ι.1 = w₀).card
        have hcnt_eq : ∀ (ν : addrI Fq ℓ h → W) (w : W),
            (Finset.univ.filter fun ι : Fy => ν ι.1 = w).card =
            (Finset.univ.filter fun ι : addrI Fq ℓ h =>
              addrSameFiber Fq ℓ h P.1 ι₀.1 ι ∧ ν ι = w).card := by
          intro ν w
          refine Finset.card_bij (fun ι _ => ι.1) ?_ ?_ ?_
          · intro ι hι
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι ⊢
            exact ⟨(hsame_iff ι₀.1 ι.1).mpr (ι.2.trans ι₀.2.symm), hι⟩
          · intro _ _ _ _ heq; exact Subtype.ext heq
          · intro ι hι
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι
            refine ⟨⟨ι, ((hsame_iff ι₀.1 ι).mp hι.1).trans ι₀.2⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hι.2
        have hbal1 : ∀ x : Fin (Fintype.card W),
            (Finset.univ.filter fun ι : Fy => eW (ν₁ h π ι.1) = x).card = T₁ := by
          intro x
          have heq : (Finset.univ.filter fun ι : Fy => eW (ν₁ h π ι.1) = x) =
              (Finset.univ.filter fun ι : Fy => ν₁ h π ι.1 = eW.symm x) := by
            ext ι; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.eq_symm_apply]
          rw [heq, hcnt_eq, h1 h π ι₀.1 (eW.symm x) w₀, ← hcnt_eq]
        have hbal2 : ∀ x : Fin (Fintype.card W),
            (Finset.univ.filter fun ι : Fy => eW (ν₂ h π ι.1) = x).card = T₂ := by
          intro x
          have heq : (Finset.univ.filter fun ι : Fy => eW (ν₂ h π ι.1) = x) =
              (Finset.univ.filter fun ι : Fy => ν₂ h π ι.1 = eW.symm x) := by
            ext ι; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.eq_symm_apply]
          rw [heq, hcnt_eq, h2 h π ι₀.1 (eW.symm x) w₀, ← hcnt_eq]
        have hT12 : T₁ = T₂ := by
          have hs1 : Fintype.card Fy = Fintype.card W * T₁ := by
            rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
              (f := fun ι : Fy => eW (ν₁ h π ι.1)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            have : ∑ x : Fin (Fintype.card W),
                (Finset.univ.filter fun ι : Fy => eW (ν₁ h π ι.1) = x).card =
                ∑ _x : Fin (Fintype.card W), T₁ :=
              Finset.sum_congr rfl fun x _ => hbal1 x
            rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          have hs2 : Fintype.card Fy = Fintype.card W * T₂ := by
            rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
              (f := fun ι : Fy => eW (ν₂ h π ι.1)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            have : ∑ x : Fin (Fintype.card W),
                (Finset.univ.filter fun ι : Fy => eW (ν₂ h π ι.1) = x).card =
                ∑ _x : Fin (Fintype.card W), T₂ :=
              Finset.sum_congr rfl fun x _ => hbal2 x
            rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          exact Nat.eq_of_mul_eq_mul_left hWpos (hs1.symm.trans hs2)
        rw [← hT12] at hbal2
        rcases match_balanced_on_diff (Fintype.card W) T₁
          (fun ι : Fy => eW (ν₁ h π ι.1)) (fun ι : Fy => eW (ν₂ h π ι.1)) hbal1 hbal2 with
          ⟨τ, hτmatch, hτfix⟩
        exact ⟨τ, fun ι => eW.injective (hτmatch ι), fun ι heq => hτfix ι (congrArg eW heq)⟩
      · exact ⟨1, fun ι => (hne ⟨ι⟩).elim, fun ι _ => (hne ⟨ι⟩).elim⟩
    let τFam : ∀ y : Q, Equiv.Perm { ι : addrI Fq ℓ h // projQ ι = y } :=
      fun y => Classical.choose (hfib_ex y)
    have hτMatch : ∀ y (ι : { ι : addrI Fq ℓ h // projQ ι = y }),
        ν₂ h π ι.1 = ν₁ h π ((τFam y)⁻¹ ι).1 := fun y => (Classical.choose_spec (hfib_ex y)).1
    have hτFix : ∀ y (ι : { ι : addrI Fq ℓ h // projQ ι = y }),
        ν₁ h π ι.1 = ν₂ h π ι.1 → τFam y ι = ι := fun y => (Classical.choose_spec (hfib_ex y)).2
    let σ : Equiv.Perm (addrI Fq ℓ h) := stitchPerm projQ τFam
    refine ⟨σ, fun ι => (hsame_iff ι (σ ι)).mpr (stitchPerm_proj projQ τFam ι), ?_, ?_⟩
    · intro ι
      exact hτMatch (projQ ι) ⟨ι, rfl⟩
    · intro ι heq
      have h1 := hτFix (projQ ι) ⟨ι, rfl⟩ heq
      exact congrArg Subtype.val h1
  let f : ∀ h, Equiv.Perm (Fin (2 ^ h)) → Equiv.Perm (addrI Fq ℓ h) :=
    fun h π => Classical.choose (hper h π)
  have hf_fib : ∀ h π ι, addrSameFiber Fq ℓ h P.1 ι (f h π ι) :=
    fun h π => (Classical.choose_spec (hper h π)).1
  have hf_match : ∀ h π ι, ν₂ h π ι = ν₁ h π ((f h π)⁻¹ ι) :=
    fun h π => (Classical.choose_spec (hper h π)).2.1
  have hf_fix : ∀ h π ι, ν₁ h π ι = ν₂ h π ι → f h π ι = ι :=
    fun h π => (Classical.choose_spec (hper h π)).2.2
  have hf_mem : f ∈ addrGFull Fq ℓ :=
    Subgroup.subset_closure
      (Set.mem_iUnion.mpr ⟨P.1, Set.mem_iUnion.mpr ⟨by omega, hf_fib⟩⟩)
  exact ⟨⟨f, hf_mem⟩, hf_fib, hf_match, hf_fix⟩

/-- On `G_full`, any two `P`-balanced `addrDStar`-namings admit jointly balanced coupled namings
`lam₁, lam₂` disagreeing on `< 2 * |U_h| ^ addrM` points per `P`-fiber (proves axiom (d)). -/
private lemma full_couple_balanced {Fq : Type} [Field Fq] [Fintype Fq] (hq : 1000 ≤ Fintype.card Fq)
    {ℓ : ℕ} (P : Sub2 Fq ℓ)
    (ν₁ ν₂ : ∀ h, Equiv.Perm (Fin (2 ^ h)) → addrI Fq ℓ h →
      (Fin addrDStar → addrU Fq ℓ h × addrU Fq ℓ h))
    (h1 : addrIsBalanced Fq ℓ P.1 addrDStar ν₁) (h2 : addrIsBalanced Fq ℓ P.1 addrDStar ν₂) :
    ∃ lam₁ lam₂ : ∀ h, Equiv.Perm (Fin (2 ^ h)) → addrI Fq ℓ h →
      (Fin addrDStar → addrU Fq ℓ h × addrU Fq ℓ h),
      addrIsBalanced Fq ℓ P.1 (2 * addrDStar) (addrPairNaming Fq ℓ ν₁ lam₁) ∧
      addrIsBalanced Fq ℓ P.1 (2 * addrDStar) (addrPairNaming Fq ℓ ν₂ lam₂) ∧
      ∀ h π ι₀, (Finset.univ.filter fun ι : addrI Fq ℓ h =>
        addrSameFiber Fq ℓ h P.1 ι₀ ι ∧ lam₁ h π ι ≠ lam₂ h π ι).card <
          2 * Fintype.card (addrU Fq ℓ h) ^ addrM := by
  have hc_pos : ∀ h : ℕ, 1 ≤ addrC Fq ℓ h := by
    intro h
    let q := Fintype.card Fq
    have hbounds := addr_size_bounds q ℓ addrDStar h hq
    have hcardU : Fintype.card (addrU Fq ℓ h) = q ^ addrR Fq ℓ h := by simp [addrU, q]
    have hch_eq : addrC Fq ℓ h =
        if 100 * ℓ ^ 2 ≤ q ^ (addrM * addrR0 Fq ℓ h) then
          2 * ((2 ^ h + (q ^ addrR Fq ℓ h) ^ (ℓ + addrM) - 1) / (q ^ addrR Fq ℓ h) ^ (ℓ + addrM))
        else 2 * 2 ^ h := by
      change (if 100 * ℓ ^ 2 ≤ q ^ (addrM * addrR0 Fq ℓ h) then
        2 * ((2 ^ h + Fintype.card (addrU Fq ℓ h) ^ (ℓ + addrM) - 1) /
          Fintype.card (addrU Fq ℓ h) ^ (ℓ + addrM))
        else 2 * 2 ^ h) = _
      rw [hcardU]
    have hge : 2 * 2 ^ h ≤ addrC Fq ℓ h * (q ^ addrR Fq ℓ h) ^ (ℓ + addrM) := by
      rw [hch_eq]; exact hbounds.1
    by_contra hc0; push Not at hc0
    have hc0' : addrC Fq ℓ h = 0 := by omega
    rw [hc0', zero_mul] at hge
    have h2h : 0 < 2 ^ h := by positivity
    omega
  have hper : ∀ (h : ℕ) (π : Equiv.Perm (Fin (2 ^ h))),
      ∃ (l₁ l₂ : addrI Fq ℓ h → (Fin addrDStar → addrU Fq ℓ h × addrU Fq ℓ h)),
        (∀ ι₀ w₁ w₂,
          (Finset.univ.filter fun ι : addrI Fq ℓ h =>
            addrSameFiber Fq ℓ h P.1 ι₀ ι ∧
            (fun k : Fin (2 * addrDStar) =>
              if hk : k.1 < addrDStar then ν₁ h π ι ⟨k.1, hk⟩ else l₁ ι ⟨k.1 - addrDStar, by omega⟩) = w₁).card =
          (Finset.univ.filter fun ι : addrI Fq ℓ h =>
            addrSameFiber Fq ℓ h P.1 ι₀ ι ∧
            (fun k : Fin (2 * addrDStar) =>
              if hk : k.1 < addrDStar then ν₁ h π ι ⟨k.1, hk⟩ else l₁ ι ⟨k.1 - addrDStar, by omega⟩) = w₂).card) ∧
        (∀ ι₀ w₁ w₂,
          (Finset.univ.filter fun ι : addrI Fq ℓ h =>
            addrSameFiber Fq ℓ h P.1 ι₀ ι ∧
            (fun k : Fin (2 * addrDStar) =>
              if hk : k.1 < addrDStar then ν₂ h π ι ⟨k.1, hk⟩ else l₂ ι ⟨k.1 - addrDStar, by omega⟩) = w₁).card =
          (Finset.univ.filter fun ι : addrI Fq ℓ h =>
            addrSameFiber Fq ℓ h P.1 ι₀ ι ∧
            (fun k : Fin (2 * addrDStar) =>
              if hk : k.1 < addrDStar then ν₂ h π ι ⟨k.1, hk⟩ else l₂ ι ⟨k.1 - addrDStar, by omega⟩) = w₂).card) ∧
        (∀ ι₀, (Finset.univ.filter fun ι : addrI Fq ℓ h =>
          addrSameFiber Fq ℓ h P.1 ι₀ ι ∧ l₁ ι ≠ l₂ ι).card <
            2 * Fintype.card (addrU Fq ℓ h) ^ addrM) := by
    intro h π
    let Q := Fin (addrR Fq ℓ h) → ((Fin ℓ → Fq) ⧸ P.1)
    let projQ : addrI Fq ℓ h → Q := fun ι t => Submodule.mkQ P.1 (fun j => ι.1 j t)
    have hsame_iff : ∀ ι₀ ι : addrI Fq ℓ h, addrSameFiber Fq ℓ h P.1 ι₀ ι ↔ projQ ι = projQ ι₀ := by
      intro ι₀ ι
      constructor
      · intro hF; funext t; dsimp only [projQ]
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]; exact hF t
      · intro hQ t; have := congrFun hQ t; dsimp only [projQ] at this
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at this; exact this
    let W := Fin addrDStar → addrU Fq ℓ h × addrU Fq ℓ h
    let K : ℕ := Fintype.card W
    let eW : W ≃ Fin K := Fintype.equivFin W
    let B : ℕ := addrC Fq ℓ h * Fintype.card (addrU Fq ℓ h) ^ 2
    have hUpos : 1 ≤ Fintype.card (addrU Fq ℓ h) := by
      have : Nonempty (addrU Fq ℓ h) := ⟨fun _ => 0⟩
      exact Fintype.card_pos
    have hK_eq : K = Fintype.card (addrU Fq ℓ h) ^ (2 * addrDStar) := by
      dsimp only [K, W]
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← pow_two, ← pow_mul, mul_comm]
    have hK3_eq : K ^ 3 = Fintype.card (addrU Fq ℓ h) ^ addrM := by
      have hexp : 2 * addrDStar * 3 = addrM := by rw [addrM_eq]; ring
      rw [hK_eq, ← pow_mul, hexp]
    have hK_pos : 1 ≤ K := by rw [hK_eq]; exact Nat.one_le_pow _ _ hUpos
    have hB_pos : 1 ≤ B := Nat.mul_pos (hc_pos h) (Nat.pow_pos hUpos)
    have hfib_ex : ∀ y : Q,
        ∃ b₁ b₂ : { ι : addrI Fq ℓ h // projQ ι = y } → Fin K,
          (Nonempty { ι : addrI Fq ℓ h // projQ ι = y } →
            (∀ x z : Fin K, (Finset.univ.filter fun ι : { ι : addrI Fq ℓ h // projQ ι = y } =>
              eW (ν₁ h π ι.1) = x ∧ b₁ ι = z).card = K * B) ∧
            (∀ x z : Fin K, (Finset.univ.filter fun ι : { ι : addrI Fq ℓ h // projQ ι = y } =>
              eW (ν₂ h π ι.1) = x ∧ b₂ ι = z).card = K * B) ∧
            (Finset.univ.filter fun ι : { ι : addrI Fq ℓ h // projQ ι = y } => b₁ ι ≠ b₂ ι).card <
              2 * K ^ 3) := by
      intro y
      let Fy := { ι : addrI Fq ℓ h // projQ ι = y }
      by_cases hne : Nonempty Fy
      · rcases hne with ⟨ι₀⟩
        have hFy_card : Fintype.card Fy = K ^ 3 * B := by
          have h1 : Fintype.card Fy =
              (Finset.univ.filter fun ι : addrI Fq ℓ h => addrSameFiber Fq ℓ h P.1 ι₀.1 ι).card := by
            rw [← Finset.card_univ]
            refine Finset.card_bij (fun ι _ => ι.1) ?_ ?_ ?_
            · intro ι _
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsame_iff ι₀.1 ι.1).mpr (ι.2.trans ι₀.2.symm)⟩
            · intro _ _ _ _ heq; exact Subtype.ext heq
            · intro ι hι
              exact ⟨⟨ι, ((hsame_iff ι₀.1 ι).mp (Finset.mem_filter.mp hι).2).trans ι₀.2⟩,
                Finset.mem_univ _, rfl⟩
          rw [h1, plane_fiber_card P.1 P.2 ι₀.1, pow_add, hK3_eq]
          dsimp only [B]; ring
        have hcnt_side : ∀ (ν : addrI Fq ℓ h → W),
            (∀ w₁ w₂, (Finset.univ.filter fun ι : addrI Fq ℓ h =>
                addrSameFiber Fq ℓ h P.1 ι₀.1 ι ∧ ν ι = w₁).card =
              (Finset.univ.filter fun ι : addrI Fq ℓ h =>
                addrSameFiber Fq ℓ h P.1 ι₀.1 ι ∧ ν ι = w₂).card) →
            ∀ x : Fin K, (Finset.univ.filter fun ι : Fy => eW (ν ι.1) = x).card = K ^ 2 * B := by
          intro ν hν x
          have hconst : ∀ z : Fin K,
              (Finset.univ.filter fun ι : Fy => eW (ν ι.1) = z).card =
              (Finset.univ.filter fun ι : Fy => eW (ν ι.1) = x).card := by
            intro z
            have hbij : ∀ u : Fin K,
                (Finset.univ.filter fun ι : Fy => eW (ν ι.1) = u).card =
                (Finset.univ.filter fun ι : addrI Fq ℓ h =>
                  addrSameFiber Fq ℓ h P.1 ι₀.1 ι ∧ ν ι = eW.symm u).card := by
              intro u
              refine Finset.card_bij (fun ι _ => ι.1) ?_ ?_ ?_
              · intro ι hι
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι ⊢
                exact ⟨(hsame_iff ι₀.1 ι.1).mpr (ι.2.trans ι₀.2.symm), (Equiv.eq_symm_apply eW).mpr hι⟩
              · intro _ _ _ _ heq; exact Subtype.ext heq
              · intro ι hι
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι
                refine ⟨⟨ι, ((hsame_iff ι₀.1 ι).mp hι.1).trans ι₀.2⟩, ?_, rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact (Equiv.eq_symm_apply eW).mp hι.2
            rw [hbij z, hbij x, hν (eW.symm z) (eW.symm x)]
          have hsum : Fintype.card Fy = K * (Finset.univ.filter fun ι : Fy => eW (ν ι.1) = x).card := by
            rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
              (f := fun ι : Fy => eW (ν ι.1)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            rw [Finset.sum_congr rfl fun z _ => hconst z, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, smul_eq_mul]
          have hmul : K * (Finset.univ.filter fun ι : Fy => eW (ν ι.1) = x).card = K * (K ^ 2 * B) := by
            rw [← hsum, hFy_card]; ring
          exact Nat.eq_of_mul_eq_mul_left hK_pos hmul
        rcases balanced_naming_coupling Fy K B hK_pos hB_pos hFy_card
          (fun ι : Fy => eW (ν₁ h π ι.1)) (fun ι : Fy => eW (ν₂ h π ι.1))
          (hcnt_side (ν₁ h π) (h1 h π ι₀.1)) (hcnt_side (ν₂ h π) (h2 h π ι₀.1)) with
          ⟨b₁, b₂, _, hb₁, hb₂, _, _, _, hdiff_lt, _, _⟩
        exact ⟨b₁, b₂, fun _ => ⟨hb₁, hb₂, hdiff_lt⟩⟩
      · exact ⟨fun _ => ⟨0, hK_pos⟩, fun _ => ⟨0, hK_pos⟩, fun h => (hne h).elim⟩
    let b₁Fam : ∀ y : Q, { ι : addrI Fq ℓ h // projQ ι = y } → Fin K :=
      fun y => Classical.choose (hfib_ex y)
    let b₂Fam : ∀ y : Q, { ι : addrI Fq ℓ h // projQ ι = y } → Fin K :=
      fun y => Classical.choose (Classical.choose_spec (hfib_ex y))
    have hbSpec : ∀ y : Q, Nonempty { ι : addrI Fq ℓ h // projQ ι = y } →
        (∀ x z : Fin K, (Finset.univ.filter fun ι : { ι : addrI Fq ℓ h // projQ ι = y } =>
          eW (ν₁ h π ι.1) = x ∧ b₁Fam y ι = z).card = K * B) ∧
        (∀ x z : Fin K, (Finset.univ.filter fun ι : { ι : addrI Fq ℓ h // projQ ι = y } =>
          eW (ν₂ h π ι.1) = x ∧ b₂Fam y ι = z).card = K * B) ∧
        (Finset.univ.filter fun ι : { ι : addrI Fq ℓ h // projQ ι = y } =>
          b₁Fam y ι ≠ b₂Fam y ι).card < 2 * K ^ 3 :=
      fun y => Classical.choose_spec (Classical.choose_spec (hfib_ex y))
    let l₁ : addrI Fq ℓ h → W := fun ι => eW.symm (b₁Fam (projQ ι) ⟨ι, rfl⟩)
    let l₂ : addrI Fq ℓ h → W := fun ι => eW.symm (b₂Fam (projQ ι) ⟨ι, rfl⟩)
    have hpair_cnt : ∀ (ν : addrI Fq ℓ h → W)
        (bFam : ∀ y : Q, { ι : addrI Fq ℓ h // projQ ι = y } → Fin K)
        (hb : ∀ y, Nonempty { ι : addrI Fq ℓ h // projQ ι = y } →
          ∀ x z : Fin K, (Finset.univ.filter fun ι : { ι : addrI Fq ℓ h // projQ ι = y } =>
            eW (ν ι.1) = x ∧ bFam y ι = z).card = K * B)
        (ι₀ : addrI Fq ℓ h) (w : Fin (2 * addrDStar) → addrU Fq ℓ h × addrU Fq ℓ h),
        (Finset.univ.filter fun ι : addrI Fq ℓ h =>
          addrSameFiber Fq ℓ h P.1 ι₀ ι ∧
          (fun k : Fin (2 * addrDStar) =>
            if hk : k.1 < addrDStar then ν ι ⟨k.1, hk⟩
            else eW.symm (bFam (projQ ι) ⟨ι, rfl⟩) ⟨k.1 - addrDStar, by omega⟩) = w).card = K * B := by
      intro ν bFam hb ι₀ w
      let y := projQ ι₀
      let wFst : W := fun i => w ⟨i.1, by omega⟩
      let wSnd : W := fun i => w ⟨i.1 + addrDStar, by omega⟩
      rw [← hb y ⟨⟨ι₀, rfl⟩⟩ (eW wFst) (eW wSnd)]
      refine Finset.card_bij (fun ι hι => ⟨ι, (hsame_iff ι₀ ι).mp (Finset.mem_filter.mp hι).2.1⟩) ?_ ?_ ?_
      · intro ι hι
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι ⊢
        rcases hι with ⟨hF, hcomb⟩
        have hq : projQ ι = y := (hsame_iff ι₀ ι).mp hF
        have hfst : ν ι = wFst := by
          funext i
          have := congrFun hcomb ⟨i.1, by omega⟩
          simpa [wFst, i.2] using this
        have hsnd : eW.symm (bFam (projQ ι) ⟨ι, rfl⟩) = wSnd := by
          funext i
          have := congrFun hcomb ⟨i.1 + addrDStar, by omega⟩
          have hnot : ¬ (i.1 + addrDStar < addrDStar) := by omega
          have hsub : (⟨i.1 + addrDStar - addrDStar, by omega⟩ : Fin addrDStar) = i :=
            Fin.ext (by dsimp; omega)
          simpa [wSnd, hnot, hsub] using this
        refine ⟨congrArg eW hfst, ?_⟩
        have hcast : ∀ (y' : Q) (hy : projQ ι = y'),
            bFam y' ⟨ι, hy⟩ = bFam (projQ ι) ⟨ι, rfl⟩ := by
          intro y' hy; subst hy; rfl
        rw [hcast y hq]
        exact (Equiv.symm_apply_eq eW).mp hsnd
      · intro _ _ _ _ heq; exact congrArg Subtype.val heq
      · intro ι hι
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι
        refine ⟨ι.1, ?_, Subtype.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(hsame_iff ι₀ ι.1).mpr ι.2, ?_⟩
        have hcast : ∀ (y' : Q) (hy : projQ ι.1 = y'),
            bFam y' ⟨ι.1, hy⟩ = bFam (projQ ι.1) ⟨ι.1, rfl⟩ := by
          intro y' hy; subst hy; rfl
        funext k
        by_cases hk : k.1 < addrDStar
        · simp only [dif_pos hk]
          have h1 := congrFun (eW.injective hι.1) ⟨k.1, hk⟩
          exact h1
        · simp only [dif_neg hk]
          have hb_eq : bFam (projQ ι.1) ⟨ι.1, rfl⟩ = eW wSnd := by
            rw [← hcast y ι.2]; exact hι.2
          rw [hb_eq, Equiv.symm_apply_apply]
          dsimp only [wSnd]
          exact congrArg w (Fin.ext (by dsimp; omega))
    refine ⟨l₁, l₂, fun ι₀ w₁ w₂ => ?_, fun ι₀ w₁ w₂ => ?_, fun ι₀ => ?_⟩
    · rw [hpair_cnt (ν₁ h π) b₁Fam (fun y hy => (hbSpec y hy).1) ι₀ w₁,
          hpair_cnt (ν₁ h π) b₁Fam (fun y hy => (hbSpec y hy).1) ι₀ w₂]
    · rw [hpair_cnt (ν₂ h π) b₂Fam (fun y hy => (hbSpec y hy).2.1) ι₀ w₁,
          hpair_cnt (ν₂ h π) b₂Fam (fun y hy => (hbSpec y hy).2.1) ι₀ w₂]
    · let y := projQ ι₀
      have hcard_eq :
          (Finset.univ.filter fun ι : addrI Fq ℓ h =>
            addrSameFiber Fq ℓ h P.1 ι₀ ι ∧ l₁ ι ≠ l₂ ι).card =
          (Finset.univ.filter fun ι : { ι : addrI Fq ℓ h // projQ ι = y } =>
            b₁Fam y ι ≠ b₂Fam y ι).card := by
        have hcast : ∀ (ι : addrI Fq ℓ h) (y' : Q) (hy : projQ ι = y'),
            b₁Fam y' ⟨ι, hy⟩ = b₁Fam (projQ ι) ⟨ι, rfl⟩ ∧
            b₂Fam y' ⟨ι, hy⟩ = b₂Fam (projQ ι) ⟨ι, rfl⟩ := by
          intro ι y' hy; subst hy; exact ⟨rfl, rfl⟩
        refine Finset.card_bij (fun ι hι => ⟨ι, (hsame_iff ι₀ ι).mp (Finset.mem_filter.mp hι).2.1⟩) ?_ ?_ ?_
        · intro ι hι
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι ⊢
          have hc := hcast ι y ((hsame_iff ι₀ ι).mp hι.1)
          rw [hc.1, hc.2]
          intro heq; exact hι.2 (congrArg eW.symm heq)
        · intro _ _ _ _ heq; exact congrArg Subtype.val heq
        · intro ι hι
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι
          refine ⟨ι.1, ?_, Subtype.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨(hsame_iff ι₀ ι.1).mpr ι.2, ?_⟩
          have hc := hcast ι.1 y ι.2
          intro heq
          apply hι
          rw [hc.1, hc.2]
          exact eW.symm.injective heq
      rw [hcard_eq, ← hK3_eq]
      exact (hbSpec y ⟨⟨ι₀, rfl⟩⟩).2.2
  refine ⟨fun h π => Classical.choose (hper h π),
    fun h π => Classical.choose (Classical.choose_spec (hper h π)), ?_, ?_, ?_⟩
  · intro h π ι₀ w₁ w₂
    exact (Classical.choose_spec (Classical.choose_spec (hper h π))).1 ι₀ w₁ w₂
  · intro h π ι₀ w₁ w₂
    exact (Classical.choose_spec (Classical.choose_spec (hper h π))).2.1 ι₀ w₁ w₂
  · intro h π ι₀
    exact (Classical.choose_spec (Classical.choose_spec (hper h π))).2.2 ι₀

/-- **Part (4)**: Unconditional specialization of Lemma 6.3 to `G_full`. -/
private lemma address_group_fixed_point_full
    (Fq : Type) [Field Fq] [Fintype Fq] (hq : 1000 ≤ Fintype.card Fq)
    (ℓ : ℕ) (hℓ : 3 ≤ ℓ)
    (Y : Type) [MetricSpace Y] [SquaredMidpointSpace Y] (hInc : IsIncidenceSpace Fq Y)
    [MulAction (addrGFull Fq ℓ) Y]
    (hiso : ∀ (g : addrGFull Fq ℓ) (y₁ y₂ : Y), dist (g • y₁) (g • y₂) = dist y₁ y₂)
    (x : Y)
    (hbdd : ∀ (V : Submodule Fq (Fin ℓ → Fq)), Module.finrank Fq V ≤ 2 →
      ∀ g ∈ addrKSet Fq ℓ (addrGFull Fq ℓ) V, dist x (g • x) ≤ 1)
    (hvan : ∀ (g : addrGFull Fq ℓ),
      Tendsto (fun h : ℕ =>
        sSup { r : ℝ | ∃ π : Equiv.Perm (Fin (2 ^ h)),
          r = ((Finset.univ.filter fun ι : addrI Fq ℓ h => g.1 h π ι ≠ ι).card : ℝ) /
            (Fintype.card (addrI Fq ℓ h) : ℝ) })
        atTop (𝓝 0) →
      g • x = x) :
    (∃ yStar : Y, (∀ g : addrGFull Fq ℓ, g • yStar = yStar) ∧ dist x yStar < 50) ∧
    (∀ g : addrGFull Fq ℓ, dist x (g • x) ≤ 100) := by
  refine address_group_fixed_point_admissible Fq hq ℓ hℓ (addrGFull Fq ℓ) (addrGFull_gen Fq ℓ)
    (fun P =>
      { FeasP := fun _ _ => True
        hA := fun _ _ _ _ _ => trivial
        hB := fun _ _ _ _ _ => trivial
        hC := fun k _ ν₁ ν₂ h1 h2 _ _ =>
          let ⟨g, hg, hm, _⟩ := full_match_balanced P k ν₁ ν₂ h1 h2
          ⟨g, hg, hm⟩
        hD := fun ν₁ ν₂ h1 h2 _ _ =>
          let ⟨l₁, l₂, hb1, hb2, hdiff⟩ := full_couple_balanced hq P ν₁ ν₂ h1 h2
          ⟨l₁, l₂, hb1, hb2, trivial, trivial, trivial, trivial, hdiff⟩
        hE := fun l₁ l₂ h1 h2 _ _ _ => full_match_balanced P addrDStar l₁ l₂ h1 h2 })
    Y hInc hiso x hbdd hvan

end FullAddressGroup

end SimpleOmega94.AddressGroupFixedPoint

open SimpleOmega94 in
theorem solution :
    -- (1a) Bipartite Euler-tour halving
    (∀ (A B E : Type) [Fintype A] [Fintype B] [Fintype E]
        (src : E → A) (dst : E → B) (D s : ℕ),
      (∀ a : A, (Finset.univ.filter fun e => src e = a).card ≤ D) →
      (∀ b : B, (Finset.univ.filter fun e => dst e = b).card ≤ D) →
      ∃ color : E → Fin (2 ^ s),
        ∀ c : Fin (2 ^ s),
          (∀ a : A, (Finset.univ.filter fun e => src e = a ∧ color e = c).card ≤
            (D + 2 ^ s - 1) / 2 ^ s) ∧
          (∀ b : B, (Finset.univ.filter fun e => dst e = b ∧ color e = c).card ≤
            (D + 2 ^ s - 1) / 2 ^ s)) ∧
    -- (1b) Address space `I_h` & Euler-tour factorization `ϖ`
    (∀ (Fq : Type) [Field Fq] [Fintype Fq], 1000 ≤ Fintype.card Fq →
      ∀ (ℓ : ℕ), 3 ≤ ℓ →
        let q : ℕ := Fintype.card Fq
        let dStar : ℕ := 50000
        let m : ℕ := 6 * dStar
        let r0 : ℕ → ℕ := fun h => Nat.log q (2 ^ h) / (ℓ + m)
        let r : ℕ → ℕ := fun h => if 100 * ℓ ^ 2 ≤ q ^ (m * r0 h) then r0 h else 0
        let U : ℕ → Type := fun h => Fin (r h) → Fq
        let c : ℕ → ℕ := fun h =>
          if 100 * ℓ ^ 2 ≤ q ^ (m * r0 h) then
            2 * ((2 ^ h + Fintype.card (U h) ^ (ℓ + m) - 1) / Fintype.card (U h) ^ (ℓ + m))
          else 2 * 2 ^ h
        let I : ℕ → Type := fun h => (Fin ℓ → U h) × Fin (c h) × (Fin m → U h)
        let sameFiber : ∀ (h : ℕ), Submodule Fq (Fin ℓ → Fq) → I h → I h → Prop :=
          fun h V ι ι' => ∀ t : Fin (r h), (fun j => ι'.1 j t - ι.1 j t) ∈ V
        ∀ (h : ℕ),
          2 * 2 ^ h ≤ Fintype.card (I h) ∧
          Fintype.card (I h) < 4 * 2 ^ h ∧
          (∃ ι₀ : Fin (2 ^ h) ↪ I h, ∀ i : Fin (2 ^ h), (ι₀ i).2.1.1 < c h / 2) ∧
          (∀ (ι₀ : Fin (2 ^ h) ↪ I h), (∀ i : Fin (2 ^ h), (ι₀ i).2.1.1 < c h / 2) →
            ∀ (π : Equiv.Perm (Fin (2 ^ h))),
              ∃ (lam lam' : Fin ℓ → Equiv.Perm (I h)) (kap : Equiv.Perm (I h)),
                (∀ (j : Fin ℓ) (ι : I h),
                  sameFiber h (Submodule.span Fq {Pi.single j (1 : Fq)}) ι (lam j ι) ∧
                  sameFiber h (Submodule.span Fq {Pi.single j (1 : Fq)}) ι (lam' j ι)) ∧
                (∀ ι : I h, sameFiber h ⊥ ι (kap ι)) ∧
                let leftProd : Equiv.Perm (I h) :=
                  (List.finRange ℓ).foldl (fun acc j => lam j * acc) 1
                let rightProd : Equiv.Perm (I h) :=
                  (List.finRange ℓ).foldr (fun j acc => lam' j * acc) 1
                ∀ i : Fin (2 ^ h), (rightProd * kap * leftProd) (ι₀ i) = ι₀ (π i))) ∧
    -- (2) Combinatorial balanced-naming coupling and small-support matching on any `K^3 * B` fiber
    (∀ (F : Type) [Fintype F] (K B : ℕ), 1 ≤ K → 1 ≤ B → Fintype.card F = K ^ 3 * B →
      ∀ (f₁ f₂ : F → Fin K),
        (∀ x : Fin K, (Finset.univ.filter fun ι => f₁ ι = x).card = K ^ 2 * B) →
        (∀ x : Fin K, (Finset.univ.filter fun ι => f₂ ι = x).card = K ^ 2 * B) →
        ∃ (b₁ b₂ : F → Fin K) (τ : Equiv.Perm F),
          (∀ x y : Fin K, (Finset.univ.filter fun ι => f₁ ι = x ∧ b₁ ι = y).card = K * B) ∧
          (∀ x y : Fin K, (Finset.univ.filter fun ι => f₂ ι = x ∧ b₂ ι = y).card = K * B) ∧
          (∀ ι : F, b₂ ι = b₁ (τ⁻¹ ι)) ∧
          (∀ ι : F, b₁ ι = b₂ ι → τ ι = ι) ∧
          (Finset.univ.filter fun ι : F => b₁ ι ≠ b₂ ι).card ≤ 2 * K ^ 2 * (K - 1) ∧
          (Finset.univ.filter fun ι : F => b₁ ι ≠ b₂ ι).card < 2 * K ^ 3 ∧
          (Finset.univ.filter fun ι : F => τ ι ≠ ι).card ≤ 2 * K ^ 2 * (K - 1) ∧
          (Finset.univ.filter fun ι : F => τ ι ≠ ι).card < 2 * K ^ 3) ∧
    -- (3) Bounded-distance fixed point for any admissible address group `G` (Lemma 6.3)
    (∀ (Fq : Type) [Field Fq] [Fintype Fq], 1000 ≤ Fintype.card Fq →
      ∀ (ℓ : ℕ), 3 ≤ ℓ →
        let q : ℕ := Fintype.card Fq
        let dStar : ℕ := 50000
        let m : ℕ := 6 * dStar
        let r0 : ℕ → ℕ := fun h => Nat.log q (2 ^ h) / (ℓ + m)
        let r : ℕ → ℕ := fun h => if 100 * ℓ ^ 2 ≤ q ^ (m * r0 h) then r0 h else 0
        let U : ℕ → Type := fun h => Fin (r h) → Fq
        let c : ℕ → ℕ := fun h =>
          if 100 * ℓ ^ 2 ≤ q ^ (m * r0 h) then
            2 * ((2 ^ h + Fintype.card (U h) ^ (ℓ + m) - 1) / Fintype.card (U h) ^ (ℓ + m))
          else 2 * 2 ^ h
        let I : ℕ → Type := fun h => (Fin ℓ → U h) × Fin (c h) × (Fin m → U h)
        let sameFiber : ∀ (h : ℕ), Submodule Fq (Fin ℓ → Fq) → I h → I h → Prop :=
          fun h V ι ι' => ∀ t : Fin (r h), (fun j => ι'.1 j t - ι.1 j t) ∈ V
        let isBalanced :
            Submodule Fq (Fin ℓ → Fq) → ∀ (k : ℕ),
              (∀ h, Equiv.Perm (Fin (2 ^ h)) → I h → (Fin k → U h × U h)) → Prop :=
          fun P k ν =>
            ∀ (h : ℕ) (π : Equiv.Perm (Fin (2 ^ h))) (ι₀ : I h) (w₁ w₂ : Fin k → U h × U h),
              (Finset.univ.filter fun ι : I h => sameFiber h P ι₀ ι ∧ ν h π ι = w₁).card =
              (Finset.univ.filter fun ι : I h => sameFiber h P ι₀ ι ∧ ν h π ι = w₂).card
        let pairNaming :
            (∀ h, Equiv.Perm (Fin (2 ^ h)) → I h → (Fin dStar → U h × U h)) →
            (∀ h, Equiv.Perm (Fin (2 ^ h)) → I h → (Fin dStar → U h × U h)) →
            (∀ h, Equiv.Perm (Fin (2 ^ h)) → I h → (Fin (2 * dStar) → U h × U h)) :=
          fun ν₁ ν₂ h π ι k =>
            if hk : k.1 < dStar then ν₁ h π ι ⟨k.1, hk⟩
            else ν₂ h π ι ⟨k.1 - dStar, by omega⟩
        ∀ (G : Subgroup (∀ h : ℕ, Equiv.Perm (Fin (2 ^ h)) → Equiv.Perm (I h))),
          let KSet : Submodule Fq (Fin ℓ → Fq) → Set G :=
            fun V => { g : G | ∀ h π ι, sameFiber h V ι (g.1 h π ι) }
          Subgroup.closure
              (⋃ (V : Submodule Fq (Fin ℓ → Fq)) (_ : Module.finrank Fq V ≤ 2), KSet V) = ⊤ →
          ∀ (Feas : ∀ (P : Submodule Fq (Fin ℓ → Fq)), Module.finrank Fq P = 2 →
              ∀ (k : ℕ), (∀ h, Equiv.Perm (Fin (2 ^ h)) → I h → (Fin k → U h × U h)) → Prop),
            (∀ (P : Submodule Fq (Fin ℓ → Fq)) (hP : Module.finrank Fq P = 2),
              -- (a) Balanced affine-shifted tuples are feasible
              (∀ (πP : (Fin ℓ → Fq) →ₗ[Fq] Fq × Fq),
                (∀ v ∈ P, πP v = 0 → v = 0) →
                ∀ (k : ℕ) (A : Fin k → (Fin m → Fq) →ₗ[Fq] Fq × Fq),
                  let aff : ∀ h, Equiv.Perm (Fin (2 ^ h)) → I h → (Fin k → U h × U h) :=
                    fun h _ ι i =>
                      (fun t => (πP (fun j => ι.1 j t)).1 + (A i (fun s => ι.2.2 s t)).1,
                       fun t => (πP (fun j => ι.1 j t)).2 + (A i (fun s => ι.2.2 s t)).2)
                  isBalanced P k aff → Feas P hP k aff) ∧
              -- (b) Feasible namings are closed under `K_P` precomposition
              (∀ (k : ℕ) (ν : ∀ h, Equiv.Perm (Fin (2 ^ h)) → I h → (Fin k → U h × U h))
                  (g : G), g ∈ KSet P →
                Feas P hP k ν → Feas P hP k (fun h π ι => ν h π ((g.1 h π)⁻¹ ι))) ∧
              -- (c) `K_P` acts transitively on balanced feasible `k`-namings (`k = 1, 2*dStar`)
              (∀ (k : ℕ), k = 1 ∨ k = 2 * dStar →
                ∀ (ν₁ ν₂ : ∀ h, Equiv.Perm (Fin (2 ^ h)) → I h → (Fin k → U h × U h)),
                  isBalanced P k ν₁ → isBalanced P k ν₂ →
                  Feas P hP k ν₁ → Feas P hP k ν₂ →
                  ∃ g ∈ KSet P, ∀ h π ι, ν₂ h π ι = ν₁ h π ((g.1 h π)⁻¹ ι)) ∧
              -- (d) Feasible balanced `dStar`-namings admit jointly independent coupled namings
              (∀ (ν₁ ν₂ : ∀ h, Equiv.Perm (Fin (2 ^ h)) → I h → (Fin dStar → U h × U h)),
                isBalanced P dStar ν₁ → isBalanced P dStar ν₂ →
                Feas P hP dStar ν₁ → Feas P hP dStar ν₂ →
                ∃ (lam₁ lam₂ : ∀ h, Equiv.Perm (Fin (2 ^ h)) → I h → (Fin dStar → U h × U h)),
                  isBalanced P (2 * dStar) (pairNaming ν₁ lam₁) ∧
                  isBalanced P (2 * dStar) (pairNaming ν₂ lam₂) ∧
                  Feas P hP (2 * dStar) (pairNaming ν₁ lam₁) ∧
                  Feas P hP (2 * dStar) (pairNaming ν₂ lam₂) ∧
                  Feas P hP dStar lam₁ ∧
                  Feas P hP dStar lam₂ ∧
                  ∀ h π ι₀,
                    (Finset.univ.filter fun ι : I h =>
                      sameFiber h P ι₀ ι ∧ lam₁ h π ι ≠ lam₂ h π ι).card <
                        2 * Fintype.card (U h) ^ (6 * dStar)) ∧
              -- (e) Small-disagreement balanced feasible `dStar`-namings are matched inside `K_P`
              (∀ (lam₁ lam₂ : ∀ h, Equiv.Perm (Fin (2 ^ h)) → I h → (Fin dStar → U h × U h)),
                isBalanced P dStar lam₁ → isBalanced P dStar lam₂ →
                Feas P hP dStar lam₁ → Feas P hP dStar lam₂ →
                (∀ h π ι₀,
                  (Finset.univ.filter fun ι : I h =>
                    sameFiber h P ι₀ ι ∧ lam₁ h π ι ≠ lam₂ h π ι).card <
                      2 * Fintype.card (U h) ^ (6 * dStar)) →
                ∃ τ ∈ KSet P,
                  (∀ h π ι, lam₂ h π ι = lam₁ h π ((τ.1 h π)⁻¹ ι)) ∧
                  (∀ h π ι, lam₁ h π ι = lam₂ h π ι → τ.1 h π ι = ι))) →
            ∀ (Y : Type) [MetricSpace Y] [SquaredMidpointSpace Y],
              IsIncidenceSpace Fq Y →
              ∀ [MulAction G Y],
                (∀ (g : G) (y₁ y₂ : Y), dist (g • y₁) (g • y₂) = dist y₁ y₂) →
                ∀ (x : Y),
                  (∀ (V : Submodule Fq (Fin ℓ → Fq)), Module.finrank Fq V ≤ 2 →
                    ∀ g ∈ KSet V, dist x (g • x) ≤ 1) →
                  (∀ (g : G),
                    Tendsto (fun h : ℕ =>
                      sSup { r : ℝ | ∃ π : Equiv.Perm (Fin (2 ^ h)),
                        r = ((Finset.univ.filter fun ι : I h =>
                            g.1 h π ι ≠ ι).card : ℝ) / (Fintype.card (I h) : ℝ) })
                      atTop (𝓝 0) →
                    g • x = x) →
                  (∃ yStar : Y, (∀ g : G, g • yStar = yStar) ∧ dist x yStar < 50) ∧
                  (∀ g : G, dist x (g • x) ≤ 100)) ∧
    -- (4) Unconditional specialization to the full fiber-preserving address group `G_full`
    (∀ (Fq : Type) [Field Fq] [Fintype Fq], 1000 ≤ Fintype.card Fq →
      ∀ (ℓ : ℕ), 3 ≤ ℓ →
        let q : ℕ := Fintype.card Fq
        let dStar : ℕ := 50000
        let m : ℕ := 6 * dStar
        let r0 : ℕ → ℕ := fun h => Nat.log q (2 ^ h) / (ℓ + m)
        let r : ℕ → ℕ := fun h => if 100 * ℓ ^ 2 ≤ q ^ (m * r0 h) then r0 h else 0
        let U : ℕ → Type := fun h => Fin (r h) → Fq
        let c : ℕ → ℕ := fun h =>
          if 100 * ℓ ^ 2 ≤ q ^ (m * r0 h) then
            2 * ((2 ^ h + Fintype.card (U h) ^ (ℓ + m) - 1) / Fintype.card (U h) ^ (ℓ + m))
          else 2 * 2 ^ h
        let I : ℕ → Type := fun h => (Fin ℓ → U h) × Fin (c h) × (Fin m → U h)
        let sameFiber : ∀ (h : ℕ), Submodule Fq (Fin ℓ → Fq) → I h → I h → Prop :=
          fun h V ι ι' => ∀ t : Fin (r h), (fun j => ι'.1 j t - ι.1 j t) ∈ V
        let GFull : Subgroup (∀ h : ℕ, Equiv.Perm (Fin (2 ^ h)) → Equiv.Perm (I h)) :=
          Subgroup.closure
            (⋃ (V : Submodule Fq (Fin ℓ → Fq)) (_ : Module.finrank Fq V ≤ 2),
              { g : ∀ h : ℕ, Equiv.Perm (Fin (2 ^ h)) → Equiv.Perm (I h) |
                ∀ h π ι, sameFiber h V ι (g h π ι) })
        let KFull : Submodule Fq (Fin ℓ → Fq) → Set GFull :=
          fun V => { g : GFull | ∀ h π ι, sameFiber h V ι (g.1 h π ι) }
        ∀ (Y : Type) [MetricSpace Y] [SquaredMidpointSpace Y],
          IsIncidenceSpace Fq Y →
          ∀ [MulAction GFull Y],
            (∀ (g : GFull) (y₁ y₂ : Y), dist (g • y₁) (g • y₂) = dist y₁ y₂) →
            ∀ (x : Y),
              (∀ (V : Submodule Fq (Fin ℓ → Fq)), Module.finrank Fq V ≤ 2 →
                ∀ g ∈ KFull V, dist x (g • x) ≤ 1) →
              (∀ (g : GFull),
                Tendsto (fun h : ℕ =>
                  sSup { r : ℝ | ∃ π : Equiv.Perm (Fin (2 ^ h)),
                    r = ((Finset.univ.filter fun ι : I h =>
                        g.1 h π ι ≠ ι).card : ℝ) / (Fintype.card (I h) : ℝ) })
                  atTop (𝓝 0) →
                g • x = x) →
              (∃ yStar : Y, (∀ g : GFull, g • yStar = yStar) ∧ dist x yStar < 50) ∧
              (∀ g : GFull, dist x (g • x) ≤ 100)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B E _ _ _ src dst D s hA hB
    exact SimpleOmega94.AddressGroupFixedPoint.bipartite_euler_halving A B E src dst D s hA hB
  · intro Fq _ _ hq ℓ hℓ
    exact SimpleOmega94.AddressGroupFixedPoint.address_space_and_factorization Fq hq ℓ hℓ
  · intro F _ K B hK hB hcard f₁ f₂ hf₁ hf₂
    exact SimpleOmega94.AddressGroupFixedPoint.balanced_naming_coupling F K B hK hB hcard f₁ f₂ hf₁ hf₂
  · intro Fq _ _ hq ℓ hℓ q dStar m r0 r U c I sameFiber isBalanced pairNaming G KSet hgen Feas
      hFeas Y _ _ hInc instAct hiso x hbdd hvan
    exact @SimpleOmega94.AddressGroupFixedPoint.address_group_fixed_point_admissible Fq _ _ hq ℓ hℓ
      G hgen
      (fun P =>
        { FeasP := Feas P.1 P.2
          hA := (hFeas P.1 P.2).1
          hB := (hFeas P.1 P.2).2.1
          hC := (hFeas P.1 P.2).2.2.1
          hD := (hFeas P.1 P.2).2.2.2.1
          hE := (hFeas P.1 P.2).2.2.2.2 })
      Y _ _ hInc instAct hiso x hbdd hvan
  · intro Fq _ _ hq ℓ hℓ q dStar m r0 r U c I sameFiber GFull KFull Y _ _ hInc instAct hiso x hbdd
      hvan
    exact @SimpleOmega94.AddressGroupFixedPoint.address_group_fixed_point_full Fq _ _ hq ℓ hℓ Y _ _
      hInc instAct hiso x hbdd hvan
