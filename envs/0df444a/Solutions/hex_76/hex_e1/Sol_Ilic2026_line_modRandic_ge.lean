-- Prove2me | solution 1 for Ilic2026.line_modRandic_ge
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:48:26.694559+00:00
-- url     : https://prove2.me/submissions/bd9fe3c8-c959-4b19-a790-4963f18a2ec3

import Theorems.hex_b7.hex_94.Thm_Ilic2026_line_degree
import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

open SimpleGraph

namespace Ilic2026.GGen

variable {V : Type*}

lemma dg_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    dg G v = G.degree v := by
  unfold dg
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

lemma dg_eq_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    dg G v = ∑ w, if G.Adj v w then (1 : ℝ) else 0 := by
  rw [dg_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
    Finset.natCast_card_filter]

lemma sum_darts_prod [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : V → V → ℝ) :
    ∑ d : G.Dart, F d.fst d.snd = ∑ v, ∑ w, if G.Adj v w then F v w else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun v w => if G.Adj v w then F v w else 0),
    ← Finset.sum_filter]
  have himg : (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2)
      = Finset.univ.image (Dart.toProd : G.Dart → V × V) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨⟨p, h⟩, rfl⟩
    · rintro ⟨d, rfl⟩
      exact d.adj
  rw [himg, Finset.sum_image (fun x _ y _ h => Dart.toProd_injective h)]

lemma sum_darts_edge2 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : V → V → ℝ) (hF : ∀ u v, F u v = F v u) :
    ∑ d : G.Dart, F d.fst d.snd = 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hF⟩ e := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := G.edgeFinset)
    (g := fun d : G.Dart => d.edge) (fun d _ => by simp) (fun d => F d.fst d.snd),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ u v =>
    have h : G.Adj u v := by simpa using he
    have hfib : (Finset.univ.filter fun d' : G.Dart => d'.edge = s(u, v))
        = {(⟨(u, v), h⟩ : G.Dart), (⟨(u, v), h⟩ : G.Dart).symm} :=
      Dart.edge_fiber (⟨(u, v), h⟩ : G.Dart)
    rw [hfib, Finset.sum_pair (Dart.symm_ne _).symm]
    simp only [Dart.symm_mk, Prod.swap_prod_mk, Sym2.lift_mk]
    rw [hF v u]
    ring

lemma sum_edges_eq_half [Fintype V] (G : SimpleGraph V) {_ : Fintype G.edgeSet}
    [DecidableRel G.Adj] (F : V → V → ℝ) (hF : ∀ u v, F u v = F v u) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hF⟩ e
      = 1 / 2 * ∑ v, ∑ w, if G.Adj v w then F v w else 0 := by
  classical
  have h1 := sum_darts_edge2 G F hF
  have h2 := sum_darts_prod G F
  rw [← h2, h1, ← mul_assoc, show (1 : ℝ) / 2 * 2 = 1 by norm_num, one_mul]
  congr!


end Ilic2026.GGen

open SimpleGraph

namespace Ilic2026.Line

open Ilic2026 Ilic2026.GGen

variable {V : Type*}

/-- The number of edges at a vertex is its degree. -/
lemma inc_count [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (v : V) :
    ∑ f : G.edgeSet, (if v ∈ (f : Sym2 V) then (1 : ℝ) else 0) = dg G v := by
  rw [dg_eq_degree, ← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter,
    Finset.natCast_card_filter]
  exact (Finset.sum_subtype G.edgeFinset (fun x => mem_edgeFinset)
    (fun a : Sym2 V => if v ∈ a then (1 : ℝ) else 0)).symm

/-- The number of ordered pairs of distinct edges at a vertex. -/
lemma pair_count [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (v : V) :
    ∑ e : G.edgeSet, ∑ f : G.edgeSet,
        (if e ≠ f ∧ v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then (1 : ℝ) else 0)
      = dg G v * (dg G v - 1) := by
  have inner : ∀ e : G.edgeSet,
      ∑ f : G.edgeSet, (if e ≠ f ∧ v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then (1 : ℝ) else 0)
        = (if v ∈ (e : Sym2 V) then (1 : ℝ) else 0) * (dg G v - 1) := by
    intro e
    by_cases he : v ∈ (e : Sym2 V)
    · simp only [he, true_and, if_true, one_mul]
      rw [← inc_count G v, eq_sub_iff_add_eq]
      have h1 : ∀ f : G.edgeSet, (if v ∈ (f : Sym2 V) then (1 : ℝ) else 0)
          = (if e ≠ f ∧ v ∈ (f : Sym2 V) then (1 : ℝ) else 0) + (if e = f then 1 else 0) := by
        intro f
        by_cases hef : e = f
        · subst hef; simp [he]
        · simp [hef]
      rw [Finset.sum_congr rfl (fun f _ => h1 f), Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp
    · simp [he]
  rw [Finset.sum_congr rfl (fun e _ => inner e), ← Finset.sum_mul, inc_count]

lemma sum_dg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v, dg G v = 2 * (Nat.card G.edgeSet : ℝ) := by
  have h := G.sum_degrees_eq_twice_card_edges
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card] at h
  have h' : ((∑ v, G.degree v : ℕ) : ℝ) = ((2 * Nat.card G.edgeSet : ℕ) : ℝ) := by
    exact_mod_cast congrArg (Nat.cast (R := ℝ)) h
  push_cast at h'
  rw [← h']
  exact Finset.sum_congr rfl fun v _ => dg_eq_degree G v

section Lower

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  [Fintype G.edgeSet] [DecidableRel G.lineGraph.Adj]

/-- The degree of an edge in the line graph is at least the degree of each of its ends. -/
lemma xge (hδ : ∀ v, 2 ≤ dg G v) (e : G.edgeSet) (w : V) (hw : w ∈ (e : Sym2 V)) :
    dg G w ≤ dg G.lineGraph e := by
  obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.mp hw
  rw [Ilic2026.line_degree G e w u hu]
  linarith [hδ u]

lemma x2 (hδ : ∀ v, 2 ≤ dg G v) (e : G.edgeSet) : 2 ≤ dg G.lineGraph e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ u v =>
    have := xge G hδ ⟨s(u, v), he⟩ u (Sym2.mem_mk_left u v)
    linarith [hδ u]

lemma T1 (hδ : ∀ v, 2 ≤ dg G v) :
    ∑ e : G.edgeSet, ∑ f : G.edgeSet,
        (if G.lineGraph.Adj e f then 1 / dg G.lineGraph e else 0)
      = (Fintype.card G.edgeSet : ℝ) := by
  have h : ∀ e : G.edgeSet, ∑ f : G.edgeSet,
      (if G.lineGraph.Adj e f then 1 / dg G.lineGraph e else 0) = 1 := by
    intro e
    have hx := x2 G hδ e
    have h1 : ∀ f : G.edgeSet, (if G.lineGraph.Adj e f then 1 / dg G.lineGraph e else 0)
        = 1 / dg G.lineGraph e * (if G.lineGraph.Adj e f then (1 : ℝ) else 0) := by
      intro f; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun f _ => h1 f), ← Finset.mul_sum, ← dg_eq_sum]
    have : dg G.lineGraph e ≠ 0 := by linarith
    field_simp
  rw [Finset.sum_congr rfl (fun e _ => h e)]
  simp

lemma T2 (hδ : ∀ v, 2 ≤ dg G v) :
    ∑ e : G.edgeSet, ∑ f : G.edgeSet,
        (if G.lineGraph.Adj e f then 1 / dg G.lineGraph f else 0)
      = (Fintype.card G.edgeSet : ℝ) := by
  rw [Finset.sum_comm, ← T1 G hδ]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => ?_
  simp only [G.lineGraph.adj_comm e f]

lemma T3 (hδ : ∀ v, 2 ≤ dg G v) :
    ∑ e : G.edgeSet, ∑ f : G.edgeSet,
        (if G.lineGraph.Adj e f then
          ∑ v, (if v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0) else 0)
      ≤ 2 * (Fintype.card G.edgeSet : ℝ) - Fintype.card V := by
  have hnn : ∀ (e f : G.edgeSet) (v : V),
      0 ≤ (if e ≠ f ∧ v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0) := by
    intro e f v
    split_ifs
    · have := hδ v
      positivity
    · exact le_rfl
  calc ∑ e : G.edgeSet, ∑ f : G.edgeSet,
        (if G.lineGraph.Adj e f then
          ∑ v, (if v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0) else 0)
      ≤ ∑ e : G.edgeSet, ∑ f : G.edgeSet, ∑ v,
          (if e ≠ f ∧ v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0) := by
        refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => ?_
        split_ifs with hadj
        · have hne : e ≠ f := (lineGraph_adj_iff_exists.mp hadj).1
          simp [hne]
        · exact Finset.sum_nonneg fun v _ => hnn e f v
    _ = ∑ v, ∑ e : G.edgeSet, ∑ f : G.edgeSet,
          (if e ≠ f ∧ v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0) := by
        rw [Finset.sum_congr rfl fun (e : G.edgeSet) _ => Finset.sum_comm (s := Finset.univ)
          (t := Finset.univ)
          (f := fun (f : G.edgeSet) (v : V) =>
            if e ≠ f ∧ v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0)]
        exact Finset.sum_comm
    _ = ∑ v, (dg G v - 1) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have h1 : ∀ e f : G.edgeSet,
            (if e ≠ f ∧ v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0)
              = 1 / dg G v *
                (if e ≠ f ∧ v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then (1 : ℝ) else 0) := by
          intro e f; split_ifs <;> simp
        simp only [h1, ← Finset.mul_sum]
        rw [pair_count]
        have : dg G v ≠ 0 := by linarith [hδ v]
        field_simp
    _ = 2 * (Fintype.card G.edgeSet : ℝ) - Fintype.card V := by
        rw [Finset.sum_sub_distrib, sum_dg, Nat.card_eq_fintype_card]
        simp

/-- Lemma 2.1 with `λ = d(w)` for a common end `w` of the two edges. -/
lemma B_le_A (hδ : ∀ v, 2 ≤ dg G v) (e f : G.edgeSet) (hadj : G.lineGraph.Adj e f) :
    1 / dg G.lineGraph e + 1 / dg G.lineGraph f
        - ∑ v, (if v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0)
      ≤ 1 / max (dg G.lineGraph e) (dg G.lineGraph f) := by
  obtain ⟨-, w, hwe, hwf⟩ := lineGraph_adj_iff_exists.mp hadj
  have hw2 := hδ w
  have hxe := xge G hδ e w hwe
  have hxf := xge G hδ f w hwf
  have hphi : 1 / dg G w
      ≤ ∑ v, (if v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0) := by
    have h := Finset.single_le_sum
      (f := fun v => if v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0)
      (s := Finset.univ)
      (fun v _ => by
        split_ifs
        · have := hδ v
          positivity
        · exact le_rfl)
      (Finset.mem_univ w)
    simpa [hwe, hwf] using h
  rcases le_total (dg G.lineGraph e) (dg G.lineGraph f) with h | h
  · rw [max_eq_right h]
    have : 1 / dg G.lineGraph e ≤ 1 / dg G w := one_div_le_one_div_of_le (by linarith) hxe
    linarith
  · rw [max_eq_left h]
    have : 1 / dg G.lineGraph f ≤ 1 / dg G w := one_div_le_one_div_of_le (by linarith) hxf
    linarith

lemma lowerB (hδ : ∀ v, 2 ≤ dg G v) :
    (Fintype.card V : ℝ) ≤ ∑ e : G.edgeSet, ∑ f : G.edgeSet,
      (if G.lineGraph.Adj e f then
        1 / dg G.lineGraph e + 1 / dg G.lineGraph f
          - ∑ v, (if v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0)
      else 0) := by
  have h1 := T1 G hδ
  have h2 := T2 G hδ
  have h3 := T3 G hδ
  have h : ∑ e : G.edgeSet, ∑ f : G.edgeSet,
      (if G.lineGraph.Adj e f then
        1 / dg G.lineGraph e + 1 / dg G.lineGraph f
          - ∑ v, (if v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0)
      else 0)
      = ∑ e : G.edgeSet, ∑ f : G.edgeSet,
          (if G.lineGraph.Adj e f then 1 / dg G.lineGraph e else 0)
        + ∑ e : G.edgeSet, ∑ f : G.edgeSet,
          (if G.lineGraph.Adj e f then 1 / dg G.lineGraph f else 0)
        - ∑ e : G.edgeSet, ∑ f : G.edgeSet,
          (if G.lineGraph.Adj e f then
            ∑ v, (if v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then 1 / dg G v else 0) else 0) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> ring
  rw [h, h1, h2]
  linarith

lemma lowerA (hδ : ∀ v, 2 ≤ dg G v) :
    (Fintype.card V : ℝ) ≤ ∑ e : G.edgeSet, ∑ f : G.edgeSet,
      (if G.lineGraph.Adj e f then 1 / max (dg G.lineGraph e) (dg G.lineGraph f) else 0) := by
  refine (lowerB G hδ).trans (Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => ?_)
  split_ifs with h
  · exact B_le_A G hδ e f h
  · exact le_rfl

end Lower

end Ilic2026.Line

open SimpleGraph Ilic2026 Ilic2026.GGen Ilic2026.Line

theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : ∀ v, 2 ≤ G.degree v) :
    (Fintype.card V : ℝ) / 2 ≤ Ilic2026.modRandic G.lineGraph := by
  classical
  have hd2 : ∀ v, 2 ≤ dg G v := fun v => by rw [dg_eq_degree]; exact_mod_cast hδ v
  unfold Ilic2026.modRandic
  rw [sum_edges_eq_half G.lineGraph
    (fun e f => 1 / max (dg G.lineGraph e) (dg G.lineGraph f)) (fun e f => by simp only [max_comm])]
  have := lowerA G hd2
  linarith
