-- Prove2me | solution 1 for Ilic2026.index_chain
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:25:41.790766+00:00
-- url     : https://prove2.me/submissions/4c57459a-d64c-434d-9559-b383a5783d2f

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

open SimpleGraph

namespace Ilic2026.IndexChain

variable {V : Type*}

lemma dg_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    dg G v = G.degree v := by
  unfold dg
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

lemma sum_darts_fst [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) :
    ∑ d : G.Dart, f d.fst = ∑ v, (G.degree v : ℝ) * f v := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun d : G.Dart => d.fst)
    (f := fun d => f d.fst)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), f d.fst
      = ∑ _d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), f v := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [(Finset.mem_filter.mp hd).2]
  rw [h1, Finset.sum_const, nsmul_eq_mul, G.dart_fst_fiber_card_eq_degree v]

lemma sum_darts_edge [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) :
    ∑ d : G.Dart, f d.fst
      = ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v => f u + f v, fun _ _ => add_comm _ _⟩ e := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := G.edgeFinset)
    (g := fun d : G.Dart => d.edge) (fun d _ => by simp) (fun d => f d.fst)]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ u v =>
    have h : G.Adj u v := by simpa using he
    have hfib : (Finset.univ.filter fun d' : G.Dart => d'.edge = s(u, v))
        = {(⟨(u, v), h⟩ : G.Dart), (⟨(u, v), h⟩ : G.Dart).symm} :=
      Dart.edge_fiber (⟨(u, v), h⟩ : G.Dart)
    rw [hfib, Finset.sum_pair (Dart.symm_ne _).symm]
    simp


lemma sum_edges [Fintype V] (G : SimpleGraph V) {_ : Fintype G.edgeSet} (f : V → ℝ) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => f u + f v, fun _ _ => add_comm _ _⟩ e
      = ∑ v, dg G v * f v := by
  classical
  have h1 := sum_darts_edge G f
  have h2 := sum_darts_fst G f
  simp only [← dg_eq_degree] at h2
  rw [← h2, h1]
  congr!

lemma two_sqrt_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.sqrt (x * y) ≤ (x + y) / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [sq_nonneg (x - y)]

end Ilic2026.IndexChain

open Ilic2026 Ilic2026.IndexChain

theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Ilic2026.modRandic G ≤ Ilic2026.harmonic G ∧ Ilic2026.harmonic G ≤ Ilic2026.randic G ∧
      Ilic2026.randic G ≤ (Fintype.card V : ℝ) / 2 := by
  classical
  have hpos : ∀ {u v : V}, G.Adj u v → 1 ≤ dg G u := by
    intro u v h
    rw [dg_eq_degree]
    exact_mod_cast (G.degree_pos_iff_exists_adj u).mpr ⟨v, h⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold Ilic2026.modRandic Ilic2026.harmonic
    refine Finset.sum_le_sum fun e he => ?_
    induction e using Sym2.ind with
    | _ u v =>
      have h : G.Adj u v := by simpa using he
      have hu := hpos h
      have hv := hpos h.symm
      simp only [Sym2.lift_mk]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rcases le_total (dg G u) (dg G v) with h' | h'
      · rw [max_eq_right h']; linarith
      · rw [max_eq_left h']; linarith
  · unfold Ilic2026.harmonic Ilic2026.randic
    refine Finset.sum_le_sum fun e he => ?_
    induction e using Sym2.ind with
    | _ u v =>
      have h : G.Adj u v := by simpa using he
      have hu : 0 < dg G u := lt_of_lt_of_le one_pos (hpos h)
      have hv : 0 < dg G v := lt_of_lt_of_le one_pos (hpos h.symm)
      simp only [Sym2.lift_mk]
      have hr : 0 < Real.sqrt (dg G u * dg G v) := Real.sqrt_pos.mpr (mul_pos hu hv)
      rw [div_le_div_iff₀ (by positivity) hr]
      have := two_sqrt_le hu hv
      linarith
  · unfold Ilic2026.randic
    have step1 : ∀ e ∈ G.edgeSet,
        Sym2.lift ⟨fun u v => 1 / Real.sqrt (dg G u * dg G v),
            fun u v => by simp only [mul_comm]⟩ e
          ≤ Sym2.lift ⟨fun u v => (fun w => 1 / 2 * (1 / dg G w)) u
              + (fun w => 1 / 2 * (1 / dg G w)) v, fun _ _ => add_comm _ _⟩ e := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have h : G.Adj u v := by simpa using he
        have hu : 0 < dg G u := lt_of_lt_of_le one_pos (hpos h)
        have hv : 0 < dg G v := lt_of_lt_of_le one_pos (hpos h.symm)
        simp only [Sym2.lift_mk]
        have hr : 0 < Real.sqrt (dg G u * dg G v) := Real.sqrt_pos.mpr (mul_pos hu hv)
        have hr2 : Real.sqrt (dg G u * dg G v) ^ 2 = dg G u * dg G v :=
          Real.sq_sqrt (mul_pos hu hv).le
        have h2 := two_sqrt_le hu hv
        have e1 : 1 / 2 * (1 / dg G u) + 1 / 2 * (1 / dg G v)
            = (dg G u + dg G v) / (2 * Real.sqrt (dg G u * dg G v) ^ 2) := by
          rw [hr2]; field_simp; ring
        rw [e1, div_le_div_iff₀ hr (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right h2 hr.le]
    refine le_trans (Finset.sum_le_sum fun e he => step1 e (by simpa using he))
      ((sum_edges G (fun w => 1 / 2 * (1 / dg G w))).trans_le ?_)
    calc ∑ v, dg G v * (1 / 2 * (1 / dg G v)) ≤ ∑ _v : V, (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rcases eq_or_ne (dg G v) 0 with h0 | h0
          · rw [h0]; norm_num
          · rw [show dg G v * (1 / 2 * (1 / dg G v)) = 1 / 2 by field_simp]
      _ = (Fintype.card V : ℝ) / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
