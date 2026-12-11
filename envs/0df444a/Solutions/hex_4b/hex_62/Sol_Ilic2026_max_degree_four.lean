-- Prove2me | solution 1 for Ilic2026.max_degree_four
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:28:42.373592+00:00
-- url     : https://prove2.me/submissions/26c73836-ad5e-4d9d-bbed-57f39287d884

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

open SimpleGraph

namespace Ilic2026.MaxDegFour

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

end Ilic2026.MaxDegFour

open Ilic2026 Ilic2026.MaxDegFour

theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hn : 2 ≤ Fintype.card V) (hΔ : ∀ v, G.degree v ≤ 4) :
    (Fintype.card V : ℝ) / 4 < Ilic2026.randic G := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg1 : ∀ v, 1 ≤ dg G v := by
    intro v
    rw [dg_eq_degree]
    exact_mod_cast hc.preconnected.degree_pos_of_nontrivial v
  have hdeg4 : ∀ v, dg G v ≤ 4 := by
    intro v
    rw [dg_eq_degree]
    exact_mod_cast hΔ v
  unfold Ilic2026.randic
  have step1 : ∀ e ∈ G.edgeSet,
      Sym2.lift ⟨fun u v => (fun w => 1 / 4 * (1 / dg G w)) u
            + (fun w => 1 / 4 * (1 / dg G w)) v, fun _ _ => add_comm _ _⟩ e
        < Sym2.lift ⟨fun u v => 1 / Real.sqrt (dg G u * dg G v),
            fun u v => by simp only [mul_comm]⟩ e := by
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      have hu1 := hdeg1 u
      have hv1 := hdeg1 v
      have hu4 := hdeg4 u
      have hv4 := hdeg4 v
      have hu : 0 < dg G u := by linarith
      have hv : 0 < dg G v := by linarith
      simp only [Sym2.lift_mk]
      have hr : 0 < Real.sqrt (dg G u * dg G v) := Real.sqrt_pos.mpr (mul_pos hu hv)
      have hr2 : Real.sqrt (dg G u * dg G v) ^ 2 = dg G u * dg G v :=
        Real.sq_sqrt (mul_pos hu hv).le
      have hlt : (dg G u + dg G v) / 4 < Real.sqrt (dg G u * dg G v) := by
        rw [Real.lt_sqrt (by positivity)]
        nlinarith [mul_pos hu hv, mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hv1),
          mul_nonneg (sub_nonneg.mpr hu4) (sub_nonneg.mpr hv1),
          mul_nonneg (sub_nonneg.mpr hv4) (sub_nonneg.mpr hu1)]
      have e1 : 1 / 4 * (1 / dg G u) + 1 / 4 * (1 / dg G v)
          = (dg G u + dg G v) / (4 * Real.sqrt (dg G u * dg G v) ^ 2) := by
        rw [hr2]; field_simp; ring
      rw [e1, div_lt_div_iff₀ (by positivity) hr]
      nlinarith [mul_lt_mul_of_pos_right hlt hr]
  have hne : ∀ {_ : Fintype G.edgeSet}, G.edgeFinset.Nonempty := by
    intro _
    obtain ⟨v⟩ : Nonempty V := inferInstance
    obtain ⟨w, hw⟩ := hc.preconnected.exists_adj_of_nontrivial v
    exact ⟨s(v, w), by simpa using hw⟩
  refine lt_of_eq_of_lt ?_
    (Finset.sum_lt_sum_of_nonempty hne fun e he => step1 e (by simpa using he))
  refine Eq.trans ?_ (sum_edges G (fun w => 1 / 4 * (1 / dg G w))).symm
  have : ∀ v, dg G v * (1 / 4 * (1 / dg G v)) = 1 / 4 := by
    intro v
    have := hdeg1 v
    have h0 : dg G v ≠ 0 := by linarith
    field_simp
  rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring
