-- Prove2me | solution 1 for ClusterDecomp.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:49:11.928517+00:00
-- url     : https://prove2.me/submissions/ac7a1c33-386f-4303-ba96-5cf8106efa11

import Mathlib
import Definitions.hex_6c.hex_e2.Def_ClusterDecomp_Alg1Run

open Finset
open scoped ENNReal

namespace ClusterDecomp

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma l33_sum_backbone (A : Finset V) (S : Finset (↥A ⊕ Bool)) (F : V → ℝ) :
    ∑ v ∈ backboneOf A S, F v = ∑ a : ↥A, if Sum.inl a ∈ S then 0 else F a := by
  unfold backboneOf
  rw [Finset.sum_map, Finset.sum_filter, ← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp_all

lemma l33_sum_compl_backbone (A : Finset V) (S : Finset (↥A ⊕ Bool)) (F : V → ℝ) :
    ∑ v ∈ (backboneOf A S)ᶜ, F v =
      ∑ v ∈ Aᶜ, F v + ∑ a : ↥A, if Sum.inl a ∈ S then F a else 0 := by
  have hA : ∑ v ∈ A, F v = ∑ a : ↥A, F a := by
    rw [← Finset.sum_coe_sort]
  have hB : ∑ v ∈ backboneOf A S, F v + ∑ v ∈ (backboneOf A S)ᶜ, F v = ∑ v, F v :=
    Finset.sum_add_sum_compl _ _
  have hA' : ∑ v ∈ A, F v + ∑ v ∈ Aᶜ, F v = ∑ v, F v := Finset.sum_add_sum_compl _ _
  have hsplit : ∑ a : ↥A, F a =
      (∑ a : ↥A, if Sum.inl a ∈ S then 0 else F a) + ∑ a : ↥A, if Sum.inl a ∈ S then F a else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [l33_sum_backbone] at hB
  linarith

omit [Fintype V] in
lemma l33_sum_sub (A U : Finset V) (hUA : U ⊆ A) (F : V → ℝ) :
    ∑ v ∈ U, F v = ∑ a : ↥A, if (a : V) ∈ U then F a else 0 := by
  have h : ∑ v ∈ U, F v = ∑ v ∈ A, if v ∈ U then F v else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hUA]
  rw [h, ← Finset.sum_coe_sort A]

end ClusterDecomp

open ClusterDecomp in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : WGraph V) (hG : G.PosDeg) (A : Finset V)
    (ε p : ℝ) (hε : 0 < ε) (hp : 0 < p) (B : Finset V) (hB : Alg1Run G A ε p B)
    (U : Finset V) (hU : U ⊆ B) :
    G.cut U Bᶜ ≤ (1 + ε / 16) * (G.cut U (B \ U) + (1 + ε / 10) * p * G.vol U) := by
  classical
  obtain ⟨S, ⟨hs, ht, f, hskew, hfeas, hcons, hfair⟩, rfl⟩ := hB
  set α := 1 + ε / 16 with hα_def
  set β := (1 + ε / 10) * p with hβ_def
  have hα : 0 < α := by positivity
  set c := HAcap G A β with hc
  have hBA : backboneOf A S ⊆ A := by
    intro v hv
    unfold backboneOf at hv
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype] at hv
    obtain ⟨a, _, rfl⟩ := hv
    exact a.2
  have hUA : U ⊆ A := hU.trans hBA
  have hUS : ∀ a : ↥A, (a : V) ∈ U → Sum.inl a ∉ S := by
    intro a ha hS
    have := hU ha
    unfold backboneOf at this
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype] at this
    obtain ⟨b, hb, hba⟩ := this
    have : b = a := Subtype.ext hba
    subst this
    exact hb.2 hS
  let P : ↥A ⊕ Bool → Prop := Sum.elim (fun a => (a : V) ∈ U) (fun _ => False)
  -- Conservation: the net flow out of `P` is zero.
  have h1 : ∑ x, (if P x then ∑ v, f x v else 0) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with hx
    · rcases x with a | b
      · exact hcons _ (by simp) (by simp)
      · exact hx.elim
    · rfl
  have h2 : ∑ x, ∑ v, (if P x ∧ P v then f x v else 0) = 0 := by
    have e : ∑ x, ∑ v, (if P x ∧ P v then f x v else 0) =
        -∑ x, ∑ v, (if P x ∧ P v then f x v else 0) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hskew v x]
      by_cases hx : P x <;> by_cases hv : P v <;> simp [hx, hv]
    linarith
  have h3 : ∑ x, ∑ v, (if P x ∧ ¬ P v then f x v else 0) = 0 := by
    have e : ∑ x, (if P x then ∑ v, f x v else 0) =
        ∑ x, ∑ v, (if P x ∧ P v then f x v else 0) +
          ∑ x, ∑ v, (if P x ∧ ¬ P v then f x v else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      split_ifs with hx
      · refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : P v <;> simp [hx, hv]
      · simp [hx]
    linarith
  -- Fairness and feasibility bound each crossing term.
  let g : ↥A ⊕ Bool → ↥A ⊕ Bool → ℝ := fun x v => if v ∈ S then -(c v x / α) else c x v
  have h4 : ∑ x, ∑ v, (if P x ∧ ¬ P v then f x v else 0) ≤
      ∑ x, ∑ v, (if P x ∧ ¬ P v then g x v else 0) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun v _ => ?_
    split_ifs with hxv
    · have hxS : x ∉ S := by
        rcases x with a | b
        · exact hUS a hxv.1
        · exact hxv.1.elim
      simp only [g]
      split_ifs with hvS
      · have := hfair v hvS x hxS
        rw [hskew x v]
        linarith
      · exact (le_abs_self _).trans (hfeas x v)
    · exact le_rfl
  -- Evaluate the bound.
  have h5 : ∑ x, ∑ v, (if P x ∧ ¬ P v then g x v else 0) =
      ∑ a : ↥A, if (a : V) ∈ U then
        (-(G.cut {(a : V)} Aᶜ / α) + β * G.deg a +
          ∑ b : ↥A, if (b : V) ∈ U then 0 else
            (if Sum.inl b ∈ S then -(G.w b a / α) else G.w a b)) else 0 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_bool]
    simp [P, g, c, HAcap, hs, ht]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : (a : V) ∈ U
    · simp only [ha, if_true, true_and]
      have hT : ∀ b : ↥A, (if (b : V) ∉ U then
          (if Sum.inl b ∈ S then -(G.w b a / α) else G.w a b) else 0) =
          if (b : V) ∈ U then 0 else
            (if Sum.inl b ∈ S then -(G.w b a / α) else G.w a b) := by
        intro b; by_cases hb : (b : V) ∈ U <;> simp [hb]
      simp only [hT]
      ring
    · simp [ha]
  have hsing : ∀ x : V, G.cut {x} Aᶜ = ∑ v ∈ Aᶜ, G.w x v := by
    intro x
    unfold WGraph.cut cutCap
    rw [Finset.sum_singleton]
  have hcut1 : G.cut U (backboneOf A S)ᶜ = ∑ a : ↥A, if (a : V) ∈ U then
      (∑ v ∈ Aᶜ, G.w a v + ∑ b : ↥A, if Sum.inl b ∈ S then G.w a b else 0) else 0 := by
    unfold WGraph.cut cutCap
    rw [l33_sum_sub A U hUA]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [l33_sum_compl_backbone]
  have hcut2 : G.cut U (backboneOf A S \ U) = ∑ a : ↥A, if (a : V) ∈ U then
      (∑ b : ↥A, if Sum.inl b ∈ S then 0 else if (b : V) ∈ U then 0 else G.w a b) else 0 := by
    unfold WGraph.cut cutCap
    rw [l33_sum_sub A U hUA]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · rw [Finset.sdiff_eq_filter, Finset.sum_filter, l33_sum_backbone]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : (b : V) ∈ U <;> simp [hb]
    · rfl
  have hvol : G.vol U = ∑ a : ↥A, if (a : V) ∈ U then G.deg a else 0 := by
    unfold WGraph.vol
    rw [l33_sum_sub A U hUA]
  have key : ∑ a : ↥A, (if (a : V) ∈ U then
        (-(G.cut {(a : V)} Aᶜ / α) + β * G.deg a +
          ∑ b : ↥A, if (b : V) ∈ U then 0 else
            (if Sum.inl b ∈ S then -(G.w b a / α) else G.w a b)) else 0) =
      -(G.cut U (backboneOf A S)ᶜ / α) + G.cut U (backboneOf A S \ U) + β * G.vol U := by
    rw [hcut1, hcut2, hvol, Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : (a : V) ∈ U
    · simp only [ha, if_true, hsing]
      have hb : ∀ b : ↥A, (if (b : V) ∈ U then 0 else
            (if Sum.inl b ∈ S then -(G.w b a / α) else G.w a b)) =
          -((if Sum.inl b ∈ S then G.w a b else 0) / α) +
            (if Sum.inl b ∈ S then 0 else if (b : V) ∈ U then 0 else G.w a b) := by
        intro b
        by_cases hbU : (b : V) ∈ U
        · simp [hbU, hUS b hbU]
        · by_cases hbS : Sum.inl b ∈ S
          · simp [hbU, hbS, G.symm b a]
          · simp [hbU, hbS]
      simp only [hb, Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_div]
      simp only [Finset.sum_neg_distrib, div_eq_mul_inv]
      rw [← Finset.sum_mul]
      ring
    · simp [ha]
  have hfinal : 0 ≤ -(G.cut U (backboneOf A S)ᶜ / α) + G.cut U (backboneOf A S \ U) +
      β * G.vol U := by
    have h := h4
    rw [h3, h5, key] at h
    exact h
  have : G.cut U (backboneOf A S)ᶜ / α ≤ G.cut U (backboneOf A S \ U) + β * G.vol U := by
    linarith
  rw [div_le_iff₀ hα] at this
  linarith
