-- Prove2me | solution 1 for ClusterDecomp.eq_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:38:20.712845+00:00
-- url     : https://prove2.me/submissions/13ac87c5-e476-421b-94a8-fdf96cfaa2cd

import Mathlib
import Definitions.hex_6c.hex_e2.Def_ClusterDecomp_Alg1Run

open Finset
open scoped ENNReal

namespace ClusterDecomp

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma sum_backbone (A : Finset V) (S : Finset (↥A ⊕ Bool)) (F : V → ℝ) :
    ∑ v ∈ backboneOf A S, F v = ∑ a : ↥A, if Sum.inl a ∈ S then 0 else F a := by
  unfold backboneOf
  rw [Finset.sum_map, Finset.sum_filter, ← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp_all

lemma sum_compl_backbone (A : Finset V) (S : Finset (↥A ⊕ Bool)) (F : V → ℝ) :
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
  rw [sum_backbone] at hB
  linarith

lemma sum_diff_backbone (A : Finset V) (S : Finset (↥A ⊕ Bool)) (F : V → ℝ) :
    ∑ v ∈ A \ backboneOf A S, F v = ∑ a : ↥A, if Sum.inl a ∈ S then F a else 0 := by
  have hsub : backboneOf A S ⊆ A := by
    intro v hv
    unfold backboneOf at hv
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype] at hv
    obtain ⟨a, _, rfl⟩ := hv
    exact a.2
  have h := Finset.sum_sdiff hsub (f := F)
  have hA : ∑ v ∈ A, F v = ∑ a : ↥A, F a := by
    rw [← Finset.sum_coe_sort]
  have hsplit : ∑ a : ↥A, F a =
      (∑ a : ↥A, if Sum.inl a ∈ S then 0 else F a) + ∑ a : ↥A, if Sum.inl a ∈ S then F a else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [sum_backbone] at h
  linarith

end ClusterDecomp

open ClusterDecomp in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : WGraph V) (A : Finset V) (β : ℝ)
    (S : Finset (↥A ⊕ Bool)) (hs : srcA A ∈ S) (ht : snkA A ∉ S) :
    cutCap (HAcap G A β) S Sᶜ =
      G.cut (backboneOf A S) (backboneOf A S)ᶜ + β * G.vol (A \ backboneOf A S) := by
  have hL : cutCap (HAcap G A β) S Sᶜ =
      ∑ x, ∑ y, if x ∈ S then (if y ∈ S then 0 else HAcap G A β x y) else 0 := by
    unfold cutCap
    simp [Finset.sum_ite, Finset.filter_not, Finset.compl_eq_univ_sdiff]
  rw [hL, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, HAcap]
  simp [hs, ht]
  have hcut : G.cut (backboneOf A S) (backboneOf A S)ᶜ = ∑ a : ↥A, if Sum.inl a ∈ S then 0 else
      ((∑ v ∈ Aᶜ, G.w a v) + ∑ b : ↥A, if Sum.inl b ∈ S then G.w a b else 0) := by
    unfold WGraph.cut cutCap
    rw [sum_backbone]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_compl_backbone]
  have hvol : G.vol (A \ backboneOf A S) = ∑ a : ↥A, if Sum.inl a ∈ S then G.deg a else 0 := by
    unfold WGraph.vol
    rw [sum_diff_backbone]
  have hsing : ∀ x : V, G.cut {x} Aᶜ = ∑ v ∈ Aᶜ, G.w x v := by
    intro x
    unfold WGraph.cut cutCap
    rw [Finset.sum_singleton]
  have hcomm : (∑ a : ↥A, if Sum.inl a ∈ S then
        (∑ b : ↥A, if Sum.inl b ∈ S then 0 else G.w a b) else 0) =
      ∑ a : ↥A, if Sum.inl a ∈ S then 0 else ∑ b : ↥A, if Sum.inl b ∈ S then G.w a b else 0 := by
    have e1 : (∑ a : ↥A, if Sum.inl a ∈ S then
        (∑ b : ↥A, if Sum.inl b ∈ S then 0 else G.w a b) else 0) =
        ∑ a : ↥A, ∑ b : ↥A, if Sum.inl a ∈ S ∧ Sum.inl b ∉ S then G.w a b else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : Sum.inl a ∈ S
      · simp only [h, if_true, true_and]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> simp_all
      · simp [h]
    have e2 : (∑ a : ↥A, if Sum.inl a ∈ S then 0 else
        ∑ b : ↥A, if Sum.inl b ∈ S then G.w a b else 0) =
        ∑ a : ↥A, ∑ b : ↥A, if Sum.inl b ∈ S ∧ Sum.inl a ∉ S then G.w b a else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : Sum.inl a ∈ S
      · simp [h]
      · simp only [h, if_false, not_false_eq_true, and_true]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [G.symm]
    rw [e1, e2, Finset.sum_comm]
  rw [hcut, hvol]
  simp only [hsing, ← Finset.univ_eq_attach]
  have hX : (∑ a : ↥A, if Sum.inl a ∈ S then 0 else
      ((∑ v ∈ Aᶜ, G.w a v) + ∑ b : ↥A, if Sum.inl b ∈ S then G.w a b else 0)) =
      (∑ a : ↥A, if Sum.inl a ∈ S then 0 else ∑ v ∈ Aᶜ, G.w a v) +
        ∑ a : ↥A, if Sum.inl a ∈ S then 0 else ∑ b : ↥A, if Sum.inl b ∈ S then G.w a b else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  have hZ : (∑ a : ↥A, ((if Sum.inl a ∈ S then
        (∑ b : ↥A, if Sum.inl b ∈ S then 0 else G.w a b) else 0) +
        if Sum.inl a ∈ S then β * G.deg a else 0)) =
      (∑ a : ↥A, if Sum.inl a ∈ S then
        (∑ b : ↥A, if Sum.inl b ∈ S then 0 else G.w a b) else 0) +
        ∑ a : ↥A, if Sum.inl a ∈ S then β * G.deg a else 0 := Finset.sum_add_distrib
  have hM : β * (∑ a : ↥A, if Sum.inl a ∈ S then G.deg a else 0) =
      ∑ a : ↥A, if Sum.inl a ∈ S then β * G.deg a else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [hX, hZ, hM, hcomm]
  ring
