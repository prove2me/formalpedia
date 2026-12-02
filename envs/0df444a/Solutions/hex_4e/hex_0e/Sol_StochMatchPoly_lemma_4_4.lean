-- Prove2me | solution 1 for StochMatchPoly.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:13:50.527159+00:00
-- url     : https://prove2.me/submissions/e8f90cb1-a2eb-4125-93d8-538d61b083b0

import Mathlib
import Definitions.hex_c6.hex_f8.Def_StochMatchPoly_load

section
open Classical

namespace StochMatchPoly

namespace Dev.L44

variable {V : Type*} [Fintype V]

theorem den_mk (K : SimpleGraph V) (x : Sym2 V → ℝ) (u v : V) :
    Sym2.lift ⟨fun u v => max 1 (max (load K x u) (load K x v)),
      fun u v => by simp only [max_comm (load K x u)]⟩ s(u, v)
      = max 1 (max (load K x u) (load K x v)) := by
  simp [Sym2.lift_mk]

theorem load_nonneg (K : SimpleGraph V) (x : Sym2 V → ℝ) (hx : ∀ e ∈ K.edgeFinset, 0 ≤ x e)
    (v : V) : 0 ≤ load K x v :=
  Finset.sum_nonneg fun e he => hx e (Finset.mem_filter.mp he).1

end Dev.L44

open Dev.L44 in
theorem chk_lemma_4_4 {V : Type*} [Fintype V] (K : SimpleGraph V) (x : Sym2 V → ℝ)
    (hx : ∀ e ∈ K.edgeFinset, 0 ≤ x e) :
    IsFracMatching K (repair K x) ∧
      (∀ e ∈ K.edgeFinset, 0 < repair K x e ↔ 0 < x e) ∧
      total K x - total K (repair K x) ≤ ∑ v, max (load K x v - 1) 0 ∧
      ∀ u v, K.Adj u v → x s(u, v) = 1 → load K x u = 1 → load K x v = 1 →
        repair K x s(u, v) = 1 := by
  have hL := load_nonneg K x hx
  -- denominator facts
  have hden1 : ∀ e : Sym2 V, 1 ≤ Sym2.lift ⟨fun u v => max 1 (max (load K x u) (load K x v)),
      fun u v => by simp only [max_comm (load K x u)]⟩ e := by
    intro e; induction e using Sym2.ind with
    | h a b => rw [den_mk]; exact le_max_left _ _
  have hdenv : ∀ (e : Sym2 V) (v : V), v ∈ e → max 1 (load K x v) ≤
      Sym2.lift ⟨fun u v => max 1 (max (load K x u) (load K x v)),
      fun u v => by simp only [max_comm (load K x u)]⟩ e := by
    intro e v; induction e using Sym2.ind with
    | h a b =>
      intro hv; rw [den_mk]
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact max_le_max le_rfl (le_max_left _ _)
      · exact max_le_max le_rfl (le_max_right _ _)
  set D : Sym2 V → ℝ := fun e => Sym2.lift ⟨fun u v => max 1 (max (load K x u) (load K x v)),
      fun u v => by simp only [max_comm (load K x u)]⟩ e with hD
  have hrep : ∀ e, repair K x e = x e / D e := fun e => rfl
  have hDpos : ∀ e, 0 < D e := fun e => lt_of_lt_of_le one_pos (hden1 e)
  have hy0 : ∀ e ∈ K.edgeFinset, 0 ≤ repair K x e := fun e he => by
    rw [hrep]; exact div_nonneg (hx e he) (hDpos e).le
  refine ⟨⟨hy0, fun v => ?_⟩, fun e he => ?_, ?_, ?_⟩
  · -- loads
    have h1 : load K (repair K x) v ≤ ∑ e ∈ K.edgeFinset.filter (fun e => v ∈ e),
        x e / max 1 (load K x v) := by
      apply Finset.sum_le_sum
      intro e he
      rw [hrep]
      have := hdenv e v (Finset.mem_filter.mp he).2
      exact div_le_div_of_nonneg_left (hx e (Finset.mem_filter.mp he).1)
        (lt_of_lt_of_le one_pos (le_max_left _ _)) this
    rw [← Finset.sum_div] at h1
    have : (∑ e ∈ K.edgeFinset.filter (fun e => v ∈ e), x e) / max 1 (load K x v) ≤ 1 := by
      rw [div_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))]
      exact le_max_right _ _
    exact h1.trans this
  · rw [hrep]
    constructor
    · intro h; exact (div_pos_iff_of_pos_right (hDpos e)).mp h
    · intro h; exact (div_pos_iff_of_pos_right (hDpos e)).mpr h
  · -- the loss bound
    set c : V → ℝ := fun v => max (load K x v - 1) 0 / max 1 (load K x v) with hc
    have hc0 : ∀ v, 0 ≤ c v := fun v => div_nonneg (le_max_right _ _)
      (lt_of_lt_of_le one_pos (le_max_left _ _)).le
    have hedge : ∀ e ∈ K.edgeFinset, x e - repair K x e ≤
        ∑ v ∈ Finset.univ.filter (fun v => v ∈ e), x e * c v := by
      intro e he
      induction e using Sym2.ind with
      | h a b =>
        have hab : a ≠ b := by
          intro h; subst h; exact (SimpleGraph.not_isDiag_of_mem_edgeSet K
            (SimpleGraph.mem_edgeFinset.mp he)) (by simp)
        have hfil : Finset.univ.filter (fun v => v ∈ s(a, b)) = {a, b} := by
          ext v; simp [Sym2.mem_iff]
        rw [hfil, Finset.sum_pair hab, hrep, hD]
        simp only [den_mk]
        have hxe := hx _ he
        have hla : 0 ≤ load K x a := hL a
        have hlb : 0 ≤ load K x b := hL b
        have ea : max (load K x a - 1) 0 = max 1 (load K x a) - 1 := by
          rcases le_total 1 (load K x a) with h | h
          · rw [max_eq_left (by linarith), max_eq_right h]
          · rw [max_eq_right (by linarith), max_eq_left h]; ring
        have eb : max (load K x b - 1) 0 = max 1 (load K x b) - 1 := by
          rcases le_total 1 (load K x b) with h | h
          · rw [max_eq_left (by linarith), max_eq_right h]
          · rw [max_eq_right (by linarith), max_eq_left h]; ring
        have hm : max 1 (max (load K x a) (load K x b))
            = max (max 1 (load K x a)) (max 1 (load K x b)) := by
          rw [max_max_max_comm]; simp
        simp only [hc, ea, eb, hm]
        have hA : 1 ≤ max 1 (load K x a) := le_max_left _ _
        have hB : 1 ≤ max 1 (load K x b) := le_max_left _ _
        generalize max 1 (load K x a) = A at *
        generalize max 1 (load K x b) = B at *
        have t1 : 0 ≤ x s(a, b) * ((B - 1) / B) := mul_nonneg hxe (div_nonneg (by linarith) (by linarith))
        have t2 : 0 ≤ x s(a, b) * ((A - 1) / A) := mul_nonneg hxe (div_nonneg (by linarith) (by linarith))
        rcases le_total A B with h | h
        · rw [max_eq_right h]
          have : x s(a, b) - x s(a, b) / B = x s(a, b) * ((B - 1) / B) := by
            field_simp
          rw [this]; linarith
        · rw [max_eq_left h]
          have : x s(a, b) - x s(a, b) / A = x s(a, b) * ((A - 1) / A) := by
            field_simp
          rw [this]; linarith
    have hsum : total K x - total K (repair K x) ≤
        ∑ e ∈ K.edgeFinset, ∑ v ∈ Finset.univ.filter (fun v => v ∈ e), x e * c v := by
      unfold total
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum hedge
    refine hsum.trans ?_
    have hswap : ∑ e ∈ K.edgeFinset, ∑ v ∈ Finset.univ.filter (fun v => v ∈ e), x e * c v
        = ∑ v, ∑ e ∈ K.edgeFinset.filter (fun e => v ∈ e), x e * c v := by
      rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun v => K.edgeFinset.filter (fun e => v ∈ e))]
      intro e v; simp [and_comm]
    rw [hswap]
    apply Finset.sum_le_sum
    intro v _
    rw [← Finset.sum_mul]
    change load K x v * c v ≤ _
    simp only [hc]
    rw [mul_div_assoc']
    rw [div_le_iff₀ (lt_of_lt_of_le one_pos (le_max_left (1:ℝ) _))]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) _) (le_max_right _ _)
  · intro u v _ h1 hu hv
    rw [hrep, hD]; simp only [den_mk, h1, hu, hv]; norm_num

end StochMatchPoly
end

theorem solution : type_of% @StochMatchPoly.chk_lemma_4_4 := @StochMatchPoly.chk_lemma_4_4
