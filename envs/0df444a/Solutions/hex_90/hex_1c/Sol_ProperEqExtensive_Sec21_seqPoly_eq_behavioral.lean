-- Prove2me | solution 1 for ProperEqExtensive.Sec21.seqPoly_eq_behavioral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:37:57.787455+00:00
-- url     : https://prove2.me/submissions/380b9e07-c7ad-48c5-b2cf-a679ffb68201

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive Classical

lemma anc_depth (T : TFDP) {a b : Fin T.m} (h : T.Anc a b) : T.depth a ≤ T.depth b := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih =>
    obtain ⟨j, hd, rfl⟩ := h
    exact ih.trans (T.depth_lt _ j hd).le

lemma anc_step (T : TFDP) {a b : Fin T.m} {j : Fin T.k}
    (hd : T.dec b = some j) (h : T.Anc a b) : a = b ∨ T.Anc a (T.parent j) := by
  rcases Relation.ReflTransGen.cases_tail h with he | ⟨c, hc, k, hk, rfl⟩
  · exact .inl he.symm
  · obtain rfl := Option.some.inj (hd.symm.trans hk)
    exact .inr hc

lemma anc_root (T : TFDP) {a : Fin T.m} (h : T.Anc a T.root) : a = T.root := by
  rcases Relation.ReflTransGen.cases_tail h with he | ⟨c, _, k, hk, _⟩
  · exact he.symm
  · rw [(T.dec_eq_none_iff _).2 rfl] at hk; cases hk

/-- the strict ancestors (non-root) of `σ`, including `σ` itself unless it is the root -/
noncomputable def ancSet (T : TFDP) (σ : Fin T.m) : Finset (Fin T.m) :=
  Finset.univ.filter (fun τ => τ ≠ T.root ∧ T.Anc τ σ)

lemma ancSet_root (T : TFDP) : ancSet T T.root = ∅ := by
  ext τ; simp only [ancSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, not_and]
  intro h1 h2; exact h1 (anc_root T h2)

lemma ancSet_step (T : TFDP) {a : Fin T.m} {j : Fin T.k} (hd : T.dec a = some j) :
    ancSet T a = insert a (ancSet T (T.parent j)) ∧ a ∉ ancSet T (T.parent j) := by
  have ha : a ≠ T.root := fun e => by rw [(T.dec_eq_none_iff a).2 e] at hd; cases hd
  constructor
  · ext τ
    simp only [ancSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      rcases anc_step T hd h2 with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨h1, h⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨ha, Relation.ReflTransGen.refl⟩
      · exact ⟨h1, Relation.ReflTransGen.tail h2 ⟨j, hd, rfl⟩⟩
  · simp only [ancSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro _ h
    have := anc_depth T h
    have := T.depth_lt a j hd
    omega

lemma prod_step (T : TFDP) (β : Fin T.m → ℝ) {a : Fin T.m} {j : Fin T.k} (hd : T.dec a = some j) :
    ∏ τ ∈ ancSet T a, β τ = β a * ∏ τ ∈ ancSet T (T.parent j), β τ := by
  obtain ⟨e, hn⟩ := ancSet_step T hd
  rw [e, Finset.prod_insert hn]

lemma mem_acts {T : TFDP} {a : Fin T.m} {j : Fin T.k} : a ∈ T.acts j ↔ T.dec a = some j := by
  simp [TFDP.acts]

theorem seqPoly_eq_behavioral' (T : TFDP) :
    T.seqPoly = {x | ∃ β : Fin T.m → ℝ, (∀ σ, 0 ≤ β σ) ∧ (∀ j, ∑ a ∈ T.acts j, β a = 1) ∧
      ∀ σ, x σ = ∏ τ ∈ Finset.univ.filter (fun τ => τ ≠ T.root ∧ T.Anc τ σ), β τ} := by
  ext x
  simp only [Set.mem_setOf_eq]
  change _ ↔ ∃ β : Fin T.m → ℝ, (∀ σ, 0 ≤ β σ) ∧ (∀ j, ∑ a ∈ T.acts j, β a = 1) ∧
      ∀ σ, x σ = ∏ τ ∈ ancSet T σ, β τ
  constructor
  · intro hx
    obtain ⟨hroot, hflow, hnn⟩ := hx
    let β : Fin T.m → ℝ := fun σ =>
      match T.dec σ with
      | some j => if 0 < x (T.parent j) then x σ / x (T.parent j) else 1 / (T.acts j).card
      | none => 1
    have hcard : ∀ j, (0 : ℝ) < (T.acts j).card := fun j => by
      obtain ⟨σ, hσ⟩ := T.actions_nonempty j
      exact_mod_cast Finset.card_pos.2 ⟨σ, mem_acts.2 hσ⟩
    have hβ : ∀ j, ∀ a ∈ T.acts j, β a =
        if 0 < x (T.parent j) then x a / x (T.parent j) else 1 / (T.acts j).card := by
      intro j a ha
      simp only [β, mem_acts.1 ha]
    refine ⟨β, fun σ => ?_, fun j => ?_, fun σ => ?_⟩
    · simp only [β]
      split
      · split_ifs with h
        · exact div_nonneg (hnn _) h.le
        · rename_i j _; exact (div_pos one_pos (hcard j)).le
      · exact zero_le_one
    · rw [Finset.sum_congr rfl (hβ j)]
      split_ifs with h
      · rw [← Finset.sum_div, ← hflow j, div_self h.ne']
      · rw [Finset.sum_const, nsmul_eq_mul]; field_simp [(hcard j).ne']
    · induction σ using (measure T.depth).wf.induction with
      | h σ ih =>
      cases hd : T.dec σ with
      | none =>
        have := (T.dec_eq_none_iff σ).1 hd
        subst this; rw [ancSet_root, Finset.prod_empty, hroot]
      | some j =>
        rw [prod_step T β hd, ← ih (T.parent j) (T.depth_lt σ j hd), hβ j σ (mem_acts.2 hd)]
        split_ifs with h
        · field_simp
        · have h0 : x (T.parent j) = 0 := le_antisymm (not_lt.1 h) (hnn _)
          rw [h0, mul_zero]
          have hs : ∑ a ∈ T.acts j, x a = 0 := by rw [← hflow j, h0]
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hnn a)).1 hs σ (mem_acts.2 hd)
  · rintro ⟨β, hnn, hsum, hx⟩
    refine ⟨by rw [hx, ancSet_root, Finset.prod_empty], fun j => ?_, fun σ => ?_⟩
    · have : ∀ a ∈ T.acts j, x a = β a * x (T.parent j) := fun a ha => by
        rw [hx, hx, prod_step T β (mem_acts.1 ha)]
      rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hsum j, one_mul]
    · rw [hx]; exact Finset.prod_nonneg fun τ _ => hnn τ

end ProperEqExtensive.Sec21

open ProperEqExtensive Classical in
theorem solution (T : TFDP) :
    T.seqPoly = {x | ∃ β : Fin T.m → ℝ, (∀ σ, 0 ≤ β σ) ∧ (∀ j, ∑ a ∈ T.acts j, β a = 1) ∧
      ∀ σ, x σ = ∏ τ ∈ Finset.univ.filter (fun τ => τ ≠ T.root ∧ T.Anc τ σ), β τ} :=
  ProperEqExtensive.Sec21.seqPoly_eq_behavioral' T
