-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.greedy_deficit_residual_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T04:22:09.295039+00:00
-- url     : https://prove2.me/submissions/12d937e8-51dc-4c46-88d0-e4a036b90e6e

import Theorems.hex_9c.hex_9d.Thm_StudentTeacher976_Adaptivity_deficit_affine_iteration_bound
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.SDiff
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith

set_option autoImplicit false

section

set_option autoImplicit false

namespace StudentTeacher976.Adaptivity.DeficitGreedyCover

/-- Deficit-sensitive source greedy cover, with arbitrary legal cover actions. -/

theorem cover {α β : Type*} [DecidableEq α]
    (U : Finset α) (n k d b : ℕ) (hk : 0 < k) (hd : 0<d) (hdk : d≤k) (hU : U.card ≤ 2 ^ n)
    (G : β → α → Prop) [∀ a, DecidablePred (G a)] (legal : β → Prop)
    (hprogress : ∀ V ⊆ U, b < V.card → ∃ a : β, legal a ∧
      k * (V \ V.filter (G a)).card ≤ (k - d) * V.card + d*b) :
    ∃ A : List β, ∃ R : Finset α,
      A.length ≤ ((k-d)/d+1)*(n+1) ∧
      (∀ a ∈ A, legal a) ∧ R ⊆ U ∧ R.card ≤ b ∧
      ∀ x ∈ U, x ∈ R ∨ ∃ a ∈ A, G a x := by
  classical
  let Dense := fun V : Finset α => ∃ a : β, legal a ∧
    k * (V \ V.filter (G a)).card ≤ (k - d) * V.card + d*b
  let next := fun z : List β × Finset α =>
    if h : Dense z.2 then
      (h.choose :: z.1, z.2 \ z.2.filter (G h.choose)) else z
  let state := fun t : ℕ => next^[t] ([], U)
  have hsucc (t : ℕ) : state (t + 1) = next (state t) := by
    simp only [state, Function.iterate_succ_apply']
  have hinv : ∀ t : ℕ,
      (state t).1.length ≤ t ∧
      (∀ a ∈ (state t).1, legal a) ∧ (state t).2 ⊆ U ∧
      ∀ x ∈ U, x ∈ (state t).2 ∨ ∃ a ∈ (state t).1, G a x := by
    intro t
    induction t with
    | zero =>
      exact ⟨by simp [state], by simp [state], Finset.Subset.refl _,
        fun x hx => Or.inl hx⟩
    | succ t ih =>
      obtain ⟨hlen, hlegal, hsub, hcover⟩ := ih
      rw [hsucc]
      dsimp only [next]
      split_ifs with h
      · refine ⟨by simp; omega, ?_, Finset.sdiff_subset.trans hsub, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact h.choose_spec.1
          · exact hlegal a ha
        · intro x hx
          rcases hcover x hx with hxR | ⟨a, ha, hG⟩
          · by_cases hC : x ∈ (state t).2.filter (G h.choose)
            · exact Or.inr ⟨_, List.mem_cons_self, (Finset.mem_filter.mp hC).2⟩
            · exact Or.inl (Finset.mem_sdiff.mpr ⟨hxR, hC⟩)
          · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, hG⟩
      · exact ⟨by omega, hlegal, hsub, hcover⟩
  have hstep (t : ℕ) : k * (state (t + 1)).2.card ≤
      (k - d) * (state t).2.card + d*b := by
    rw [hsucc]
    dsimp only [next]
    split_ifs with h
    · exact h.choose_spec.2
    · have hsmall : (state t).2.card ≤ b := by
        by_contra hn
        exact h (hprogress _ (hinv t).2.2.1 (by omega))
      have hkm : k-d+d=k := Nat.sub_add_cancel hdk
      have hm := Nat.mul_le_mul_left d hsmall
      nlinarith
  have hsmall : (state (((k-d)/d+1)*(n+1))).2.card ≤ b :=
    StudentTeacher976.Adaptivity.deficit_affine_iteration_bound n k d b hk hd hdk
      (fun t => (state t).2.card) (by simpa [state] using hU) hstep
  obtain ⟨hlen, hlegal, hsub, hcover⟩ := hinv (((k-d)/d+1)*(n+1))
  exact ⟨_, _, hlen, hlegal, hsub, hsmall, hcover⟩

end StudentTeacher976.Adaptivity.DeficitGreedyCover
end

section
theorem solution {α β : Type*} [DecidableEq α]
    (U : Finset α) (n k d b : ℕ) (hk : 0 < k) (hd : 0<d) (hdk : d≤k) (hU : U.card ≤ 2 ^ n)
    (G : β → α → Prop) [∀ a, DecidablePred (G a)] (legal : β → Prop)
    (hprogress : ∀ V ⊆ U, b < V.card → ∃ a : β, legal a ∧
      k * (V \ V.filter (G a)).card ≤ (k - d) * V.card + d*b) :
    ∃ A : List β, ∃ R : Finset α,
      A.length ≤ ((k-d)/d+1)*(n+1) ∧
      (∀ a ∈ A, legal a) ∧ R ⊆ U ∧ R.card ≤ b ∧
      ∀ x ∈ U, x ∈ R ∨ ∃ a ∈ A, G a x := StudentTeacher976.Adaptivity.DeficitGreedyCover.cover U n k d b hk hd hdk hU G legal hprogress
end
