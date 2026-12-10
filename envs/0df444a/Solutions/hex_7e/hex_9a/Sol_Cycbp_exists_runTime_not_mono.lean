-- Prove2me | solution 1 for Cycbp.exists_runTime_not_mono
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:56:26.913168+00:00
-- url     : https://prove2.me/submissions/9495c3e0-7cbb-4dcb-bbbb-5df6b573a78f

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

open Cycbp SimpleGraph

theorem solution :
    ∃ G G' : SimpleGraph (Fin 4), G ≤ G' ∧ runTime 3 G' < runTime 3 G := by
  have key : ∀ {V : Type} (H : SimpleGraph V) (x y : V),
      HasKPath H 3 x y ↔ ∃ z, H.Adj x z ∧ H.Adj z y ∧ x ≠ y := by
    intro V H x y
    constructor
    · rintro ⟨p, hp, hl⟩
      cases p with
      | nil => simp at hl
      | cons h1 q =>
        cases q with
        | nil => simp at hl
        | cons h2 r =>
          cases r with
          | nil =>
            refine ⟨_, h1, h2, ?_⟩
            intro hxy; subst hxy
            simp at hp
          | cons _ _ => simp at hl
    · rintro ⟨z, h1, h2, hxy⟩
      refine ⟨Walk.cons h1 (Walk.cons h2 Walk.nil), ?_, rfl⟩
      have hzy := H.ne_of_adj h2
      have hxz := H.ne_of_adj h1
      simp [Walk.cons_isPath_iff, *]
  let G' : SimpleGraph (Fin 4) :=
    { Adj := fun a b => a ≠ b ∧ a.val < 3 ∧ b.val < 3
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun a b => (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2))
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  have hstepG' : step 3 G' = G' := by
    ext x y
    show (G'.Adj x y ∨ (x ≠ y ∧ HasKPath G' 3 x y)) ↔ G'.Adj x y
    rw [key]
    have : ∀ x y : Fin 4, ((x ≠ y ∧ x.val < 3 ∧ y.val < 3) ∨
        (x ≠ y ∧ ∃ z : Fin 4, (x ≠ z ∧ x.val < 3 ∧ z.val < 3) ∧ (z ≠ y ∧ z.val < 3 ∧ y.val < 3) ∧ x ≠ y))
        ↔ (x ≠ y ∧ x.val < 3 ∧ y.val < 3) := by decide
    exact this x y
  have hstepG : step 3 G = G' := by
    ext x y
    show (G.Adj x y ∨ (x ≠ y ∧ HasKPath G 3 x y)) ↔ G'.Adj x y
    rw [key]
    have : ∀ x y : Fin 4, (((x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (y = 0 ∧ (x = 1 ∨ x = 2))) ∨
        (x ≠ y ∧ ∃ z : Fin 4, ((x = 0 ∧ (z = 1 ∨ z = 2)) ∨ (z = 0 ∧ (x = 1 ∨ x = 2))) ∧
          ((z = 0 ∧ (y = 1 ∨ y = 2)) ∨ (y = 0 ∧ (z = 1 ∨ z = 2))) ∧ x ≠ y))
        ↔ (x ≠ y ∧ x.val < 3 ∧ y.val < 3) := by decide
    exact this x y
  have hle : G ≤ G' := by
    intro x y h
    have : ∀ x y : Fin 4, ((x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (y = 0 ∧ (x = 1 ∨ x = 2))) →
        (x ≠ y ∧ x.val < 3 ∧ y.val < 3) := by decide
    exact this x y h
  have p1 : ∀ n, proc 3 G' n = G' := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show (step 3)^[n+1] G' = G'
      rw [Function.iterate_succ_apply', ← (show proc 3 G' n = (step 3)^[n] G' from rfl), ih, hstepG']
  have r0 : runTime 3 G' = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact Nat.sInf_le (by simp [p1])
  have hG0 : proc 3 G 0 ≠ proc 3 G 1 := by
    intro h
    have h' : G = G' := by
      have e1 : proc 3 G 0 = G := rfl
      have e2 : proc 3 G 1 = step 3 G := rfl
      rw [e1, e2, hstepG] at h
      exact h
    have := congrArg (fun H : SimpleGraph (Fin 4) => H.Adj 1 2) h'
    simp [G, G'] at this
  have hG1 : proc 3 G 1 = proc 3 G 2 := by
    have e2 : proc 3 G 2 = step 3 (step 3 G) := rfl
    have e1 : proc 3 G 1 = step 3 G := rfl
    rw [e2, e1, hstepG, hstepG']
  refine ⟨G, G', hle, ?_⟩
  rw [r0]
  have hmem : (1:ℕ) ∈ {i | proc 3 G i = proc 3 G (i + 1)} := hG1
  have := Nat.sInf_mem ⟨1, hmem⟩
  show 0 < sInf {i | proc 3 G i = proc 3 G (i + 1)}
  rcases Nat.eq_zero_or_pos (sInf {i | proc 3 G i = proc 3 G (i + 1)}) with h0 | h0
  · rw [h0] at this; exact absurd this hG0
  · exact h0
