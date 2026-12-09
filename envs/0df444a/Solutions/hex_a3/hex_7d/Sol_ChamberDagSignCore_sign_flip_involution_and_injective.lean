-- Prove2me | solution 1 for ChamberDagSignCore.sign_flip_involution_and_injective
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:52:14.357708+00:00
-- url     : https://prove2.me/submissions/daedad7f-aefc-40e4-ac33-5c71ae9f55fa

import Definitions.hex_59.hex_a2.Def_ChamberDagSignCore_96DTVT

open ChamberDagSignCore

theorem solution {m : Nat} (s : Fin m → Int)
    (hnz : ∀ i : Fin m, s i ≠ 0) :
    (∀ M i, flipSigns (flipSigns s M) M i = s i) ∧
    (∀ M, (∃ i, M i = true) → flipSigns s M ≠ s) ∧
    (∀ M1 M2, flipSigns s M1 = flipSigns s M2 → M1 = M2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M i
    unfold flipSigns
    cases M i <;> simp
  · intro M ⟨i, hi⟩ heq
    have hval := congrArg (fun f => f i) heq
    unfold flipSigns at hval
    rw [hi] at hval
    simp at hval
    have := hnz i
    omega
  · intro M1 M2 heq
    funext i
    have hval := congrArg (fun f => f i) heq
    unfold flipSigns at hval
    have hni := hnz i
    cases h1 : M1 i <;> cases h2 : M2 i <;> simp [h1, h2] at hval ⊢
    · omega
    · omega
