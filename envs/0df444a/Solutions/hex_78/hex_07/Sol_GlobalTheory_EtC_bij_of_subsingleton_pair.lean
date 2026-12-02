-- Prove2me | solution 1 for GlobalTheory.EtC.bij_of_subsingleton_pair
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:52:53.960565+00:00
-- url     : https://prove2.me/submissions/88c6824b-89c9-4e40-b693-ba3a08575ac0

import Mathlib.Logic.Function.Basic
set_option autoImplicit false

theorem solution {A B : Type*} [Subsingleton A] [Subsingleton B]
    (_b₀ : B) (a₀ : A) (φ : A → B) : Function.Bijective φ := by
  constructor
  · intro a b _
    exact Subsingleton.elim a b
  · intro b
    exact ⟨a₀, Subsingleton.elim (φ a₀) b⟩
