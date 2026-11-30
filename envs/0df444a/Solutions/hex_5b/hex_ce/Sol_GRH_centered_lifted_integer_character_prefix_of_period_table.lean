-- Prove2me | solution 1 for GRH.centered_lifted_integer_character_prefix_of_period_table
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T00:57:20.95974+00:00
-- url     : https://prove2.me/submissions/af1dade2-9fba-48f5-aea7-64d6c125e5f2

import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-- One cyclic integer table certifies every centered prefix of a lifted character. -/
theorem solution (q Q : ℕ) [NeZero q] [NeZero Q] (hQ : q ∣ Q)
    (χ : DirichletCharacter ℤ q) (A : ℕ → ℤ) (hzero : A 0 = -1)
    (hstep : ∀ i : Fin Q, let j := (i.val + 1) % Q
      A j = A i.val + if j.Coprime Q then χ (j : ZMod q) else 0)
    (n : ℕ) :
    (∑ k ∈ Finset.range n, DirichletCharacter.changeLevel hQ
      (χ.ringHomComp (Int.castRingHom ℂ)) ((k + 1 : ℕ) : ZMod Q)) - 1 =
      (A (n % Q) : ℂ) := by
  let ψ := χ.ringHomComp (Int.castRingHom ℂ)
  have eval (r : ℕ) : DirichletCharacter.changeLevel hQ ψ (r : ZMod Q) =
      ((if r.Coprime Q then χ (r : ZMod q) else 0 : ℤ) : ℂ) := by
    by_cases hu : r.Coprime Q
    · have cast := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hQ (ZMod.unitOfCoprime r hu)
      simp only [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hQ] at cast
      rw [if_pos hu, cast]
      rfl
    · rw [if_neg hu, Int.cast_zero]
      exact MulChar.map_nonunit _ (fun h => hu ((ZMod.isUnit_iff_coprime _ _).1 h))
  induction n with
  | zero => simp [hzero]
  | succ n ih =>
    have step := hstep ⟨n % Q, Nat.mod_lt _ (NeZero.pos Q)⟩
    dsimp only at step
    simp only [Nat.mod_add_mod] at step
    have value := eval ((n + 1) % Q)
    rw [ZMod.natCast_mod] at value
    rw [Finset.sum_range_succ, add_sub_right_comm, ih, step, Int.cast_add]
    exact congrArg ((A (n % Q) : ℂ) + ·) value
