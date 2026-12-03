-- Prove2me | solution 1 for LL_CritZeroGrid1201.primitive_mod13_values
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-03T00:45:23.325865+00:00
-- url     : https://prove2.me/submissions/50335443-5f98-471e-9b08-fa5dd48e68e4

import Mathlib

open Complex

theorem solution (χ : DirichletCharacter ℂ 13) (hχ : χ.IsPrimitive) :
    ∃ m : ℕ, 0 < m ∧ m < 12 ∧ ∀ j : ℕ,
      χ ((2 : ZMod 13) ^ j) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 12) ^ (m * j) := by
  letI : Fact (1 < (13 : ℕ)) := ⟨by decide⟩
  have hpow : χ (2 : ZMod 13) ^ 12 = 1 := by
    rw [← map_pow, show (2 : ZMod 13) ^ 12 = 1 by decide, map_one]
  have hne : χ (2 : ZMod 13) ≠ 1 := by
    intro htwo
    have hgen (a : Fin 13) (ha : a.val ≠ 0) :
        ∃ j : Fin 12, (2 : ZMod 13) ^ j.val = (a.val : ZMod 13) := by
      fin_cases a <;> first | exact (ha rfl).elim | decide
    have hall : χ = 1 := by
      apply MulChar.ext
      intro a
      have ha : (a.val : ZMod 13).val ≠ 0 := by
        intro h
        apply Units.ne_zero a
        simpa [h] using (ZMod.natCast_zmod_val a.val).symm
      obtain ⟨j, hj⟩ := hgen ⟨a.val.val, ZMod.val_lt a.val⟩ ha
      change (2 : ZMod 13) ^ j.val = (a.val.val : ZMod 13) at hj
      rw [ZMod.natCast_zmod_val] at hj
      rw [MulChar.one_apply_coe, ← hj, map_pow, htwo, one_pow]
    rw [hall, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hχ
    omega
  have hz := Complex.isPrimitiveRoot_exp 12 (by decide)
  obtain ⟨m, hm, he⟩ := hz.eq_pow_of_pow_eq_one hpow
  refine ⟨m, ?_, hm, fun j => ?_⟩
  · by_contra h
    have hm0 : m = 0 := by omega
    exact hne (by simpa [hm0] using he.symm)
  · rw [map_pow, ← he, pow_mul]
    simp only [Nat.cast_ofNat]
