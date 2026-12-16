-- Prove2me | solution 1 for Liu2026.diag_finrank
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:34:22.181429+00:00
-- url     : https://prove2.me/submissions/6fef339d-e211-47de-a9e8-acb02dd1d07d

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
set_option autoImplicit false
set_option autoImplicit false
namespace Liu2026
open Matrix
open scoped ComplexOrder

theorem diag_finrank_arch (n : ℕ) : Module.finrank ℂ (diagAlg n) = n := by
  let e : diagAlg n ≃ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun X i => (X : Matrix (Fin n) (Fin n) ℂ) i i
      map_add' := by intro X Y; rfl
      map_smul' := by intro c X; rfl
      invFun := fun v => ⟨Matrix.diagonal v, by
        intro a b hab; exact Matrix.diagonal_apply_ne v hab⟩
      left_inv := by
        intro X
        apply Subtype.ext
        ext a b
        by_cases h : a = b
        · subst h; simp
        · simp [Matrix.diagonal_apply_ne _ h, X.2 a b h]
      right_inv := by intro v; funext i; simp }
  rw [e.finrank_eq, Module.finrank_fin_fun]

end Liu2026

open Matrix

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Liu2026 in
theorem solution (n : ℕ) : Module.finrank ℂ (diagAlg n) = n := by
  apply Liu2026.diag_finrank_arch <;> assumption
