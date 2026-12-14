-- Prove2me | solution 1 for QCloneFan.eq_45
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:34:32.856193+00:00
-- url     : https://prove2.me/submissions/66fb590d-8be9-4af8-a886-fb7b8f9f80e6

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

open QCloneFan Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

theorem solution :
    gcnot 2 * (pauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gcnot 2 = pauliX ⊗ₖ pauliX ∧
    gcnot 2 * (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gcnot 2 =
      pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    gcnot 2 * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX) * gcnot 2 =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX ∧
    gcnot 2 * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ) * gcnot 2 = pauliZ ⊗ₖ pauliZ := by
  let c : Fin 2 × Fin 2 → Fin 2 × Fin 2 := fun p => (p.1, p.2 + p.1)
  have hc : Function.Involutive c := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> rfl
  have entry (i j : Fin 2 × Fin 2) : gcnot 2 i j = if i = c j then 1 else 0 := by
    simp only [gcnot, of_apply, Prod.ext_iff, c]
  -- The two matrix products select column c j and row c i, respectively.
  have conjEntry (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i j : Fin 2 × Fin 2) :
      (gcnot 2 * M * gcnot 2) i j = M (c i) (c j) := by
    rw [Matrix.mul_apply]
    simp [entry, mul_ite]
    rw [Matrix.mul_apply]
    simp [entry, ← hc.eq_iff, ite_mul]
  simp [← Matrix.ext_iff, conjEntry, Prod.forall, Fin.forall_fin_two, c,
    pauliX, pauliZ, Matrix.one_apply, show (1 : Fin 2) + 1 = 0 from rfl]
