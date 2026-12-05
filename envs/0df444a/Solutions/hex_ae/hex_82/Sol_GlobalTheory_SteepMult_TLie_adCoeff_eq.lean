-- Prove2me | solution 1 for GlobalTheory.SteepMult.TLie.adCoeff_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:40:54.08409+00:00
-- url     : https://prove2.me/submissions/630bea7e-0192-442a-9da1-53e4c2b51252

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionIsLieAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.TLie
variable {R S : ℕ}
theorem solution (Z : Mat R S) (y x : NC R S) :
    adP Z y x = (Z * eNC x - eNC x * Z) y.1.1 y.1.2 := by
  obtain ⟨⟨a, b⟩, h⟩ := y
  obtain ⟨⟨c, d⟩, h'⟩ := x
  simp only [adP, eNC, Eab, Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply]
  congr 1
  · rw [Finset.sum_eq_single c]
    · by_cases hbd : b = d
      · simp [hbd]
      · simp [hbd, Ne.symm hbd]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · rw [Finset.sum_eq_single d]
    · by_cases hac : a = c
      · simp [hac]
      · simp [hac, Ne.symm hac]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
