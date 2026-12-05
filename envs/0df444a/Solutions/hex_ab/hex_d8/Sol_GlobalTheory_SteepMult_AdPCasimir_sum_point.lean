-- Prove2me | solution 1 for GlobalTheory.SteepMult.AdPCasimir.sum_point
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:28:17.39162+00:00
-- url     : https://prove2.me/submissions/024646e3-8c2d-4d23-9e1a-aa138198246c

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_5b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointBlockOrthogonality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.AdPCasimir
variable {R S : ℕ}
theorem solution (p q : Ix R S × Ix R S) (c d : ℂ) :
    ∑ y : NC R S, (if y.1 = p then c else 0) * (if y.1 = q then d else 0)
      = if ¬ sameBlock p.1 p.2 ∧ p = q then c * d else 0 := by
  by_cases hp : sameBlock p.1 p.2
  · rw [if_neg (by simp [hp])]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [if_neg, zero_mul]
    rintro rfl
    exact y.2 hp
  · rw [Finset.sum_eq_single (⟨p, hp⟩ : NC R S)]
    · by_cases h : p = q <;> simp [h, hp]
      subst h
      simp [hp]
    · intro y _ hy
      rw [if_neg, zero_mul]
      intro h
      exact hy (Subtype.ext h)
    · simp
