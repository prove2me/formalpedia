-- Prove2me | solution 1 for GlobalTheory.SteepMult.TLie.sum_NC
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:14:31.660176+00:00
-- url     : https://prove2.me/submissions/a08b0e67-9ab9-45fc-93b9-0535e2b98629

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
theorem solution (f : Ix R S × Ix R S → ℂ) (hf : ∀ p, sameBlock p.1 p.2 → f p = 0) :
    ∑ x : NC R S, f x.1 = ∑ p, f p := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : Ix R S × Ix R S => ¬ sameBlock p.1 p.2)
    (fun p => by rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)) f]
  exact Finset.sum_filter_of_ne fun p _ hp hs => hp (hf p hs)
