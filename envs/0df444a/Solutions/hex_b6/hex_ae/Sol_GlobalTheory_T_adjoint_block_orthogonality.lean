-- Prove2me | solution 1 for GlobalTheory.T.adjoint_block_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:43:17.007765+00:00
-- url     : https://prove2.me/submissions/331234e7-8fa9-496d-82a0-49d9e430fa37

import Mathlib
import Definitions.hex_5b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointBlockOrthogonality
import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_4e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointBlockOrthogonalityStatement
import Theorems.hex_ce.hex_c2.Thm_GlobalTheory_SteepMult_AdPCasimir_sum_adP_mul_adP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000
theorem solution : ∀ (R S : ℕ) (z w : NC R S), ∑ a : Ix R S, ∑ b : Ix R S, (if sameBlock a b then ∑ y : NC R S, (starRingEnd ℂ) (adP (Eab b a) y z) * adP (Eab b a) y w else 0) = if z = w then ((R + S : ℕ) : ℂ) else 0 := by
  first | exact @GlobalTheory.SteepMult.AdPCasimir.sum_adP_mul_adP | exact GlobalTheory.SteepMult.AdPCasimir.sum_adP_mul_adP | (intros; apply GlobalTheory.SteepMult.AdPCasimir.sum_adP_mul_adP <;> assumption)
