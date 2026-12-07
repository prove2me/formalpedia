-- Prove2me | solution 2 for GlobalTheory.ConjugateAlgebraLemmas.conjAlg_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:09:43.069194+00:00
-- url     : https://prove2.me/submissions/be1cc6d9-c039-43e8-a052-6821536b697c

import Mathlib
import Definitions.hex_96.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjAlgApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConjugateAlgebraLemmas
open Matrix
theorem solution {K : Type} [Field K] {n : ℕ} (g : GL (Fin n) K) (M : Matrix (Fin n) (Fin n) K) :
    conjAlg g M = ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * M * (g : Matrix (Fin n) (Fin n) K) := by 
  rfl
