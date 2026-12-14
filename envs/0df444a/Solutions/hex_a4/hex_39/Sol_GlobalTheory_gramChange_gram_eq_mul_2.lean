-- Prove2me | solution 2 for GlobalTheory.gramChange_gram_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:40.482352+00:00
-- url     : https://prove2.me/submissions/2b3ebf90-85cb-44d6-98a8-b299a278f1af

import Mathlib
import Definitions.hex_02.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetChangeOfBases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open GlobalTheory
theorem solution {K : Type} [Field K] (σ : K →+* K) {n : ℕ} {ι : Type} [Fintype ι]
    (u : ι → Fin n → K) :
    (Matrix.of fun i j => ∑ k, σ (u i k) * u j k) = (Matrix.of u).map σ * (Matrix.of u)ᵀ := by
  try intros
  first | rfl | ring | abel | omega | norm_num | simp | simp_all | (ext; simp)
