-- Prove2me | solution 2 for BookProof.ChapterContinuityUnitary.bornRecover_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:47:08.990516+00:00
-- url     : https://prove2.me/submissions/f32d31cb-16fa-43f9-8548-eef2743b4fa2

-- Generated from ChapterContinuityUnitary.lean — theorem BookProof.ChapterContinuityUnitary.bornRecover_empty
import Mathlib
import Definitions.hex_f3.hex_65.Def_ChapterContinuityUnitary
open BookProof.ChapterContinuityUnitary

variable {N : ℕ} [NeZero N]


open scoped BigOperators Matrix TensorProduct
theorem solution (v : ZMod N → ℝ) (t : ℝ) (psi : ZMod N → ℂ) :
    bornRecover v t psi ∅ = 0 := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
