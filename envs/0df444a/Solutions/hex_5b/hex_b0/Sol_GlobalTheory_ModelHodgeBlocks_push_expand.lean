-- Prove2me | solution 1 for GlobalTheory.ModelHodgeBlocks.push_expand
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T00:29:34.648517+00:00
-- url     : https://prove2.me/submissions/a1252522-3cdd-4a6b-aff7-47fdef0e60c2

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_92.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramPosDefQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory.HodgeLocGeo
open GlobalTheory GlobalTheory.ModelHodgeBlocks
theorem _root_.solution {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℂ) (Y : Matrix (Fin q) (Fin p) ℂ)
    (N : Matrix (Fin q) (Fin q) ℂ) :
    (1 - X * Y) * (1 + X * N * Y) = 1 + X * ((1 - Y * X) * N - 1) * Y := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  abel
