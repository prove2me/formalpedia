-- Prove2me | solution 2 for GlobalTheory.IntwLeftMul.colMap_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:14:18.209415+00:00
-- url     : https://prove2.me/submissions/458e803e-c929-4a6a-9ff1-6a606dce682d

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_00.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMatrixCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
open GlobalTheory GlobalTheory.IntwLeftMul
theorem solution {V : Type} [AddCommGroup V] [Module ℂ V] (D : Submodule ℂ V) {m : ℕ}
    (b : Fin m → V) (hbD : ∀ i, b i ∈ D) (j : Fin m) (v : EuclideanSpace ℂ (Fin (m * m))) :
    ((colMap D b hbD j v : D) : V) = ∑ i, v (finProdFinEquiv (i, j)) • b i := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
