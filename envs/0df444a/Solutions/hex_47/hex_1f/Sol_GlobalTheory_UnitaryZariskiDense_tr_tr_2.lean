-- Prove2me | solution 2 for GlobalTheory.UnitaryZariskiDense.tr_tr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:12:54.703638+00:00
-- url     : https://prove2.me/submissions/2056d584-fec3-4a6c-8ce8-bc9b4a6ffdba

import Mathlib
import Definitions.hex_82.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetGNeZero
import Definitions.hex_08.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupFamilyZariskiDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.UnitaryZariskiDense
variable {ι : Type} {a : ℕ}
theorem solution (v : ι × Fin a × Fin a) : tr (tr v) = v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
