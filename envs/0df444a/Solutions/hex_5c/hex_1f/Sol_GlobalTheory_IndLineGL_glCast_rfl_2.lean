-- Prove2me | solution 2 for GlobalTheory.IndLineGL.glCast_rfl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:26.176803+00:00
-- url     : https://prove2.me/submissions/1af358d7-b693-4d9b-80d5-8c85070ba64d

import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Theorems.hex_8b.hex_66.Thm_GlobalTheory_CuspBlock_glCast_rfl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CuspBlock.glCast_rfl


set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL
open GlobalTheory.SmGL GlobalTheory.PRep
open scoped TensorProduct
variable (k : Type) [Field k]
theorem solution (n : ℕ) : glCast k (rfl : n = n) = MonoidHom.id _ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
