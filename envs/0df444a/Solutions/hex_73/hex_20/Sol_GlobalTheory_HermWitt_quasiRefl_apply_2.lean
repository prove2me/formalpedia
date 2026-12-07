-- Prove2me | solution 2 for GlobalTheory.HermWitt.quasiRefl_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:46:33.764003+00:00
-- url     : https://prove2.me/submissions/3510f886-42b8-4090-8753-9b956ccc9974

import Mathlib
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_6f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsGlIsometryCompEqOfNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HermWitt
open Module Matrix GlobalTheory.HermDiag
variable {E : Type*} [Field E] {c : E →+* E} {V : Type*} [AddCommGroup V] [Module E V]
theorem solution (B : V →ₗ[E] V →ₛₗ[c] E) (v : V) (a : E) (z : V) :
    quasiRefl B v a z = z - (a⁻¹ * B z v) • v := by 
  rfl
