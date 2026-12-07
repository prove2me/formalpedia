-- Prove2me | solution 2 for GlobalTheory.QNorm.mem_sqSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:04:29.093306+00:00
-- url     : https://prove2.me/submissions/52ccbaba-da0d-4bff-a5fa-4552ab58bae1

import Mathlib
import Definitions.hex_e1.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_SqSubLeNormSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped WithZero
noncomputable section
open GlobalTheory GlobalTheory.QNorm
theorem solution {F L : Type} [Field F] [Field L] (φ : F →+* L) (x : Fˣ) :
    x ∈ sqSub φ ↔ IsSquare (φ (x : F)) := by 
  exact Iff.rfl
