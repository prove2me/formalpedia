-- Prove2me | solution 2 for GlobalTheory.UnitaryChar.coe_diagHom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:04:32.678484+00:00
-- url     : https://prove2.me/submissions/0a134b95-54ea-4bd3-b386-4918e24f8e22

import Mathlib
import Definitions.hex_be.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CircleHomEqZpow
import Definitions.hex_91.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupContinuousCharEqDetZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.UnitaryChar
variable {n : ℕ}
theorem solution (t : Fin n → Circle) :
    (diagHom n t : Matrix (Fin n) (Fin n) ℂ) = diagonal fun i => (t i : ℂ) := by 
  rfl
