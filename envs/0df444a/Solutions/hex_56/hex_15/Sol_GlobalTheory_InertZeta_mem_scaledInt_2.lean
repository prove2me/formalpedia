-- Prove2me | solution 2 for GlobalTheory.InertZeta.mem_scaledInt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:00:58.69086+00:00
-- url     : https://prove2.me/submissions/d4218348-d065-4c40-b7da-5ee5dbb9e6b5

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardIntegersModUniformizerEqQSq
import Definitions.hex_3d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralLatticeInverseIndexOfElementaryDivisors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix GlobalTheory.SatakeWeyl
open GlobalTheory GlobalTheory.InertZeta
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
theorem solution {c x : L} : x ∈ scaledInt c ↔ c * x ∈ intL L := by 
  exact Iff.rfl
