-- Prove2me | solution 2 for GlobalTheory.FibLine.Intg.continuous_lineVec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:22:42.741255+00:00
-- url     : https://prove2.me/submissions/ccae5a4b-94ee-43b1-b231-493bf6a69b5a

import Mathlib
import Definitions.hex_31.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HPolyAddTwo
import Definitions.hex_cf.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableProdQCoefMulFsDens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial GlobalTheory.FibLine
open GlobalTheory GlobalTheory.FibLine GlobalTheory.FibLine.Intg
theorem solution (a : Fin 2) : Continuous fun x : ℂ => lineVec x a := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold lineVec; first | fun_prop | continuity | measurability | simp_all | aesop)
