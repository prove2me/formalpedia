-- Prove2me | solution 2 for GlobalTheory.TorLoc.continuous_coordC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:40:54.546661+00:00
-- url     : https://prove2.me/submissions/a0e628b9-f729-41e9-85ad-77cbc51c230b

import Mathlib
import Definitions.hex_01.hex_c8.Def_Formalism_UnipotentAdelicQuotients_ClassNumberFinite
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_16.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TC
import Definitions.hex_74.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialZeroLocusCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LKTrip
open scoped TensorProduct
open GlobalTheory GlobalTheory.TorLoc
variable {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] (σ : D →+* Dᵐᵒᵖ) (β y : D)
theorem solution {R : Type} [CommRing R] [Algebra ℚ R] [TopologicalSpace R] :
    Continuous (coordC D R) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold coordC; first | fun_prop | continuity | measurability | simp_all | aesop)
