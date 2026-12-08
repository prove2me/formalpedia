-- Prove2me | solution 3 for GlobalTheory.KZ.Tower.SSBB_iff_SSBA
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:07:30.448778+00:00
-- url     : https://prove2.me/submissions/bf9ef2c5-884b-41b2-bc79-9b69f9e12100

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix
open GlobalTheory GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
theorem solution (X : Tower Ω ε) {N l w : ℕ} [Fact l.Prime] {E : Type} [Field E] [Algebra ℤ_[l] E]
    {lam : Letter → E} : X.SSBB N l w E lam ↔ X.SSBA N l w E lam := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold X.SSBB; try unfold lam; try unfold X.SSBA; first | tauto | simp_all | grind | aesop)
