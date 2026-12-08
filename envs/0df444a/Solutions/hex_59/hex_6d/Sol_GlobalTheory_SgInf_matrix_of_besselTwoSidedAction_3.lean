-- Prove2me | solution 3 for GlobalTheory.SgInf.matrix_of_besselTwoSidedAction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:28:01.56782+00:00
-- url     : https://prove2.me/submissions/c16cf7f2-ef0e-4fce-976c-2b5ddf67ff07

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf
variable {k r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
variable {Wq : Type*} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
theorem solution (γ : Mat k r) (p : Mt k r × Mt k r) :
    (Matrix.of (act2 γ p) : Mat k r) = Matrix.of p.1 * γ * Matrix.of (invM p.2) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Mat; try unfold Matrix.of; try unfold invM; first | rfl | ring | abel | norm_num | simp_all | grind)
