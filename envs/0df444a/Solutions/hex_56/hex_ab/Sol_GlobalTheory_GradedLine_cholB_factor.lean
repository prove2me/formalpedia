-- Prove2me | solution 1 for GlobalTheory.GradedLine.cholB_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:22:24.538684+00:00
-- url     : https://prove2.me/submissions/57f68e2a-cfcc-4ab7-af79-7a4b559f7db0

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_88.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormula
import Theorems.hex_da.hex_20.Thm_GlobalTheory_GradedLine_isUnit_det_frame
import Theorems.hex_74.hex_d7.Thm_GlobalTheory_GradedLine_frame_smooth
import Theorems.hex_4e.hex_ed.Thm_GlobalTheory_GradedLine_adapted_smooth
import Theorems.hex_6b.hex_0f.Thm_GlobalTheory_GradedLine_mdbar_adapted
import Theorems.hex_7e.hex_fa.Thm_GlobalTheory_HermFrame_mdbar_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GradedLine
open GlobalTheory.CholFrame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ} {U : Set (ι → ℂ)}
  {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ} {Y : Set E} {π : E → ι → ℂ}
  {A e : E → Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.GradedLine
theorem _root_.solution (hF : IsFlagFamily Y U π A) (he : IsUnitaryFlagFrame Y H π A e) {x : E}
    (hx : x ∈ Y) (η : E) :
    cholB (fun x => (e x)⁻¹ * A x) x η = cholB (fun x => (e x)⁻¹) x η := by
  have hu := isUnit_det_frame he hx
  have hA : MContDiffAt 1 A x := (adapted_smooth hF hx).of_le (by norm_cast)
  have hei : MContDiffAt 1 (fun x => (e x)⁻¹) x :=
    (((frame_smooth hF he hx).of_le (by norm_cast)).inv hu)
  rw [cholB, cholB, mdbar_mul hei hA, mdbar_adapted hF hx, Matrix.mul_zero, zero_add,
    Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hu, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ (hF.isUnit x hx)]
end GlobalTheory.GradedLine
