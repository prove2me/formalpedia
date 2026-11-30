-- Prove2me | solution 1 for GlobalTheory.CholFrame.conn_chol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:02:15.903137+00:00
-- url     : https://prove2.me/submissions/27ea105b-4aea-43b2-ae93-ce3fdaf40622

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_88.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormula
import Theorems.hex_44.hex_77.Thm_GlobalTheory_HermFrame_MContDiffAt_conjTranspose
import Theorems.hex_61.hex_8e.Thm_GlobalTheory_HermFrame_mdel_conjTranspose
import Theorems.hex_5a.hex_f7.Thm_GlobalTheory_HermFrame_mdel_mul
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_HermFrame_mdel_transpose
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CholFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {n : Type*} [Fintype n] [DecidableEq n]
namespace GlobalTheory.CholFrame
theorem _root_.solution {P : E → Matrix n n ℂ} {y : E} (h : MContDiffAt 1 P y)
    (hu : IsUnit (P y).det) (ξ : E) :
    conn (fun x => (P x)ᵀ * (P x)ᴴᵀ) y ξ =
      (P y)⁻¹ * (cholC P y ξ + mdel P y ξ * (P y)⁻¹) * P y := by
  have e1 : ∀ x, ((P x)ᵀ * (P x)ᴴᵀ)ᵀ = (P x)ᴴ * P x := fun x => by
    rw [transpose_mul, transpose_transpose]; rfl
  have hu' : IsUnit (P y)ᴴ.det := by rw [det_conjTranspose]; exact hu.star
  rw [conn, ← mdel_transpose]
  simp only [e1]
  rw [mdel_mul h.conjTranspose h, mdel_conjTranspose, cholC, cholB, Matrix.mul_inv_rev,
    conjTranspose_mul, conjTranspose_nonsing_inv]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    nonsing_inv_mul_cancel_left _ _ hu', nonsing_inv_mul_cancel_left _ _ hu,
    nonsing_inv_mul _ hu, Matrix.mul_one]
  abel
end GlobalTheory.CholFrame
