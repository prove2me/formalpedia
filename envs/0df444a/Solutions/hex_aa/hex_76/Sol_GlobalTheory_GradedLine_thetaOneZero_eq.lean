-- Prove2me | solution 1 for GlobalTheory.GradedLine.thetaOneZero_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:38:05.850525+00:00
-- url     : https://prove2.me/submissions/d1ae74be-9af4-4e38-adc5-174986283bd5

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_88.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormula
import Theorems.hex_60.hex_d3.Thm_GlobalTheory_CholFrame_conn_chol
import Theorems.hex_da.hex_20.Thm_GlobalTheory_GradedLine_isUnit_det_frame
import Theorems.hex_74.hex_d7.Thm_GlobalTheory_GradedLine_frame_smooth
import Theorems.hex_f6.hex_df.Thm_GlobalTheory_GradedLine_gram_eventually
import Theorems.hex_c6.hex_56.Thm_GlobalTheory_HermFrame_IsHermFrame_mContDiffAt
import Theorems.hex_f8.hex_bc.Thm_GlobalTheory_HermFrame_conn_comp_holo
import Theorems.hex_64.hex_86.Thm_GlobalTheory_HermFrame_mdel_inv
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
open GlobalTheory GlobalTheory.GradedLine
open GlobalTheory.CholFrame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ} {U : Set (ι → ℂ)}
  {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ} {Y : Set E} {π : E → ι → ℂ}
  {A e : E → Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.GradedLine
theorem _root_.solution (hH : IsPosFrame U H) (hF : IsFlagFamily Y U π A)
    (he : IsUnitaryFlagFrame Y H π A e) {y : E} (hy : y ∈ Y) (ξ : E) :
    thetaOneZero H π e y ξ = cholC (fun x => (e x)⁻¹) y ξ := by
  have hu := isUnit_det_frame he hy
  have hK := hH.isHermFrame.mContDiffAt (hF.mapsTo hy)
  have hπ : ContDiffAt ℂ ∞ π y := hF.hol_proj.contDiffAt (hF.isOpen.mem_nhds hy)
  have he' := frame_smooth hF he hy
  have hP : MContDiffAt 1 (fun x => (e x)⁻¹) y := (he'.of_le (by norm_cast)).inv hu
  rw [thetaOneZero, ← conn_comp_holo (hK.of_le (by norm_cast)) (hπ.differentiableAt (by simp)),
    conn_congr (gram_eventually hF he hy), conn_chol hP (isUnit_nonsing_inv_det _ hu)]
  rw [nonsing_inv_nonsing_inv _ hu, mdel_inv (he'.of_le (by norm_cast)) hu]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
    nonsing_inv_mul_cancel_left _ _ hu, nonsing_inv_mul _ hu, Matrix.mul_one]
  abel
end GlobalTheory.GradedLine
