-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MatInv.contDiffOn_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:24:44.339082+00:00
-- url     : https://prove2.me/submissions/94f77ab6-1b04-44d5-97d1-87dadff99a69

import Mathlib
import Definitions.hex_d4.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_EquivariantCalculus_ImportsAlt
import Definitions.hex_ff.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffOnChartInv
import Theorems.hex_6d.hex_98.Thm_GlobalTheory_CompanionTheory_MatInv_contDiffOn_chartInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Calc2 PositivityTheory.RgBcC.Calc2.L
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatInv
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.MatInv
theorem _root_.solution : ∀ {n : ℕ}, ContDiffOn ℝ ∞ (fun x : Mat n => x⁻¹) (GLs n) := by
  intro n
  let A : PositivityTheory.RgTw.Mat n →ₗ[ℝ] (Fin n → Fin n → ℂ) :=
    (Matrix.ofLinearEquiv ℝ).symm.toLinearMap
  let B : (Fin n → Fin n → ℂ) →ₗ[ℝ] PositivityTheory.RgTw.Mat n :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap
  have hA : ContDiff ℝ ∞ A := (LinearMap.toContinuousLinearMap A).contDiff
  have hB : ContDiff ℝ ∞ B := (LinearMap.toContinuousLinearMap B).contDiff
  have key : (fun x : PositivityTheory.RgTw.Mat n => x⁻¹) =
      fun x => B ((GlobalTheory.CompanionTheory.MatInv.chart n).symm (Ring.inverse (GlobalTheory.CompanionTheory.MatInv.chart n (A x)))) := by
    funext x
    rw [Matrix.nonsing_inv_eq_ringInverse]
    rfl
  rw [key]
  refine hB.comp_contDiffOn ((GlobalTheory.CompanionTheory.MatInv.contDiffOn_chartInv n).comp hA.contDiffOn ?_)
  intro x hx
  change IsUnit (x : Matrix (Fin n) (Fin n) ℂ)
  exact (Matrix.isUnit_iff_isUnit_det x).2 (isUnit_iff_ne_zero.2 hx)
end GlobalTheory.CompanionTheory.MatInv
