-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RCalc.fderiv_post
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:16:31.898162+00:00
-- url     : https://prove2.me/submissions/bd0bf429-19c8-4811-82f5-c24773f77eb6

import Mathlib
import Definitions.hex_d3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjSingleApply
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RCalc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.RCalc
theorem _root_.solution {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {h : E → F} (L : F →L[ℂ] F) {g : E} (hd : DifferentiableAt ℝ h g) (v : E) :
    fderiv ℝ (fun y => L (h y)) g v = L (fderiv ℝ h g v) := by
  have := ((L.restrictScalars ℝ).hasFDerivAt.comp g hd.hasFDerivAt).fderiv
  have e : (fun y => L (h y)) = (L.restrictScalars ℝ) ∘ h := rfl
  rw [e, this]; rfl
end GlobalTheory.CompanionTheory.RCalc
