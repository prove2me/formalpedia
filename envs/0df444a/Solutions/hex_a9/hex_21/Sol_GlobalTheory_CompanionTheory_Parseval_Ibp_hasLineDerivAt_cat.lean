-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Parseval.Ibp.hasLineDerivAt_cat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:33:37.378263+00:00
-- url     : https://prove2.me/submissions/a7bc983a-23bb-483b-add5-340cb8e575df

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_b8.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableCatPhase
import Theorems.hex_00.hex_e5.Thm_GlobalTheory_CompanionTheory_Parseval_Ibp_cat_add_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.Ibp
open Ad3 Ad3.LR
namespace GlobalTheory.CompanionTheory.Parseval.Ibp
theorem _root_.solution (Φ : Sw) (A : M22) (j : Fin 2) (y : Fin 2 → ℝ) :
    HasLineDerivAt ℝ (fun y : Fin 2 → ℝ => Φ (cat A y))
      (LineDeriv.lineDerivOp (dirY j) Φ (cat A y)) y (Pi.single j (1 : ℝ)) := by
  have h : HasFDerivAt Φ (fderiv ℝ Φ (cat A y)) (cat A y) :=
    (Φ.differentiableAt).hasFDerivAt
  have h2 := h.hasLineDerivAt (dirY j)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  unfold HasLineDerivAt at h2 ⊢
  have e : (fun t : ℝ => Φ (cat A (y + t • Pi.single j (1 : ℝ)))) =
      fun t : ℝ => Φ (cat A y + t • dirY j) := by
    funext t; rw [cat_add_smul]
  rw [e]
  exact h2
end GlobalTheory.CompanionTheory.Parseval.Ibp
