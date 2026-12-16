-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Short.Crofton.gaussM_univ_pos_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:27:48.909343+00:00
-- url     : https://prove2.me/submissions/ace08c5d-cdbe-436b-bbc2-6d29bf6a9325

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_f3.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PLeadBlockGaussTail
import Definitions.hex_f6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianMatrixMeasurePosFinite
import Theorems.hex_00.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_lintegral_entryGauss_lt_top
import Theorems.hex_5e.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_lintegral_entryGauss_pos
import Theorems.hex_77.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_gaussM_univ_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix
open scoped ENNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Short.Crofton
theorem _root_.solution : ∀ m n : ℕ, 0 < gaussM m n Set.univ ∧ gaussM m n Set.univ < ⊤ := by
  intro m n
  rw [gaussM_univ_eq]
  constructor
  · exact CanonicallyOrderedAdd.prod_pos.2 fun i _ =>
      CanonicallyOrderedAdd.prod_pos.2 fun j _ => lintegral_entryGauss_pos
  · exact ENNReal.prod_lt_top fun i _ => ENNReal.prod_lt_top fun j _ => lintegral_entryGauss_lt_top
end GlobalTheory.CompanionTheory.Ar.Short.Crofton
