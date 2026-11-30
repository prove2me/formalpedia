-- Prove2me | solution 1 for PI.WBL.Cv.BeC.ptB_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:58:43.54007+00:00
-- url     : https://prove2.me/submissions/05f7592b-77a1-4d9d-b3b4-dd70be9cbfe2

import Definitions.hex_da.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_PsiMulStar
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_6d.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_SumNonnegNorms
import Theorems.hex_e7.hex_a0.Thm_PI_WBL_Cv_BeC_sum_nonneg_norms
import Theorems.hex_d8.hex_ca.Thm_Formalism_FourierDecayAlt_P_B6_gN_nonneg
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.Cv PI.WBL.Cv.BeC
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.Cv
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
namespace PI.WBL.Cv.BeC
theorem _root_.solution {σ : Mx k r → (H →L[ℂ] H)} {a : ℝ} {v : H} (h : PtB σ a v) :
    ∃ (C : ℝ) (Ws : List (List (Mx k r))), 0 ≤ C ∧ (∀ W ∈ Ws, ∀ X ∈ W, InLieHpk k r X) ∧
      ∀ w ∈ smoothVecs (k := k) (r := r) σ, ∀ x ∈ UH (Hpk k r),
        ‖⟪v, σ x w⟫_ℂ‖ ≤ C * (Ws.map fun W => ‖dsigW σ W w‖).sum * Formalism.FourierDecayAlt.B.gN x ^ (1 - a) := by
  obtain ⟨C, Ws, hWs, hb⟩ := h
  refine ⟨max C 0, Ws, le_max_right _ _, hWs, fun w hw x hx => (hb w hw x hx).trans ?_⟩
  have h1 := sum_nonneg_norms σ Ws w
  have h2 : 0 ≤ Formalism.FourierDecayAlt.B.gN x ^ (1 - a) := Real.rpow_nonneg (Formalism.FourierDecayAlt.P.B6.gN_nonneg x) _
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0) h1) h2
  exact this
end PI.WBL.Cv.BeC
