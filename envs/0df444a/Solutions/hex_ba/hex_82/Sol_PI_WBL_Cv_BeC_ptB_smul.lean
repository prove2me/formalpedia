-- Prove2me | solution 1 for PI.WBL.Cv.BeC.ptB_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:38:17.096525+00:00
-- url     : https://prove2.me/submissions/5344941c-43df-4243-9d9f-571933cc190f

import Definitions.hex_da.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_PsiMulStar
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_6d.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_SumNonnegNorms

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
theorem _root_.solution {σ : Mx k r → (H →L[ℂ] H)} {a : ℝ} (c : ℂ) {v : H} (h : PtB σ a v) : PtB σ a (c • v) := by
  obtain ⟨C, Ws, hWs, hb⟩ := h
  refine ⟨‖c‖ * C, Ws, hWs, fun w hw x hx => ?_⟩
  rw [inner_smul_left, norm_mul, RCLike.norm_conj, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [← mul_assoc]; exact hb w hw x hx) (norm_nonneg c)
end PI.WBL.Cv.BeC
