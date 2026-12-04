-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSH.SFG.RP.div_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:16:23.542234+00:00
-- url     : https://prove2.me/submissions/aea58ffb-d808-4233-afa3-d0d6010465eb

import Definitions.hex_34.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFG
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_ae.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGRadProper
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH Formalism.FourierDecayAlt.P.CutSH.SFG Formalism.FourierDecayAlt.P.CutSH.SFG.RP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.PBH
variable {k ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.CutSH.SFG.RP
theorem _root_.solution {a t : ℂ} {B' δ : ℝ} (hδ : 0 < δ) (ht : δ ≤ ‖t‖) (h : ‖a * t‖ ≤ B') : ‖a‖ ≤ B' / δ := by
  rw [norm_mul] at h
  rw [le_div_iff₀ hδ]
  calc ‖a‖ * δ ≤ ‖a‖ * ‖t‖ := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
    _ ≤ B' := h
end Formalism.FourierDecayAlt.P.CutSH.SFG.RP
