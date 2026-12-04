-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.J0.inv_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:51:43.306341+00:00
-- url     : https://prove2.me/submissions/0c4e4b2f-9035-4b64-b6fe-26faaf6421d7

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_66.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_z_ne
import Theorems.hex_72.hex_0c.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_z_ne
import Theorems.hex_b7.hex_ff.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_GR_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.J0
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx2.J0
theorem _root_.solution (hτ : 0 ≤ τ) {δ : ℝ} (hδ : 0 < δ) (q : Qp 0 τ) (hq : δ < GR q) : ‖q.1.2‖⁻¹ ≤ 1 + δ⁻¹ := by
  have hz : 0 < ‖q.1.2‖ := norm_pos_iff.2 (z_ne hτ q)
  have h1 : δ < ‖q.1.2‖ ^ 2 := by
    have := GR_le hτ q
    have : GR q ≤ ‖q.1.2‖ ^ 2 := this
    linarith
  have h2 : (‖q.1.2‖ ^ 2)⁻¹ < δ⁻¹ := inv_strictAnti₀ hδ h1
  have h3 : ‖q.1.2‖⁻¹ ≤ 1 + (‖q.1.2‖ ^ 2)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hz]
    have : ‖q.1.2‖ * (1 + (‖q.1.2‖ ^ 2)⁻¹) = ‖q.1.2‖ + ‖q.1.2‖⁻¹ := by field_simp
    rw [mul_comm, this]
    by_cases h : 1 ≤ ‖q.1.2‖
    · linarith [inv_nonneg.2 hz.le]
    · push Not at h
      have : 1 < ‖q.1.2‖⁻¹ := (one_lt_inv₀ hz).2 h
      linarith
  linarith
end Formalism.FourierDecayAlt.P.MAx2.J0
