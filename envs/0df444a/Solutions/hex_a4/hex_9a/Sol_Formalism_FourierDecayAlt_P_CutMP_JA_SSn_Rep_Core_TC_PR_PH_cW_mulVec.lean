-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH.cW_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:04:09.254565+00:00
-- url     : https://prove2.me/submissions/6fe70828-7874-4060-8627-de846b7e12da

import Definitions.hex_7e.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRPhaseCut
import Definitions.hex_ae.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRDatumConst
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_19.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerUnipotentRotationHolds
import Theorems.hex_7d.hex_78.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_emb_mulVec_of
import Theorems.hex_7f.hex_98.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_jV_smul
import Theorems.hex_77.hex_43.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_jV_wbPart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH
noncomputable section
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.TwoByOneBlock
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH
theorem _root_.solution (θ : ℝ) {v : Fin (2 * r + k + 1) → ℂ} (hv : inWb k r v) :
    cW k r θ *ᵥ v = Complex.exp ((θ : ℂ) * Complex.I) • v := by
  unfold cW
  rw [DC.emb_mulVec_of _ hv, Matrix.smul_mulVec, Matrix.one_mulVec, DC.jV_smul, jV_wbPart hv]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH
