-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSH.SFG.RP.hpk_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:15:01.835145+00:00
-- url     : https://prove2.me/submissions/0a56b829-300b-4491-8f5a-879433975c74

import Definitions.hex_34.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFG
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_ae.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGRadProper
import Theorems.hex_9a.hex_f8.Thm_P2M_Formalism_FourierDecayAlt_P_Qx2_hpk_sq__e1ad91698796
import Theorems.hex_aa.hex_dd.Thm_P2M_Formalism_FourierDecayAlt_P_Ux10_hpk_sq__fc470001abcf
import Theorems.hex_e0.hex_3b.Thm_P2M_Formalism_FourierDecayAlt_P_Ux1_hpk_sq__7d0cb96087ff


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
theorem _root_.solution : Hpk k ρ * Hpk k ρ = 1 := Formalism.FourierDecayAlt.P.Qx2.hpk_sq'
end Formalism.FourierDecayAlt.P.CutSH.SFG.RP
