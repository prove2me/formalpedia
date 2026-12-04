-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.PRho.GL.AsmPf.hsVec_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:43:47.144827+00:00
-- url     : https://prove2.me/submissions/ca5c118a-081f-4027-9ea1-cbbb480717b6

import Definitions.hex_57.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGaugeLinesCut
import Definitions.hex_e1.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLExistsOf
import Definitions.hex_7c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLIsoAlg
import Definitions.hex_f1.hex_d4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLLieGrp
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_2e.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGaugeLinesAsm
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.PRho Formalism.FourierDecayAlt.P.CutMP.JA.PRho.GL
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.PRho.GL.AsmPf
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutMP.JA.PRho.GL.AsmPf
theorem _root_.solution (c : ℂ) (A : Wq →L[ℂ] Wp) : B.hsVec (c • A) = c • B.hsVec A := by
  ext i
  simp [B.hsVec]
end Formalism.FourierDecayAlt.P.CutMP.JA.PRho.GL.AsmPf
