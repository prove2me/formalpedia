-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FinRangeListSplitting.castM_iota_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:54:35.547579+00:00
-- url     : https://prove2.me/submissions/9697928d-2c84-4f18-8567-8a94ecae3d78

import Definitions.hex_d2.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasePointMemDomain
import Definitions.hex_db.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbRadHeadOf
import Definitions.hex_75.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameTransport
import Definitions.hex_45.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftMemMatrixAlgebra
import Definitions.hex_cb.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CastMIotaSelf
import Theorems.hex_a5.hex_f3.Thm_Formalism_FourierDecayAlt_P_Dx2_Tower_castMat_levelEmbed_zero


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
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FinRangeListSplitting
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.FinRangeListSplitting
theorem _root_.solution {k a : ℕ} (ha : a = 0) (e : a + a = a) (g : B.Mat k a) : D.castM e (ιLev k a a g) = g := by
  subst ha
  exact Formalism.FourierDecayAlt.P.Dx2.Tower.castMat_levelEmbed_zero e g
end Formalism.FourierDecayAlt.P.FinRangeListSplitting
