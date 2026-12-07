-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutSE.rdsp_hsVec_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:29:11.276562+00:00
-- url     : https://prove2.me/submissions/13337ea4-a6dc-42a9-9488-49190ea26827

import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_74.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDBeta
import Definitions.hex_5a.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDResRad
import Definitions.hex_b2.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactSupportInClassGeneral
import Definitions.hex_76.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
theorem solution : B.hsVec (0 : Wq →L[ℂ] Wp) = 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
