-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.densSmoothCls_of_jSlice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:27:10.560236+00:00
-- url     : https://prove2.me/submissions/5750f974-10fe-4d8b-b840-93bfb7b2ec84

import Definitions.hex_df.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSELeib
import Definitions.hex_43.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveOperatorLeL2Subspace
import Definitions.hex_1e.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOuterLeib
import Definitions.hex_ec.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEPairAtDeriv
import Definitions.hex_6e.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSELeibnizCls
import Theorems.hex_9f.hex_7a.Thm_Formalism_FourierDecayAlt_P_CutSE_densSmoothCls_of_leaves
import Theorems.hex_cd.hex_b5.Thm_Formalism_FourierDecayAlt_P_CutSE_pairing_derivative_formula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (hJ : JSliceGen) : DensSmoothCls :=
  densSmoothCls_of_leaves pairing_derivative_formula hJ
end Formalism.FourierDecayAlt.P.CutSE
