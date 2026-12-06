-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.second_shift_representation_assembly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:42:34.041964+00:00
-- url     : https://prove2.me/submissions/45eb2d27-98c3-4055-b1da-8282289fbb3b

import Definitions.hex_88.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapTP
import Definitions.hex_38.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapNrmW
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_61.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepAsm
import Theorems.hex_c6.hex_99.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_ssnRep_of
import Theorems.hex_dc.hex_b5.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_typeProj_of
import Theorems.hex_cc.hex_c0.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_weighted_norm_facts_hold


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep
theorem _root_.solution : SSnRepOfCut := fun hPE hGL hTF hDU hTG =>
  ssnRep_of (typeProj_of hPE hGL hDU weighted_norm_facts_hold) hTF hTG
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep
