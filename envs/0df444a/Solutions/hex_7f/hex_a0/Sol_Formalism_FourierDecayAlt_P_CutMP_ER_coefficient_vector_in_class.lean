-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.ER.coefficient_vector_in_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:22:32.277839+00:00
-- url     : https://prove2.me/submissions/acbee36c-d8cf-4c95-971e-8bfb289abdc1

import Definitions.hex_cb.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER
import Definitions.hex_bb.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnCVInCC
import Definitions.hex_04.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnCVLocal
import Definitions.hex_a7.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnFoldRev
import Definitions.hex_c7.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CasimirEigenvalueCoefficients
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_31.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCV
import Theorems.hex_af.hex_ec.Thm_Formalism_FourierDecayAlt_P_CutMP_En_coefficient_vector_in_L2_class


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.ER
theorem _root_.solution : CVCC := by
  intro k r Wp Wq _ _ _ _ _ _ s Y A m F _ hF
  exact Formalism.FourierDecayAlt.P.CutMP.En.coefficient_vector_in_L2_class k r _ A m F Y s hF
end Formalism.FourierDecayAlt.P.CutMP.ER
