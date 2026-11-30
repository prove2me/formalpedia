-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.iterated_integral_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T01:19:19.040539+00:00
-- url     : https://prove2.me/submissions/bb3f28eb-e6ae-4e67-8c52-e9bded9b272f

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_e4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianLeviVectorBaseOrthogonal
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Theorems.hex_19.hex_67.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_assembleIter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.REAL
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.B2.AssembleIter := by
  exact Formalism.FourierDecayAlt.P.LongWeylElement.assembleIter
end Formalism.FourierDecayAlt.P
