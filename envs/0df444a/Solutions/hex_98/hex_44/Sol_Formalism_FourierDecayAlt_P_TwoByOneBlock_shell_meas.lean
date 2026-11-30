-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TwoByOneBlock.shell_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T15:51:04.372213+00:00
-- url     : https://prove2.me/submissions/38b585ad-baeb-45c9-af2c-05d8e762cec5

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Theorems.hex_73.hex_fb.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_Nq_cont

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
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TwoByOneBlock
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.TwoByOneBlock
theorem _root_.solution (T' : ℝ) : MeasurableSet (shell k T') :=
  (measurableSet_lt measurable_const Nq_cont.measurable).inter (measurableSet_le Nq_cont.measurable measurable_const)
end Formalism.FourierDecayAlt.P.TwoByOneBlock
