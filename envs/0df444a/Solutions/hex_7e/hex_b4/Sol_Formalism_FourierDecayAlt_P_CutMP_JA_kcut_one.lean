-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.kcut_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:26:33.210426+00:00
-- url     : https://prove2.me/submissions/de5b2723-d0a9-4b3b-a5a3-2c40f3ff5141

import Definitions.hex_1b.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKap
import Definitions.hex_84.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCut
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Definitions.hex_88.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapTP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField PI.UnitaryGroupMassFormula.GsFr
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution {t : ℝ} (ht : 1 / 2 ≤ t) : kcut t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
end Formalism.FourierDecayAlt.P.CutMP.JA
