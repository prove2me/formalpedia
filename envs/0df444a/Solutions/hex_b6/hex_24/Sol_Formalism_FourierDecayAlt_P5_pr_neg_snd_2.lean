-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P5.pr_neg_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:13:27.17351+00:00
-- url     : https://prove2.me/submissions/b184620c-5d18-4dc7-b99f-1e27ab716cc9

import Definitions.hex_5b.hex_e8.Def_Formalism_HermitianCurvature_TopEntryWaveEquation
import Definitions.hex_e4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FsvMulFsvNeg
import Definitions.hex_84.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvSelf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace Formalism.FourierDecayAlt.P5
theorem _root_.solution (a : Pr V) : (-a).2.unop = -a.2.unop := rfl
end Formalism.FourierDecayAlt.P5
