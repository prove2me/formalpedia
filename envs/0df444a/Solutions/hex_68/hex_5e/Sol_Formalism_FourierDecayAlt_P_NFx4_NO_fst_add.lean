-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.fst_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:42:38.464052+00:00
-- url     : https://prove2.me/submissions/8444f0ce-0c32-40d8-b633-53abdb8a494e

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution (a b : Q.Pr V) : (a + b).1 = a.1 + b.1 := rfl
end Formalism.FourierDecayAlt.P.NFx4.NO
