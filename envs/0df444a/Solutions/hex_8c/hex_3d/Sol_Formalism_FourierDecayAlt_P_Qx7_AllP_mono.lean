-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx7.AllP.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:32:44.320036+00:00
-- url     : https://prove2.me/submissions/34912313-307d-41d5-a2ec-7baed0b30a10

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx7
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.Qx7
namespace AllP
theorem _root_.solution {k r : ℕ} {E : Type*} {P Q : (Mx k r → E) → Prop} {L : List (Term k r E)} (h : AllP P L)
    (hPQ : ∀ f, P f → Q f) : AllP Q L := fun t ht => hPQ _ (h t ht)
end AllP
end Formalism.FourierDecayAlt.P.Qx7
