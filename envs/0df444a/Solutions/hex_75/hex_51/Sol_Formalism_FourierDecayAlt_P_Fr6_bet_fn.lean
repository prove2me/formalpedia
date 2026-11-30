-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr6.bet_fn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:57:19.906118+00:00
-- url     : https://prove2.me/submissions/a00b95be-9b2e-4538-9d38-c86b55f9f0f6

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a2.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbedLoweringConstant
import Theorems.hex_4b.hex_37.Thm_Formalism_FourierDecayAlt_P_Fr6_fnC
import Theorems.hex_b4.hex_37.Thm_Formalism_FourierDecayAlt_P_Fr6_fn_fn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr6
set_option linter.unusedSimpArgs false
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.Fr6
theorem _root_.solution (L : LevelData A r) : ∀ g ∈ zfns L, Commute (io (L.ζb * L.GGi) : SlopeTestRemainingChoices S A) (io g) :=
  fun _ hg => ((fnC L (fn_fn L hg)).2.1).symm
end Formalism.FourierDecayAlt.P.Fr6
