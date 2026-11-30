-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr6.fn_fn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:43:31.811745+00:00
-- url     : https://prove2.me/submissions/7e810aee-0368-47d6-a569-6be77fabd00d

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a2.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbedLoweringConstant
import Theorems.hex_3a.hex_13.Thm_Formalism_FourierDecayAlt_P_Fr6_fn_comm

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
theorem _root_.solution (L : LevelData A r) {g : A} (hg : g ∈ zfns L) : ∀ h ∈ zfns L, Commute (io g : SlopeTestRemainingChoices S A) (io h) :=
  fun _ hh => fn_comm L hg hh
end Formalism.FourierDecayAlt.P.Fr6
