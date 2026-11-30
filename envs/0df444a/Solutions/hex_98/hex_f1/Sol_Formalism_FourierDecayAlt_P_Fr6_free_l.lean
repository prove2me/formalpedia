-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr6.free_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:41:03.917785+00:00
-- url     : https://prove2.me/submissions/fec085c2-14df-43a6-962d-879640b06a97

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a2.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbedLoweringConstant
import Theorems.hex_e5.hex_46.Thm_Formalism_FourierDecayAlt_P_Fr6_fr_mul
import Theorems.hex_d6.hex_71.Thm_Formalism_FourierDecayAlt_P_Fr6_fr_add
import Theorems.hex_79.hex_0f.Thm_Formalism_FourierDecayAlt_P_Fr6_fr_io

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
theorem _root_.solution {L : LevelData A r} {f : FrameData S A} {a : S} (hfree : f.Free a) (Y : ℂ) : FreeOf a (f.l L Y) :=
  fr_add (fr_io a _) (fr_mul (fr_io a _) (hfree.2.2.2.2.2.2.2.2 Y))
end Formalism.FourierDecayAlt.P.Fr6
