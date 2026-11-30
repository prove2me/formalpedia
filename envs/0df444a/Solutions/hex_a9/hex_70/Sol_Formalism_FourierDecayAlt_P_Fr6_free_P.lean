-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr6.free_P
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:43:16.33767+00:00
-- url     : https://prove2.me/submissions/0f3d8d28-f414-41e3-b72b-8cc20fdf3ec1

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a2.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbedLoweringConstant
import Theorems.hex_e5.hex_46.Thm_Formalism_FourierDecayAlt_P_Fr6_fr_mul
import Theorems.hex_8a.hex_0e.Thm_Formalism_FourierDecayAlt_P_Fr6_fr_one
import Theorems.hex_c9.hex_fa.Thm_Formalism_FourierDecayAlt_P_Fr6_fr_zero
import Theorems.hex_79.hex_0f.Thm_Formalism_FourierDecayAlt_P_Fr6_fr_io
import Theorems.hex_de.hex_d2.Thm_Formalism_FourierDecayAlt_P_Fr6_fr2
import Theorems.hex_00.hex_c3.Thm_Formalism_FourierDecayAlt_P_Fr6_freeOf2_mul_of_free
import Theorems.hex_98.hex_f1.Thm_Formalism_FourierDecayAlt_P_Fr6_free_l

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
theorem _root_.solution {L : LevelData A r} {f : FrameData S A} {a : S} (hfree : f.Free a) (Ya : ℂ) :
    FreeOf2 a (!![io L.ζi, 0; 0, io L.ζbi] * !![1, 0; io L.GG * f.l L Ya, io L.GG] : M2 (SlopeTestRemainingChoices S A)) :=
  freeOf2_mul_of_free (fr2 (fr_io a _) (fr_zero a) (fr_zero a) (fr_io a _))
    (fr2 (fr_one a) (fr_zero a) (fr_mul (fr_io a _) (free_l hfree Ya)) (fr_io a _))
end Formalism.FourierDecayAlt.P.Fr6
