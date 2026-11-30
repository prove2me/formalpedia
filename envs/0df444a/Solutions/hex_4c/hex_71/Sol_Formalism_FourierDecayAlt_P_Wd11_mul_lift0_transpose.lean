-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Wd11.mul_lift0_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T13:06:48.985737+00:00
-- url     : https://prove2.me/submissions/0516b0ca-5267-4262-b6b8-76e6ebaa56db

import Definitions.hex_b5.hex_47.Def_Formalism_HermitianCurvature_StatementWd
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_4d.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagScalarCommuteTransposedRMatrix
import Theorems.hex_6e.hex_29.Thm_Formalism_FourierDecayAlt_P_Wd11_io_cen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Wd11
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P.Wd1
variable {A S : Type} [Ring A] [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.Wd11
theorem _root_.solution {N : M2 A} (hN : Cen N) (M : M2 (SlopeTestRemainingChoices S A)) :
    (M * lift0 N)ᵀ = lift0 Nᵀ * Mᵀ := by
  ext1 i j
  rw [Matrix.transpose_apply, Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => (io_cen (hN k i) (M j k)).eq.symm
end Formalism.FourierDecayAlt.P.Wd11
