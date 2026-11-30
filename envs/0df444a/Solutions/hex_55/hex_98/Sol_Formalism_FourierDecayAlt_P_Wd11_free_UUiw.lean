-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Wd11.free_UUiw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T14:07:53.267426+00:00
-- url     : https://prove2.me/submissions/8dc4d533-5000-46f2-8520-039b4c3a7528

import Definitions.hex_b5.hex_47.Def_Formalism_HermitianCurvature_StatementWd
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_4d.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagScalarCommuteTransposedRMatrix
import Theorems.hex_b8.hex_5c.Thm_Formalism_FourierDecayAlt_P_Wd11_free_one
import Theorems.hex_b3.hex_e3.Thm_Formalism_FourierDecayAlt_P_Wd11_free_mul
import Theorems.hex_ae.hex_fa.Thm_Formalism_FourierDecayAlt_P_Wd11_free_insL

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
variable {K A S : Type} [Field K] [StarRing K] [Ring A] [StarRing A] [Algebra K A] [StarModule K A]
  [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.Wd11
theorem _root_.solution (s : K) (w : List (Letter K S)) (c : S) (hc : c ∉ w.map Letter.intersection_update_fsHerm_neg_one) :
    FreeOf c (UUiw s w : SlopeTestRemainingChoices S A) := by
  induction w with
  | nil => exact free_one c
  | cons l w ih =>
    rw [List.map_cons, List.mem_cons, not_or] at hc
    exact free_mul (free_insL hc.1 _) (ih hc.2)
end Formalism.FourierDecayAlt.P.Wd11
