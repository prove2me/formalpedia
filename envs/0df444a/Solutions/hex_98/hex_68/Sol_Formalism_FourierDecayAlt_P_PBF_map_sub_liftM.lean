-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.map_sub_liftM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:40:30.732983+00:00
-- url     : https://prove2.me/submissions/51209637-96bc-4e01-83f1-1a8aef6770b9

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution (M N : M2 (SlopeTestRemainingChoices (Fin n) A)) : (M - N).map liftM = M.map liftM - N.map liftM := by
  have := (RingHom.mapMatrix (liftRingHomSucc (A := A) (n := n)) : M2 (SlopeTestRemainingChoices (Fin n) A) →+* M2 (SlopeTestRemainingChoices (Fin (n + 1)) A)).map_sub M N
  exact this
end Formalism.FourierDecayAlt.P.PBF
