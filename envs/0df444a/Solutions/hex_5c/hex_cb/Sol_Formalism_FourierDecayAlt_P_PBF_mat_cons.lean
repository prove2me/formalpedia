-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.mat_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:41:47.802406+00:00
-- url     : https://prove2.me/submissions/3265a7f6-b4a7-4d2d-a4c7-8d9102a877ff

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Theorems.hex_4a.hex_66.Thm_Formalism_FourierDecayAlt_P_PBF_RRw_succ
import Theorems.hex_b7.hex_2e.Thm_Formalism_FourierDecayAlt_P_PBF_JL_succ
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
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution (QQ : ℂ → M2 (Q.Pr V)) (y : ℂ) (L W : List (Letter ℂ (Fin n))) :
    JL ((⟨true, 0, y⟩ : Letter ℂ (Fin (n + 1))) :: L.map upL) * RRw QQ (W.map upL) =
      ins (0 : Fin (n + 1)) (YangianSpanCharacter.T.J (SlopeTestRemainingChoices (Fin (n + 1)) (Q.Pr V))) * liftM (JL L * RRw QQ W) := by
  rw [JL, if_pos rfl, JL_succ, RRw_succ, liftM_mul, mul_assoc]
end Formalism.FourierDecayAlt.P.PBF
