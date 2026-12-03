-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBF.Rh0_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:02:51.768017+00:00
-- url     : https://prove2.me/submissions/39ca2d1e-1479-4564-bd63-a4a6b623b0ec

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Theorems.hex_27.hex_8d.Thm_Formalism_FourierDecayAlt_P_PBF_map_smul_liftM
import Theorems.hex_16.hex_e5.Thm_Formalism_FourierDecayAlt_P_PBF_map_one_liftM
import Theorems.hex_98.hex_68.Thm_Formalism_FourierDecayAlt_P_PBF_map_sub_liftM
import Theorems.hex_41.hex_49.Thm_Formalism_FourierDecayAlt_P_PBF_basisP_succ_eq_map
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ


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
theorem _root_.solution (a : Fin n) (D : ℂ) : (Rh0 a.succ D : M2 (SlopeTestRemainingChoices (Fin (n + 1)) A)) = (Rh0 a D).map liftM := by
  rw [Rh0, Rh0, map_smul_liftM, map_sub_liftM, map_smul_liftM, map_one_liftM, basisP_succ_eq_map]
end Formalism.FourierDecayAlt.P.PBF
