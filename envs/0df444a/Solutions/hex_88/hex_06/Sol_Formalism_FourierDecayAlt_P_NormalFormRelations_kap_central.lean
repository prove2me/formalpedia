-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.kap_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:04:06.336803+00:00
-- url     : https://prove2.me/submissions/603028e0-505c-4a52-b13d-fdd23fd688c7

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Theorems.hex_66.hex_cd.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_kap_diag
import Theorems.hex_b3.hex_ef.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_diag
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (MA.A P (MA.DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (g : M.Ty P → ℂ) (i j : M.Ty P) : ∃ z : ℂ, MA.kap P (MA.DQ P) g i j = algebraMap ℂ _ z := by
  rw [kap_diag, Matrix.diagonal_apply]
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨0, (map_zero _).symm⟩
end Formalism.FourierDecayAlt.P.NormalFormRelations
