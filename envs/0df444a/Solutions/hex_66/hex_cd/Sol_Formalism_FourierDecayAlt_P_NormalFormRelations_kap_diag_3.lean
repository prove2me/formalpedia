-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.NormalFormRelations.kap_diag
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:03:30.128239+00:00
-- url     : https://prove2.me/submissions/77e7b9bb-9fa6-42f5-98e4-a5db016b860d

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Theorems.hex_b3.hex_ef.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_diag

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
theorem solution (g : M.Ty P → ℂ) :
    MA.kap P (MA.DQ P) g = Matrix.diagonal fun π => algebraMap ℂ (MA.DQ P).Pr (g π) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold MA.kap; try unfold MA.DQ; try unfold Matrix.diagonal; first | rfl | ring | abel | norm_num | simp_all | grind)
