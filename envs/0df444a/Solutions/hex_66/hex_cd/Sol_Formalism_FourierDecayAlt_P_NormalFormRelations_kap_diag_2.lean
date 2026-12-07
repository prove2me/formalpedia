-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NormalFormRelations.kap_diag
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:44:27.007264+00:00
-- url     : https://prove2.me/submissions/1fc771be-b049-4910-9e42-ca487afd07a0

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
