-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.Wi_W_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:04:12.887697+00:00
-- url     : https://prove2.me/submissions/4058f78f-c2fe-45db-aa90-09870c8bfcf1

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Theorems.hex_29.hex_86.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cl_comm
import Theorems.hex_8a.hex_7d.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_W_inv_mul_W
import Theorems.hex_de.hex_06.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cW
import Theorems.hex_d1.hex_0e.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cWi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ}
omit [StarRing A]
variable (L : LevelData A r)
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (n : ℕ) : (L.GG * L.ζi * L.ζbi) ^ n * (L.ζ * L.ζb * L.GGi) ^ n = 1 := by
  rw [← (cl_comm L (cWi L) (cW L)).mul_pow, W_inv_mul_W, one_pow]
end Formalism.FourierDecayAlt.P.NormalFormRelations
