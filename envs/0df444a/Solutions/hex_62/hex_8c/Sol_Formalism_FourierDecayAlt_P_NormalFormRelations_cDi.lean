-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.cDi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:02:39.715042+00:00
-- url     : https://prove2.me/submissions/cadec45f-8ba7-42eb-90c4-4319a01a49b7

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Theorems.hex_16.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c_i_15c4c5409a38
import Theorems.hex_7e.hex_da.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDri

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
theorem _root_.solution : L.Di ∈ Subring.closure L.fns := Subring.mul_mem _ (cζi L) (cDri L)
end Formalism.FourierDecayAlt.P.NormalFormRelations
