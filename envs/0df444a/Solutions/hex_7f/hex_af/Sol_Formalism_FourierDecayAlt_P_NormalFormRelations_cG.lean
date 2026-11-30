-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.cG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:40:22.49429+00:00
-- url     : https://prove2.me/submissions/c48a6516-e851-433e-8797-53047581f08f

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Theorems.hex_c0.hex_5b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDr
import Theorems.hex_22.hex_82.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cDrb
import Theorems.hex_74.hex_1d.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_cGG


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
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution : L.G ∈ Subring.closure L.fns := Subring.mul_mem _ (Subring.mul_mem _ (cDr L) (cDrb L)) (cGG L)
end Formalism.FourierDecayAlt.P.NormalFormRelations
