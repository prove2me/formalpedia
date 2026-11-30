-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.MulBy.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:09:06.428896+00:00
-- url     : https://prove2.me/submissions/39f7ddf1-c19f-4d5a-a402-d7bf6ba4795e

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel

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
namespace MulBy
theorem _root_.solution {a : MA.A P (MA.DQ P)} {φ ψ} (ha : MulBy a φ) (h : ∀ q, ψ q = φ q) : MulBy a ψ := by
  rw [funext h]; exact ha
end MulBy
end Formalism.FourierDecayAlt.P.NormalFormRelations
