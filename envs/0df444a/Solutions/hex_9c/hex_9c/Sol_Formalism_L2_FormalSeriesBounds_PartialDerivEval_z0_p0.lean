-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PartialDerivEval.z0_p0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:55:42.891051+00:00
-- url     : https://prove2.me/submissions/ce0f6b71-c8b3-483a-aed1-beb993598bf3

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.PartialDerivEval
theorem _root_.solution {n : ℕ} (P : Pt C n dd) (hP : ∀ j, constantCoeff (P j) = 0) :
    Z0 (![P, 0] : Fin 2 → Pt C n dd) := by
  intro k i; fin_cases k
  · exact hP i
  · simp
end Formalism.L2.FormalSeriesBounds.PartialDerivEval
