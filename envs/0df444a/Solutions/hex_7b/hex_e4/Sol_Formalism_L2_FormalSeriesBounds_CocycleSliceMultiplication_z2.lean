-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.CocycleSliceMultiplication.z2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:47:31.389397+00:00
-- url     : https://prove2.me/submissions/0d2f20d7-d965-466d-8563-bfc87fcbdd97

import Definitions.hex_7a.hex_e8.Def_Formalism_LocalToGlobal_CharacterGerms_RaiseSecondFirstEqZero
import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Definitions.hex_9a.hex_d9.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSliceMultiplication

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.CocycleSliceMultiplication
open PartialDerivEval CocycleIdentity CocycleCoordinateParts
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.CocycleSliceMultiplication
theorem _root_.solution : Z0 (![pt C dd 2] : Fin 1 → Pt C 3 dd) := by
  intro k i
  simp [pt]
end Formalism.L2.FormalSeriesBounds.CocycleSliceMultiplication
