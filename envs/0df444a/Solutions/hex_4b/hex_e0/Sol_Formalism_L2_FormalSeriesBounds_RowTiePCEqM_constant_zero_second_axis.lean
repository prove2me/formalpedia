-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePCEqM.constant_zero_second_axis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T03:49:15.290682+00:00
-- url     : https://prove2.me/submissions/9d117f3d-c2fb-4eb1-8ef2-23fb4abf3557

import Definitions.hex_6f.hex_30.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqDer
import Definitions.hex_41.hex_c0.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqM2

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
open PartialDerivEval
open Formalism.L2.FormalSeriesBounds.RowTiePCEqM
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.RowTiePCEqM
theorem _root_.solution : Z0 ((![0, pt C dd 1] : Fin 2 → Pt C 2 dd)) := by
  intro k i; fin_cases k <;> simp [pt]
end Formalism.L2.FormalSeriesBounds.RowTiePCEqM
