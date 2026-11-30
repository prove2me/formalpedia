-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.UnitSeriesFrobeniusLemmas.hz1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:33:51.850003+00:00
-- url     : https://prove2.me/submissions/28d54010-1b70-4235-a331-7854a11ab923

import Definitions.hex_59.hex_6d.Def_Formalism_LocalToGlobal_CharacterGerms_CoordinatePointConstantCoeff
import Definitions.hex_36.hex_24.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroSecondCoordinate
import Definitions.hex_6c.hex_3b.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroMultiplicationEval
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UnitSeriesFrobeniusLemmas
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries PartialDerivEval LMulP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {d : ℕ}
  (Y : FBChart C V O d)
namespace Formalism.L2.FormalSeriesBounds.UnitSeriesFrobeniusLemmas
theorem _root_.solution : Z0 (![pt C d 1] : Fin 1 → Pt C 2 d) := z0_1 _ fun i => z0_pt 1 i
end Formalism.L2.FormalSeriesBounds.UnitSeriesFrobeniusLemmas
