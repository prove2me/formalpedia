-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.le_order_mul_of_le_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:10:02.443091+00:00
-- url     : https://prove2.me/submissions/0180d968-6bc2-4334-9249-0a9b7cfbad1a

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
variable {τ : Type*}
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {n : ℕ∞} {f : MvPowerSeries τ R} (g : MvPowerSeries τ R)
    (hf : n ≤ MvPowerSeries.order f) : n ≤ MvPowerSeries.order (f * g) :=
  le_trans (le_trans hf le_self_add) MvPowerSeries.le_order_mul
end GroundTheory.Arith.Abelian
