-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.le_order_add_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:19:33.091561+00:00
-- url     : https://prove2.me/submissions/dbcf9f10-a13a-4239-9f73-0f009a57ab8e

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
theorem _root_.solution {n : ℕ∞} {f g : MvPowerSeries τ R} (hf : n ≤ MvPowerSeries.order f)
    (hg : n ≤ MvPowerSeries.order g) : n ≤ MvPowerSeries.order (f + g) :=
  le_trans (le_min hf hg) MvPowerSeries.min_order_le_add
end GroundTheory.Arith.Abelian
