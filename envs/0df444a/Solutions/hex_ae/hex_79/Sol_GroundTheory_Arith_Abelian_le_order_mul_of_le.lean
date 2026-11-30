-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.le_order_mul_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:14:12.09993+00:00
-- url     : https://prove2.me/submissions/04a89234-eb99-4dec-825a-1035611edc7e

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
theorem _root_.solution {m n : ℕ∞} {f g : MvPowerSeries τ R} (hf : m ≤ MvPowerSeries.order f)
    (hg : n ≤ MvPowerSeries.order g) : m + n ≤ MvPowerSeries.order (f * g) :=
  le_trans (add_le_add hf hg) MvPowerSeries.le_order_mul
end GroundTheory.Arith.Abelian
