-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_pow_21cb3bec1dd9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:19.088294+00:00
-- url     : https://prove2.me/submissions/e49ad1e6-ba87-400e-834d-3e3f75bb9030

import Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
import Definitions.hex_90.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataForm
import Definitions.hex_ba.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevG
import Theorems.hex_2c.hex_b7.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_zpow_c03c006a31a8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)
namespace Formalism.BasicNotions.Examples₂.NZ
namespace IsZPow
theorem _root_.solution {b x : Kf} (hx : IsZPow b x) (n : ℕ) : IsZPow b (x ^ n) := by
  have := hx.zpow n; rwa [zpow_natCast] at this
end IsZPow
end Formalism.BasicNotions.Examples₂.NZ
