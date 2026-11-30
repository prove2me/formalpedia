-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_alg_units_zpow_3344230cc488
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:23.589146+00:00
-- url     : https://prove2.me/submissions/293b0f30-b45d-470d-bc52-80773c4e276b

import Definitions.hex_7c.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevH
import Definitions.hex_3c.hex_93.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevI
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (u : Oˣ) (z : ℤ) : algebraMap O Kf ((u ^ z : Oˣ) : O) = (algebraMap O Kf (u : O)) ^ z := by
  have h1 : algebraMap O Kf ((u ^ z : Oˣ) : O) = ((Units.map (algebraMap O Kf).toMonoidHom (u ^ z) : Kfˣ) : Kf) := rfl
  rw [h1, map_zpow, Units.val_zpow_eq_zpow_val]
  rfl
end Formalism.BasicNotions.Examples₂.NZ
