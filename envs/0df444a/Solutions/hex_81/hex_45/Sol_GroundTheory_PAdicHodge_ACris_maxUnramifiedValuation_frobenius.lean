-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.maxUnramifiedValuation_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:02:42.984496+00:00
-- url     : https://prove2.me/submissions/aa469a70-3a6b-40b8-a09a-dbe0d3ca05f7

import Mathlib
import Definitions.hex_6b.hex_91.Def_GroundTheory_PAdicHodge_BCrisTensorK
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Definitions.hex_ee.hex_7f.Def_GroundTheory_PAdicHodge_CyclotomicTower
import Definitions.hex_d5.hex_23.Def_GroundTheory_PAdicHodge_UnramifiedFrob
import Theorems.hex_7e.hex_46.Thm_GroundTheory_PAdicHodge_ACris_maxUnramifiedValuation_eq_coe_iff
import Theorems.hex_b5.hex_41.Thm_GroundTheory_PAdicHodge_ACris_norm_maxUnramifiedFrobenius

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
local notation "K₀" => maxUnramified p K
variable [FiniteDimensional ℚ_[p] K]
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (x : K₀) : maxUnramifiedValuation K (maxUnramifiedFrobenius K x) = maxUnramifiedValuation K x := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  obtain ⟨D, hD⟩ := exists_norm_eq_zpow_maxUnramified hx
  have hσx : maxUnramifiedFrobenius K x ≠ 0 := (map_ne_zero_iff _ (maxUnramifiedFrobenius K).injective).2 hx
  rw [(maxUnramifiedValuation_eq_coe_iff hx).2 hD, maxUnramifiedValuation_eq_coe_iff hσx, norm_maxUnramifiedFrobenius, hD]
end GroundTheory.PAdicHodge.ACris
