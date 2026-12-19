-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.maxUnramifiedValuation_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T23:59:30.751146+00:00
-- url     : https://prove2.me/submissions/f3b086a1-b109-4b96-9f77-829d31dda137

import Mathlib
import Definitions.hex_6b.hex_91.Def_GroundTheory_PAdicHodge_BCrisTensorK
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Definitions.hex_ee.hex_7f.Def_GroundTheory_PAdicHodge_CyclotomicTower
import Definitions.hex_d5.hex_23.Def_GroundTheory_PAdicHodge_UnramifiedFrob
import Theorems.hex_c1.hex_83.Thm_GroundTheory_PAdicHodge_ACris_maxUnramifiedValuation_apply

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
variable {K}
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {x : K₀} (hx : x ≠ 0) : maxUnramifiedValuation K x ≠ ⊤ := by
  obtain ⟨E, hE⟩ := exists_norm_eq_zpow_maxUnramified hx
  rw [maxUnramifiedValuation_apply, maxUnramifiedValFun_eq hx hE]
  exact WithTop.coe_ne_top
end GroundTheory.PAdicHodge.ACris
