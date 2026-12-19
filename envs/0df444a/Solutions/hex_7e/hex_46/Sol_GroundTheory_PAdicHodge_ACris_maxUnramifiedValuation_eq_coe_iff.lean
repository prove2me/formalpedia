-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.maxUnramifiedValuation_eq_coe_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T23:59:18.738964+00:00
-- url     : https://prove2.me/submissions/ccd52852-8fcc-4703-917f-c76493652960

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
theorem _root_.solution {x : K₀} (hx : x ≠ 0) {D : ℤ} :
    maxUnramifiedValuation K x = D ↔ ‖(x : PadicAlgCl p)‖ = ‖(p : PadicAlgCl p)‖ ^ D := by
  refine ⟨fun h => ?_, maxUnramifiedValFun_eq hx⟩
  obtain ⟨E, hE⟩ := exists_norm_eq_zpow_maxUnramified hx
  rw [maxUnramifiedValuation_apply, maxUnramifiedValFun_eq hx hE, WithTop.coe_eq_coe] at h
  rw [hE, h]
end GroundTheory.PAdicHodge.ACris
