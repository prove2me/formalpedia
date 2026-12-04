-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.IsACrisFraction.exists_norm_eq_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:29:58.733486+00:00
-- url     : https://prove2.me/submissions/724befd3-b2f0-4a68-b6e9-b8a0399e338c

import Mathlib
import Definitions.hex_30.hex_74.Def_GroundTheory_PAdicHodge_BCrisNewtonKey
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Theorems.hex_6b.hex_c8.Thm_GroundTheory_PAdicHodge_ACris_exists_norm_eq_zpow_of_iota_eq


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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.ACris
namespace IsACrisFraction
theorem _root_.solution {y : PadicAlgCl p} (hy : IsACrisFraction y)
    (hy0 : y ≠ 0) : ∃ D : ℤ, ‖y‖ = ‖(p : PadicAlgCl p)‖ ^ D := by
  obtain ⟨a, b, hb, h⟩ := hy
  exact exists_norm_eq_zpow_of_iota_eq hy0 hb h
end IsACrisFraction
end GroundTheory.PAdicHodge.ACris
