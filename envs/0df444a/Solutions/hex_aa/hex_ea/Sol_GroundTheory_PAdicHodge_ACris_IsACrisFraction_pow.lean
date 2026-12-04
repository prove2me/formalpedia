-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.IsACrisFraction.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:19:48.104821+00:00
-- url     : https://prove2.me/submissions/e8069b43-8cbb-4023-93b3-167e57a07198

import Mathlib
import Definitions.hex_30.hex_74.Def_GroundTheory_PAdicHodge_BCrisNewtonKey
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Theorems.hex_dd.hex_ab.Thm_GroundTheory_PAdicHodge_ACris_one_ne_zero_aCris
import Theorems.hex_cf.hex_3a.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_mul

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
theorem _root_.solution {y : PadicAlgCl p} (hy : IsACrisFraction y) (n : ℕ) :
    IsACrisFraction (y ^ n) := by
  induction n with
  | zero => exact ⟨1, 1, one_ne_zero_aCris, by rw [pow_zero, map_one, map_one, one_mul]⟩
  | succ n ih => rw [pow_succ]; exact ih.mul hy
end IsACrisFraction
end GroundTheory.PAdicHodge.ACris
