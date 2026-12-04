-- Prove2me | solution 1 for GroundTheory.PAdicHodge.norm_natCast_p_cp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:39:47.966875+00:00
-- url     : https://prove2.me/submissions/8bfd7ba9-d17e-4bf9-a67a-37704f3769d6

import Mathlib
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
import Theorems.hex_cb.hex_06.Thm_GroundTheory_PAdicHodge_coe_padicAlgCl_eq
import Theorems.hex_52.hex_80.Thm_GroundTheory_PAdicHodge_IntermediateField_norm_coe
import Theorems.hex_1a.hex_88.Thm_GroundTheory_PAdicHodge_norm_natCast_padicAlgCl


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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)
attribute [local instance] GroundTheory.PAdicHodge.instNeZeroPowPrime'
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge
theorem _root_.solution : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [show (p : ℂ_[p]) = ((p : PadicAlgCl p) : ℂ_[p]) by rw [coe_padicAlgCl_eq, map_natCast],
    UniformSpace.Completion.norm_coe, norm_natCast_padicAlgCl hp.out.ne_zero, padicValNat_self,
    Nat.cast_one, zpow_neg, zpow_one]
end GroundTheory.PAdicHodge
