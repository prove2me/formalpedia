-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.gn_eq_of_gn_sub_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:31:46.75014+00:00
-- url     : https://prove2.me/submissions/2af2eb75-85fb-428d-b870-0279d497750b

import Mathlib
import Definitions.hex_07.hex_fe.Def_GroundTheory_PAdicHodge_BCrisNewtonNorm
import Definitions.hex_cc.hex_01.Def_GroundTheory_PAdicHodge_ACrisBdRInj
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Theorems.hex_1f.hex_6f.Thm_GroundTheory_PAdicHodge_WittTilt_gn_add_le
import Theorems.hex_77.hex_2f.Thm_GroundTheory_PAdicHodge_WittTilt_gn_sub_le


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
open GroundTheory.PAdicHodge.WittTilt
open _root_.WittVector Laurent ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "θ" => fontaineTheta (normInteger K) p
variable {ρ : ℝ}
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {z w : 𝔸}
    (h : gn K p ρ (z - w) < gn K p ρ z) : gn K p ρ w = gn K p ρ z := by
  apply le_antisymm
  · have := gn_sub_le (K := K) hρ0 hρ1 z (z - w)
    rw [sub_sub_cancel] at this
    exact this.trans (max_le le_rfl h.le)
  · have := gn_add_le (K := K) hρ0 hρ1 (z - w) w
    rw [sub_add_cancel] at this
    rcases le_max_iff.1 this with h1 | h1
    · exact absurd h1 (not_le.2 h)
    · exact h1
end GroundTheory.PAdicHodge.WittTilt
