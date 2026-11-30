-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.gn_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:05:22.884789+00:00
-- url     : https://prove2.me/submissions/dbd89e89-8e3c-4fda-acab-0c3060c67cfd

import Mathlib
import Definitions.hex_ff.hex_5f.Def_GroundTheory_PAdicHodge_BCrisNewtonLift
import Definitions.hex_9f.hex_e1.Def_GroundTheory_PAdicHodge_FactorizationFactorialLe
import Definitions.hex_e0.hex_36.Def_GroundTheory_PAdicHodge_KerTheta
import Definitions.hex_07.hex_fe.Def_GroundTheory_PAdicHodge_BCrisNewtonNorm
import Theorems.hex_1f.hex_6f.Thm_GroundTheory_PAdicHodge_WittTilt_gn_add_le
import Theorems.hex_82.hex_29.Thm_GroundTheory_PAdicHodge_WittTilt_gn_neg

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
open _root_.WittVector Laurent
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "K♭" => Tilt K NormedField.valuation (normInteger K) normInteger_integers p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "θ" => fontaineTheta (normInteger K) p
variable {ρ : ℝ}
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (z w : 𝔸) :
    gn K p ρ (z - w) ≤ max (gn K p ρ z) (gn K p ρ w) := by
  rw [sub_eq_add_neg, ← gn_neg hρ0 hρ1 w]
  exact gn_add_le hρ0 hρ1 z (-w)
end GroundTheory.PAdicHodge.WittTilt
