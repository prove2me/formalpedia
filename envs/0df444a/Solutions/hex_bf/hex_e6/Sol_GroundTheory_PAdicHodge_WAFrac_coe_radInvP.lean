-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.coe_radInvP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:08:13.987113+00:00
-- url     : https://prove2.me/submissions/06043138-6d74-4a81-8fd3-a1eb1f68d58e

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig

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
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
variable {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
variable (hσ : (p : ℝ)⁻¹ ≤ σ0)
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution : ((radInvP hσ : Set.Ioc (0 : ℝ) ρ0) : ℝ) = (p : ℝ)⁻¹ := rfl
end GroundTheory.PAdicHodge.WAFrac
