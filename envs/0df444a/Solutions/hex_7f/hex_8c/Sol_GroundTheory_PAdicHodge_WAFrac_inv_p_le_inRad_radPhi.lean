-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.inv_p_le_inRad_radPhi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:10:19.451186+00:00
-- url     : https://prove2.me/submissions/5c4acac9-63b4-4693-a6d5-172250dd2c9e

import Mathlib
import Definitions.hex_e0.hex_d9.Def_GroundTheory_PAdicHodge_WAFracFrobAnn
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Definitions.hex_f6.hex_6a.Def_GroundTheory_PAdicHodge_WAFracHelp
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob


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
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution : (p : ℝ)⁻¹ ≤ ((inRad p (radPhi (p := p)) : Set.Ioc (0 : ℝ) _) : ℝ) := by
  have e : ((inRad p (radPhi (p := p)) : Set.Ioc (0 : ℝ) _) : ℝ) = rhoMid p :=
    congrArg Subtype.val ((𝔽).powRadius_rootRadius (rhoMid p))
  rw [e]; exact inv_p_lt_rhoMid.le
end GroundTheory.PAdicHodge.WAFrac
