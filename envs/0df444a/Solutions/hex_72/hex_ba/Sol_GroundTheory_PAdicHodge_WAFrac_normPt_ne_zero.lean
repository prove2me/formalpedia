-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.normPt_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:04:48.671841+00:00
-- url     : https://prove2.me/submissions/1f2ca9af-b5e0-47cb-8c68-f81f29a5cce3

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit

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
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace WAEval WAPeriodT WABridge Filter
  Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (P : (𝓣).Pt) : (𝓣).normPt P.2 ≠ 0 := by
  intro h
  have := (𝓣).one_le_norm_normPtExt (ρ0 := rhoMid p) P (topRad _)
  rw [normPtExt, show (⟨(𝓣).normPt P.2, (𝓣).normPt_mem_Econ P.2 (rhoMid p)⟩ : (𝓣).Econ (rhoMid p)) = 0
    from Subtype.ext h, Completion.coe_zero, extNorm_zero] at this
  linarith
end GroundTheory.PAdicHodge.WAFrac
