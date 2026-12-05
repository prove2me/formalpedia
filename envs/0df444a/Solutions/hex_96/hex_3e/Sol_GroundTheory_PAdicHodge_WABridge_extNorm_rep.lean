-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.extNorm_rep
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:43:28.874283+00:00
-- url     : https://prove2.me/submissions/77086156-6793-4c00-8e5c-d979ae955da5

import Mathlib
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Theorems.hex_20.hex_18.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_res
import Theorems.hex_c4.hex_ac.Thm_GroundTheory_PAdicHodge_WABridge_res_rep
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
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
theorem solution {x : (𝓣).RobbaTilde} (hx : x ∈ allRad p) (σ : Set.Ioo (0 : ℝ) 1)
    (r : Set.Ioc (0 : ℝ) σ) :
    (𝓣).extNorm σ r (rep hx σ) = tn hx ⟨r, r.2.1, lt_of_le_of_lt r.2.2 σ.2.2⟩ := by
  rw [tn, ← res_rep hx (ρ0 := σ) (ρ1 := ⟨r, r.2.1, lt_of_le_of_lt r.2.2 σ.2.2⟩) r.2.2,
    (𝓣).extNorm_res]
  rfl
