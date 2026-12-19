-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.annNorm_frobCirc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:09:16.449795+00:00
-- url     : https://prove2.me/submissions/7d1556ef-1999-439d-a200-0db8b0f6bce5

import Mathlib
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Definitions.hex_a5.hex_8c.Def_GroundTheory_PAdicHodge_WAFracGlue
import Definitions.hex_e0.hex_d9.Def_GroundTheory_PAdicHodge_WAFracFrobAnn
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_9c.hex_10.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_annNorm_annFrob
import Theorems.hex_70.hex_83.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_annRes
import Theorems.hex_77.hex_9c.Thm_GroundTheory_PAdicHodge_TeichLift_coe_annRadOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_annRadOf



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable (p) (ρ1 : Set.Ioo (0 : ℝ) 1)
variable {p}
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (x : (𝓣).Ann ρ1 (inRad p ρ1)) :
    (𝓣).annNorm _ _ (circRad p ρ1) (frobCirc p ρ1 x) =
      (𝓣).annNorm ρ1 (inRad p ρ1) (annOut ρ1 (inRad p ρ1)) x ^ p := by
  rw [frobCirc, RingHom.comp_apply, (𝓣).annNorm_annRes]
  have e : annRadOf (le_refl ((circ p ρ1 : Set.Ioo (0 : ℝ) 1) : ℝ)) (powRad_inRad_le p ρ1) (circRad p ρ1) =
      (𝔽).annPowRad (annOut ρ1 (inRad p ρ1)) := by
    apply Subtype.ext
    rw [coe_annRadOf, TeichLift.TeichFrob.coe_annPowRad, frob_a, pow_one, coe_annOut, coe_annIn,
      coe_topRad_circ]
  rw [e, TeichLift.TeichFrob.annNorm_annFrob, frob_a, pow_one]
end GroundTheory.PAdicHodge.WAFrac
