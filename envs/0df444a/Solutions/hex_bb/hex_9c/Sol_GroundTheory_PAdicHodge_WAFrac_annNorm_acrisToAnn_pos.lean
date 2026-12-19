-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.annNorm_acrisToAnn_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:18:43.390483+00:00
-- url     : https://prove2.me/submissions/54950745-1152-4b1e-94af-69f7c6004f6d

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Theorems.hex_4a.hex_ba.Thm_GroundTheory_PAdicHodge_WAFrac_annRes_acrisToAnn
import Theorems.hex_cf.hex_ce.Thm_GroundTheory_PAdicHodge_WAFrac_radInvP_le
import Theorems.hex_54.hex_4b.Thm_GroundTheory_PAdicHodge_WAFrac_annNorm_acrisToAnn_pos_big
import Theorems.hex_70.hex_83.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_annRes
import Theorems.hex_1a.hex_21.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_pos_of_annIn_pos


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
theorem _root_.solution {a : ACris ℂ_[p] p} (ha : a ≠ 0) (r : AnnRad ρ0 σ0) :
    0 < (𝓣).annNorm ρ0 σ0 r (acrisToAnn hσ a) := by
  have hbig := (𝓣).annNorm_pos_of_annIn_pos (annNorm_acrisToAnn_pos_big hσ ha)
    (annRadOf (le_refl (ρ0 : ℝ)) (radInvP_le hσ) r)
  have hres := annRes_acrisToAnn (le_refl (ρ0 : ℝ)) (radInvP_le hσ) (le_refl _) a
  have hn := (𝓣).annNorm_annRes (le_refl (ρ0 : ℝ)) (radInvP_le hσ) r (acrisToAnn (le_refl _) a)
  rw [hres] at hn
  rw [← hn] at hbig
  exact hbig
end GroundTheory.PAdicHodge.WAFrac
