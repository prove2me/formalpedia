-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.bcrisToAnn_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:21:49.734352+00:00
-- url     : https://prove2.me/submissions/97bcaca5-789f-4d9b-9d35-1ec9c8b00f9d

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Theorems.hex_d0.hex_0d.Thm_GroundTheory_PAdicHodge_WAFrac_annNorm_bcrisToAnn_pos
import Theorems.hex_b0.hex_13.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_zero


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
theorem _root_.solution : Function.Injective (bcrisToAnn (ρ0 := ρ0) (σ0 := σ0) hσ) := by
  intro x y hxy
  by_contra hne
  have := annNorm_bcrisToAnn_pos hσ (sub_ne_zero.2 hne) (annIn ρ0 σ0)
  rw [map_sub, hxy, sub_self, (𝓣).annNorm_zero] at this
  exact lt_irrefl _ this
end GroundTheory.PAdicHodge.WAFrac
