-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.resCirc_bcrisToAnn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:13:04.921705+00:00
-- url     : https://prove2.me/submissions/bfa6b715-2970-4cc6-a6c2-2b43ca140e2c

import Mathlib
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Definitions.hex_a5.hex_8c.Def_GroundTheory_PAdicHodge_WAFracGlue
import Definitions.hex_e0.hex_d9.Def_GroundTheory_PAdicHodge_WAFracFrobAnn
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_fa.hex_1c.Thm_GroundTheory_PAdicHodge_WAFrac_annRes_bcrisToAnn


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
variable (hσ : (p : ℝ)⁻¹ ≤ ((inRad p ρ1 : Set.Ioc (0 : ℝ) ρ1) : ℝ))
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (x : BCrisPlus ℂ_[p] p) :
    resCirc p ρ1 (bcrisToAnn hσ x) = bcrisToAnn (inv_p_le_circ ρ1 hσ) x := by
  rw [resCirc, annRes_bcrisToAnn]
end GroundTheory.PAdicHodge.WAFrac
