-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.phiPlus_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:21:51.167392+00:00
-- url     : https://prove2.me/submissions/c4019378-120e-499a-ab9f-66f3952b347b

import Mathlib
import Definitions.hex_e0.hex_d9.Def_GroundTheory_PAdicHodge_WAFracFrobAnn
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Definitions.hex_f6.hex_6a.Def_GroundTheory_PAdicHodge_WAFracHelp
import Theorems.hex_7f.hex_8c.Thm_GroundTheory_PAdicHodge_WAFrac_inv_p_le_inRad_radPhi
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_b0.hex_13.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_zero
import Theorems.hex_d0.hex_0d.Thm_GroundTheory_PAdicHodge_WAFrac_annNorm_bcrisToAnn_pos
import Theorems.hex_4e.hex_83.Thm_GroundTheory_PAdicHodge_WAFrac_annNorm_frobCirc
import Theorems.hex_09.hex_24.Thm_GroundTheory_PAdicHodge_WAFrac_frobCirc_bcrisToAnn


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
theorem _root_.solution : Function.Injective (phiPlus ℂ_[p] p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have hσ := inv_p_le_inRad_radPhi (p := p)
  have h1 := annNorm_bcrisToAnn_pos hσ hx0 (annOut _ _)
  have h2 := annNorm_frobCirc (radPhi (p := p)) (bcrisToAnn hσ x)
  rw [frobCirc_bcrisToAnn _ hσ, hx, map_zero, (𝓣).annNorm_zero] at h2
  have := pow_pos h1 p
  linarith
end GroundTheory.PAdicHodge.WAFrac
