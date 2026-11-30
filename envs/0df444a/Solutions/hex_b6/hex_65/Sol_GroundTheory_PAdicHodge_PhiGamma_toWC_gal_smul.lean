-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiGamma.toWC_gal_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:22:30.669042+00:00
-- url     : https://prove2.me/submissions/0a30fbf4-1098-4ee8-afa0-868638f302a3

import Mathlib
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_63.hex_d7.Def_GroundTheory_PAdicHodge_AInfXi
import Definitions.hex_0f.hex_44.Def_GroundTheory_PAdicHodge_TiltAlgClosed
import Definitions.hex_40.hex_f7.Def_GroundTheory_PAdicHodge_TiltAlgebra
import Definitions.hex_fd.hex_39.Def_GroundTheory_PAdicHodge_TateCpTwist
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase
import Theorems.hex_c0.hex_91.Thm_GroundTheory_PAdicHodge_PhiGamma_toWC_coeff
import Theorems.hex_a0.hex_0e.Thm_GroundTheory_PAdicHodge_PhiGamma_gal_smul_algebraMap_ob
import Theorems.hex_2f.hex_6a.Thm_GroundTheory_PAdicHodge_PhiGamma_gal_smul_wc_coeff
import Theorems.hex_10.hex_42.Thm_GroundTheory_PAdicHodge_AInf_gal_smul_coeff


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
open WittVector
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.PhiGamma
variable (p : ℕ) [hp : Fact p.Prime]
variable {p} {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.PhiGamma
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (x : AInf ℂ_[p] p) :
    toWC p (σ • x) = σ • toWC p x := by
  ext n
  rw [toWC_coeff, gal_smul_wc_coeff, toWC_coeff, AInf.gal_smul_coeff, gal_smul_algebraMap_ob]
  rfl
end GroundTheory.PAdicHodge.PhiGamma
