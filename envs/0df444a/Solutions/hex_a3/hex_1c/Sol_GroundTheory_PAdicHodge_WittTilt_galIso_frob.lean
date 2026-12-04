-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.galIso_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:05:54.447997+00:00
-- url     : https://prove2.me/submissions/961535e8-71b8-4f84-ad17-15737733b215

import Mathlib
import Definitions.hex_ff.hex_5f.Def_GroundTheory_PAdicHodge_BCrisNewtonLift
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Theorems.hex_a5.hex_de.Thm_GroundTheory_PAdicHodge_AInf_gal_smul_frobeniusEquiv
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_d5.hex_ea.Thm_GroundTheory_PAdicHodge_PhiGamma_gal_smul_frobeniusEquiv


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
open GroundTheory.PAdicHodge.WittTilt
open _root_.WittVector
open PhiGamma
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (x : WC p) :
    (galIso σ).ψ ((frob ℂ_[p] p).φ x) = (frob ℂ_[p] p).φ ((galIso σ).ψ x) :=
  gal_smul_frobeniusEquiv σ x
end GroundTheory.PAdicHodge.WittTilt
