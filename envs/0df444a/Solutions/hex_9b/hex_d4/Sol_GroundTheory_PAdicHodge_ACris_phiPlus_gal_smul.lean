-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.phiPlus_gal_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:05:42.651123+00:00
-- url     : https://prove2.me/submissions/4402cf47-5fe4-4b8c-8bcb-73e05d3329f9

import Mathlib
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Theorems.hex_76.hex_8c.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_def
import Theorems.hex_e5.hex_35.Thm_GroundTheory_PAdicHodge_ACris_phi_gal_smul
import Theorems.hex_e4.hex_c4.Thm_GroundTheory_PAdicHodge_AInf_gal_smul_def
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option maxHeartbeats 4000000
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (x : BCrisPlus ℂ_[p] p) :
    phiPlus ℂ_[p] p (σ • x) = σ • phiPlus ℂ_[p] p x := by
  have h : (phiPlus ℂ_[p] p).comp (galPlus σ) = (galPlus σ).comp (phiPlus ℂ_[p] p) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : ACris ℂ_[p] p))
    ext y
    simp only [RingHom.comp_apply]
    rw [galPlus_algebraMap, phiPlus_algebraMap, phiPlus_algebraMap, galPlus_algebraMap,
      ← gal_smul_def, ← gal_smul_def, phi_gal_smul]
  exact congrArg (fun f => f x) h
end GroundTheory.PAdicHodge.ACris
