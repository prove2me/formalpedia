-- Prove2me | solution 1 for GroundTheory.PAdicHodge.thetaBDeRhamPlusField_toBDeRhamPlus_galAway
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:02:58.576288+00:00
-- url     : https://prove2.me/submissions/638b5cbc-e540-4d3f-bbbc-bea3964d01a8

import Mathlib
import Definitions.hex_9a.hex_c1.Def_GroundTheory_PAdicHodge_ThetaPlus
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Theorems.hex_34.hex_2e.Thm_GroundTheory_PAdicHodge_AInf_fontaineTheta_gal_smul
import Theorems.hex_28.hex_1b.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_thetaBDeRhamPlusField_wittToBDeRhamPlus
import Theorems.hex_c0.hex_fe.Thm_GroundTheory_PAdicHodge_galCp_apply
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
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger ℂ_[p]) p)
local notation "𝔸" => Localization.Away (p : WittVector p (PreTilt (normInteger ℂ_[p]) p))
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "J" => RingHom.ker (fontaineThetaInvertP (normInteger ℂ_[p]) p)
local notation "θ" => WittVector.fontaineTheta (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (a : 𝔸) :
    IsPerfectoidField.thetaBDeRhamPlusField p (toBDeRhamPlus 𝒪 p (galAway σ a)) =
      σ • IsPerfectoidField.thetaBDeRhamPlusField p (toBDeRhamPlus 𝒪 p a) := by
  have h : ((IsPerfectoidField.thetaBDeRhamPlusField p).comp ((toBDeRhamPlus 𝒪 p).comp (galAway σ))) =
      ((galCp σ : ℂ_[p] →+* ℂ_[p]).comp
        ((IsPerfectoidField.thetaBDeRhamPlusField p).comp (toBDeRhamPlus 𝒪 p))) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (p : 𝕎𝒪♭)) (RingHom.ext fun w => ?_)
    simp only [RingHom.comp_apply, galAway_algebraMap, RingHom.coe_coe, galCp_apply]
    change IsPerfectoidField.thetaBDeRhamPlusField p (wittToBDeRhamPlus 𝒪 p (σ • w)) =
      σ • IsPerfectoidField.thetaBDeRhamPlusField p (wittToBDeRhamPlus 𝒪 p w)
    rw [IsPerfectoidField.thetaBDeRhamPlusField_wittToBDeRhamPlus,
      IsPerfectoidField.thetaBDeRhamPlusField_wittToBDeRhamPlus, AInf.fontaineTheta_gal_smul]
  have h' := RingHom.congr_fun h a
  simp only [RingHom.comp_apply, RingHom.coe_coe, galCp_apply] at h'
  exact h'
end GroundTheory.PAdicHodge
