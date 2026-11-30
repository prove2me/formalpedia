-- Prove2me | solution 1 for GroundTheory.PAdicHodge.gal_smul_algClToBdR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:10:21.408229+00:00
-- url     : https://prove2.me/submissions/eadea6ce-18ef-42f3-a13d-890dca1db818

import Mathlib
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl
import Theorems.hex_fd.hex_ca.Thm_GroundTheory_PAdicHodge_thetaAlgHom_algClToBdR
import Theorems.hex_2b.hex_49.Thm_GroundTheory_PAdicHodge_eq_algClToBdR
import Theorems.hex_db.hex_17.Thm_GroundTheory_PAdicHodge_gal_smul_algebraMap_bdR
import Theorems.hex_c1.hex_b2.Thm_GroundTheory_PAdicHodge_galBdR_apply
import Theorems.hex_19.hex_66.Thm_GroundTheory_PAdicHodge_thetaAlgHom_apply
import Theorems.hex_27.hex_d4.Thm_GroundTheory_PAdicHodge_thetaBDeRhamPlusField_gal_smul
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
open IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (x : PadicAlgCl p) :
    σ • algClToBdR p x = algClToBdR p (σ x) := by
  let g : PadicAlgCl p →ₐ[ℚ_[p]] 𝔹 :=
    { toRingHom := ((galBdR σ⁻¹ : 𝔹 ≃+* 𝔹) : 𝔹 →+* 𝔹).comp
        (((algClToBdR p : PadicAlgCl p →ₐ[ℚ_[p]] 𝔹) : PadicAlgCl p →+* 𝔹).comp
          (σ : PadicAlgCl p →+* PadicAlgCl p))
      commutes' := fun q => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, galBdR_apply]
        rw [IsScalarTower.algebraMap_apply ℚ_[p] K (PadicAlgCl p), AlgEquiv.commutes,
          ← IsScalarTower.algebraMap_apply, AlgHom.commutes, gal_smul_algebraMap_bdR] }
  have hg : g = algClToBdR p := eq_algClToBdR p g fun y => by
    change thetaAlgHom p (σ⁻¹ • algClToBdR p (σ y)) = (y : ℂ_[p])
    rw [thetaAlgHom_apply, thetaBDeRhamPlusField_gal_smul, ← thetaAlgHom_apply,
      thetaAlgHom_algClToBdR, gal_smul_coe]
    congr 1
    change (σ⁻¹ * σ) y = y
    rw [inv_mul_cancel]
    rfl
  have h2 : σ⁻¹ • algClToBdR p (σ x) = algClToBdR p x := AlgHom.congr_fun hg x
  rw [← h2, smul_inv_smul]
end GroundTheory.PAdicHodge
