-- Prove2me | solution 1 for GroundTheory.PAdicHodge.EigenWitt.eq_of_untiltC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:54:50.553574+00:00
-- url     : https://prove2.me/submissions/f6d562a8-47ba-443f-be76-4a8cf4af5410

import Mathlib
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_33.hex_82.Def_GroundTheory_PAdicHodge_LocalBridge
import Definitions.hex_28.hex_50.Def_GroundTheory_PAdicHodge_UnramifiedACris
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_b9.hex_42.Def_GroundTheory_LocalFields_WeilGroupDefs
import Definitions.hex_5e.hex_9b.Def_GroundTheory_PAdicHodge_BCrisEigenFrob
import Theorems.hex_1e.hex_c0.Thm_GroundTheory_PAdicHodge_EigenWitt_untiltC_pow
import Theorems.hex_b3.hex_2f.Thm_GroundTheory_PAdicHodge_EigenWitt_norm_natCast_p_lt_one
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_e5.hex_3a.Thm_GroundTheory_LocalField_WeilGroup_coe_inertiaEquiv_apply
import Theorems.hex_91.hex_9d.Thm_GroundTheory_LocalField_WeilGroup_toGal_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
import Theorems.hex_7e.hex_51.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_untilt_eq_zero_iff
import Theorems.hex_f5.hex_08.Thm_GroundTheory_PAdicHodge_norm_natCast_p_lt_one
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.WeilGroup.coe_inertiaEquiv_apply
attribute [local simp] GroundTheory.LocalField.WeilGroup.toGal_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.EigenWitt
open Polynomial GroundTheory.LocalField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.EigenWitt
theorem _root_.solution {x y : 𝒪♭} {n : ℕ} (hn : 0 < n) (hx : x ^ p ^ n = x) (hy : y ^ p ^ n = y)
    (h : untiltC x = untiltC y) : x = y := by
  set z := x - y with hz
  have hzp : z ^ p ^ n = z := by rw [hz, sub_pow_char_pow, hx, hy]
  have hsum := norm_untilt_add_sub_le (K := ℂ_[p]) (p := p) z y
  have hzy : z + y = x := by rw [hz, sub_add_cancel]
  rw [hzy] at hsum
  have e : ((PreTilt.untilt x : normInteger ℂ_[p]) : ℂ_[p]) -
      (((PreTilt.untilt z : normInteger ℂ_[p]) : ℂ_[p]) +
        ((PreTilt.untilt y : normInteger ℂ_[p]) : ℂ_[p])) = -untiltC z := by
    simp only [untiltC] at h ⊢
    rw [h]
    ring
  rw [e, norm_neg] at hsum
  have hpow : ‖untiltC z‖ ^ p ^ n = ‖untiltC z‖ := by rw [← norm_pow, ← untiltC_pow, hzp]
  have hz0 : untiltC z = 0 := by
    by_contra hne
    have hpos : 0 < ‖untiltC z‖ := norm_pos_iff.2 hne
    have hpn : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp.out.one_lt
    have h1 : ‖untiltC z‖ = 1 := by
      rcases lt_trichotomy ‖untiltC z‖ 1 with hlt | heq | hgt
      · have : ‖untiltC z‖ ^ p ^ n < ‖untiltC z‖ ^ 1 := pow_lt_pow_right_of_lt_one₀ hpos hlt hpn
        rw [pow_one, hpow] at this
        exact absurd this (lt_irrefl _)
      · exact heq
      · have : ‖untiltC z‖ ^ 1 < ‖untiltC z‖ ^ p ^ n := pow_lt_pow_right₀ hgt hpn
        rw [pow_one, hpow] at this
        exact absurd this (lt_irrefl _)
    rw [h1] at hsum
    exact absurd (lt_of_le_of_lt hsum norm_natCast_p_lt_one) (lt_irrefl _)
  have hz' : z = 0 := (untilt_eq_zero_iff (K := ℂ_[p])).1 hz0
  exact sub_eq_zero.1 hz'
end GroundTheory.PAdicHodge.EigenWitt
