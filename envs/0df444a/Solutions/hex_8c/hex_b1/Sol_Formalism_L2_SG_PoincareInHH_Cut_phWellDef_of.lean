-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.phWellDef_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:01:52.743161+00:00
-- url     : https://prove2.me/submissions/1708f670-b7f8-4736-bf96-02b9d9e4eaf6

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Theorems.hex_e2.hex_72.Thm_Formalism_L2_SG_PoincareInHH_Cut_col_equiv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hN : NfinGroup X u) (hC : NfinConj X u) (hL : LevelDec X u) :
    PhWellDef X u hK := by
  intro T yinf yf n n' k k' h h' hd hd'
  obtain ⟨hn, hk, hy⟩ := hd
  obtain ⟨hn', hk', hy'⟩ := hd'
  have hn'i : n'⁻¹ ∈ X.NfinU u := hN.2 n' hn'
  have hq : n'⁻¹ * n ∈ X.NfinU u := (hN.1 _ hn'i _ hn).1
  have hpq : X.psiFinU u (n'⁻¹ * n) = X.psiFinU u n'⁻¹ * X.psiFinU u n := (hN.1 _ hn'i _ hn).2
  have hp1 : X.psiFinU u (n' * n'⁻¹) = X.psiFinU u n' * X.psiFinU u n'⁻¹ := (hN.1 _ hn' _ hn'i).2
  have hone : (1 : X.B.I.Gf) ∈ X.NfinU u := by simpa using (hN.1 _ hn _ (hN.2 n hn)).1
  have hpn : X.psiFinU u (n * 1) = X.psiFinU u n * X.psiFinU u 1 := (hN.1 _ hn _ hone).2
  rw [mul_inv_cancel] at hp1
  rw [mul_one] at hpn
  have hc := hC h'⁻¹ (n'⁻¹ * n) hq
  have key : (X.xu u)⁻¹ * (((h'⁻¹ : Hfin X u) : X.B.I.Gf) * (n'⁻¹ * n) *
      ((h'⁻¹ : Hfin X u) : X.B.I.Gf)⁻¹ * ((h'⁻¹ * h : Hfin X u) : X.B.I.Gf)) * X.xu u = k' * k⁻¹ := by
    have e : n * (h : X.B.I.Gf) * X.xu u * k = n' * (h' : X.B.I.Gf) * X.xu u * k' := hy.symm.trans hy'
    have e2 : n = n' * (h' : X.B.I.Gf) * X.xu u * k' * k⁻¹ * (X.xu u)⁻¹ * (h : X.B.I.Gf)⁻¹ := by
      rw [← e]
      group
    simp only [Subgroup.coe_inv, Subgroup.coe_mul, inv_inv]
    rw [e2]
    group
  have hl := hL _ hc.1 (h'⁻¹ * h) (by rw [key]; exact hK.2.1 _ hk' _ (hK.2.2.1 _ hk))
  have h2 : X.chi2 (k' * k⁻¹) = X.psiFinU u n'⁻¹ * X.psiFinU u n *
      X.chi2 ((X.xu u)⁻¹ * ((h'⁻¹ * h : Hfin X u) : X.B.I.Gf) * X.xu u) := by
    rw [← key, hl.2, hc.2, hpq]
  have hce : (T : X.Vpi u →ₗ[ℂ] (Hinf X u × Hfin X u → ℂ)) (X.Wu u yinf) (1, h) =
      X.chi2 ((X.xu u)⁻¹ * ((h'⁻¹ * h : Hfin X u) : X.B.I.Gf) * X.xu u) *
        (T : X.Vpi u →ₗ[ℂ] (Hinf X u × Hfin X u → ℂ)) (X.Wu u yinf) (1, h') := by
    have := col_equiv X u hK T (X.Wu u yinf) h' ⟨h'⁻¹ * h, hl.1⟩
    rw [show h' * ((⟨h'⁻¹ * h, hl.1⟩ : Ku X u hK) : Hfin X u) = h from mul_inv_cancel_left h' h] at this
    exact this
  have hk2 : X.chi2 k' = X.chi2 (k' * k⁻¹) * X.chi2 k := by
    rw [← hK.2.2.2.1 _ (hK.2.1 _ hk' _ (hK.2.2.1 _ hk)) _ hk, inv_mul_cancel_right]
  have hs : X.psiFinU u n * X.chi2 k *
      X.chi2 ((X.xu u)⁻¹ * ((h'⁻¹ * h : Hfin X u) : X.B.I.Gf) * X.xu u) =
      X.psiFinU u n' * X.chi2 k' := by
    rw [hk2, h2]
    linear_combination (X.chi2 k * X.chi2 ((X.xu u)⁻¹ * ((h'⁻¹ * h : Hfin X u) : X.B.I.Gf) * X.xu u)) * hpn +
      (X.psiFinU u n * X.chi2 ((X.xu u)⁻¹ * ((h'⁻¹ * h : Hfin X u) : X.B.I.Gf) * X.xu u) * X.chi2 k) * hp1
  simp only [phVal]
  rw [hce, ← hs]
  ring
end Formalism.L2.SG.PoincareInHH.Cut
