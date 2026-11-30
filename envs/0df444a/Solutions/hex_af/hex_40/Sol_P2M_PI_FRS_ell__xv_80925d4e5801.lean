-- Prove2me | solution 1 for P2M_PI_FRS_ell__xv_80925d4e5801
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:03:19.588612+00:00
-- url     : https://prove2.me/submissions/10b25dcf-95b0-45b4-87f4-c0cd3cbdccbd

import Mathlib
import Definitions.hex_8b.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CNeZeroOfSame
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_f1.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_XvMemLieN
import Theorems.hex_0b.hex_a8.Thm_PI_FRS_xv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c3.hex_97.Thm_PI_FRS_X_eq_of_same
import Theorems.hex_96.hex_a3.Thm_PI_FRS_Xa_eq_of_same
import Theorems.hex_be.hex_35.Thm_PI_FRS_Xa_mono
import Theorems.hex_b5.hex_de.Thm_PI_FRS_e_mem_Xa
import Theorems.hex_9f.hex_b7.Thm_PI_FRS_fe_mem_X
import Theorems.hex_60.hex_dc.Thm_PI_FRS_fvec_castSucc
import Theorems.hex_e9.hex_47.Thm_PI_FRS_fvec_mem_Xa
import Theorems.hex_0b.hex_2b.Thm_PI_FRS_hT_X_fvec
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
open PI PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.IdCell
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace PI.FRS
theorem _root_.solution (hA : CoefAdd) (hS : CoefSmul) (hE : CoefE) (hL : CoefLow)
    (F : FlagG S r T) (F' : FlagG S r T') (c : Fin (r + 1) → E) (hs : SameFlag F F' c)
    (i : Fin r) (v : S.V) (hv : ∀ y ∈ F.Xa (i.val + 1), S.hT v y = 0) :
    F'.ell (xv S (F.e i) v) * c i.castSucc = c i.succ * S.hT v (F.fvec i.succ) := by
  have hXa := Xa_eq_of_same F F' c hs
  have hX := X_eq_of_same F F' c hs
  have heX' : F.e i ∈ F'.X := hX ▸ fe_mem_X F i
  have hir := i.2
  have hcoef : c i.castSucc * F'.coefX (F.e i) i = 1 := by
    have hsi := hs i.castSucc
    rw [fvec_castSucc, fvec_castSucc, Fin.val_castSucc] at hsi
    have hsi' : F'.e i + (-c i.castSucc) • F.e i ∈ F'.Xa i.val := by
      rw [neg_smul, ← sub_eq_add_neg, hXa i.val (by omega)]
      exact hsi
    have h0 := hL E S r T' F' i.val _ i hsi' le_rfl
    rw [hA E S r T' F' _ _ i (fe_mem_X F' i) (Submodule.smul_mem _ _ heX'),
      hS E S r T' F' _ _ i heX', hE E S r T' F' i i, if_pos rfl] at h0
    linear_combination -h0
  have hterm : ∀ k : Fin r, F'.coefX (xv S (F.e i) v (F'.fvec k.succ)) k =
      S.hT v (F'.fvec k.succ) * F'.coefX (F.e i) k := by
    intro k
    rw [xv_apply, hT_X_fvec F' heX', zero_smul, sub_zero, hS E S r T' F' _ _ k heX']
  have hzero : ∀ k : Fin r, k ≠ i → S.hT v (F'.fvec k.succ) * F'.coefX (F.e i) k = 0 := by
    intro k hk
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with h | h
    · have hm : (k.succ).val < r := by rw [Fin.val_succ]; omega
      have hmem : F'.fvec k.succ ∈ F'.Xa (k.val + 1 + 1) := by
        have := fvec_mem_Xa F' k.succ hm
        rwa [Fin.val_succ] at this
      rw [hXa (k.val + 1 + 1) (by omega)] at hmem
      rw [hv _ (Xa_mono F (show k.val + 1 + 1 ≤ i.val + 1 by omega) hmem), zero_mul]
    · have hmem : F.e i ∈ F'.Xa (i.val + 1) := by
        rw [hXa (i.val + 1) (by omega)]
        exact e_mem_Xa F (by omega)
      rw [hL E S r T' F' (i.val + 1) _ k hmem (by omega), mul_zero]
  unfold FlagG.ell
  simp only [hterm]
  rw [Finset.sum_eq_single i (fun k _ hk => hzero k hk) (fun h => absurd (Finset.mem_univ i) h)]
  have hsucc : S.hT v (F'.fvec i.succ) = c i.succ * S.hT v (F.fvec i.succ) := by
    have h := hs i.succ
    rw [Fin.val_succ] at h
    have h2 := hv _ h
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
    exact h2
  rw [hsucc]
  linear_combination (c i.succ * S.hT v (F.fvec i.succ)) * hcoef
end PI.FRS
