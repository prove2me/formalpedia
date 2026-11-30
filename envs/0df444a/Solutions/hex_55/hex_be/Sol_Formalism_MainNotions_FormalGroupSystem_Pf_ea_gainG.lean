-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_gainG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:27:41.695615+00:00
-- url     : https://prove2.me/submissions/94d7491c-91fc-4530-931d-7a2ed3a0def3

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Definitions.hex_96.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GainOfCapacityLoss
import Theorems.hex_ad.hex_7e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_eS_val
import Theorems.hex_b6.hex_8b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_eS_posAdd
import Theorems.hex_fd.hex_ae.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_sum_tT
import Theorems.hex_28.hex_c7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_alG_R
import Theorems.hex_ea.hex_67.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_capG_R
import Theorems.hex_c0.hex_40.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_deLoss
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
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {n' k1 : ℕ} {p t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ}
  {lam0 : Fin n' → Fin (k1 + 1) → ℤ} {w : ℕ → Fin n' → ℤ} {ν : ℕ} [NeZero ν] (hn : n' = 2 * ν)
variable (h : Std p n' k1 t m c r TT a b lam0 w) {J : ℕ} (hJ1 : 1 ≤ J) (hJ : J ≤ m)
include h hJ1 hJ
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution :
    Formalism.GrowthSums.gainG (p : ℝ) (ea_tT hn TT) (Formalism.InvariantFactorPaths.G7.oddT (ea_tT hn TT))
      (fun s => (Formalism.InvariantFactorPaths.G7.alG (ea_tT hn TT) (ea_cN hn t lam0 w J) (ea_hT hn t lam0 w J) s : ℝ))
      (fun s => (Formalism.InvariantFactorPaths.G7.capG (ea_tT hn TT) (ea_cN hn t lam0 w J) (ea_hT hn t lam0 w J) s : ℝ))
      (Formalism.InvariantFactorPaths.G7.deLoss p (NN k1 t (J - 1)) (NN k1 t J) (ea_tT hn TT)
        (Formalism.InvariantFactorPaths.G7.alG (ea_tT hn TT) (ea_cN hn t lam0 w J) (ea_hT hn t lam0 w J))
        (Formalism.InvariantFactorPaths.G7.lsG (ea_tT hn TT) (ea_cN hn t lam0 w J) (ea_hT hn t lam0 w J))) = gB p t TT lam0 w J := by
  have hodd : Formalism.InvariantFactorPaths.G7.oddT (ea_tT hn TT) = (TT.filter fun s => IsOddPos s).map (ea_eS hn).toEmbedding := by
    unfold Formalism.InvariantFactorPaths.G7.oddT ea_tT
    rw [Finset.filter_map]
    congr 1
    ext s
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Function.comp_apply, Equiv.coe_toEmbedding, ea_eS_val]
    exact Iff.rfl
  have hg : Formalism.GrowthSums.gamP (p : ℝ) = gam p := by
    unfold Formalism.GrowthSums.gamP Formalism.GrowthSums.rhoP gam; ring
  unfold Formalism.GrowthSums.gainG gB
  rw [ea_deLoss hn h hJ1 hJ, ea_sum_tT hn, hodd, Finset.sum_map, hg]
  simp only [Equiv.coe_toEmbedding, ← ea_eS_posAdd hn, ea_alG_R hn h hJ1 hJ, ea_capG_R hn h hJ1 hJ,
    Equiv.symm_apply_apply]
end Formalism.MainNotions.FormalGroupSystem.Pf
