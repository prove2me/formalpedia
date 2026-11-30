-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.id_scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:21:31.847588+00:00
-- url     : https://prove2.me/submissions/61709723-bfba-492f-8fad-6a417f443fcd

import Definitions.hex_18.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_UnitriangularFrameLift
import Definitions.hex_52.hex_b0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdScal
import Theorems.hex_e9.hex_ea.Thm_Formalism_MainNotions_BridgeLemma_scal_Xa_succ
import Theorems.hex_88.hex_16.Thm_Formalism_MainNotions_BridgeLemma_scal_e_notMem
import Theorems.hex_c1.hex_90.Thm_Formalism_MainNotions_BridgeLemma_scal_step
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_2b.hex_1e.Thm_Formalism_MainNotions_BridgeLemma_geo_X_X
import Theorems.hex_41.hex_8d.Thm_Formalism_MainNotions_BridgeLemma_geo_Xa_le_X
import Theorems.hex_ce.hex_19.Thm_Formalism_MainNotions_BridgeLemma_geo_e_mem_Xa
import Theorems.hex_12.hex_65.Thm_Formalism_MainNotions_BridgeLemma_geo_fvec_X
import Theorems.hex_7b.hex_41.Thm_Formalism_MainNotions_BridgeLemma_geo_fvec_cast
import Theorems.hex_e2.hex_e3.Thm_Formalism_MainNotions_BridgeLemma_geo_fvec_last
import Theorems.hex_f7.hex_cd.Thm_Formalism_MainNotions_BridgeLemma_tie_X_eq_Xa
import Theorems.hex_4b.hex_12.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_symm_zero
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Formalism.BasicNotions Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals Module
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution : EqualFlagsScalar := by
  intro K E _ _ _ _ _ S r T F F' hT0 htr hXa hXp hrel
  have hX : F'.X = F.X := by rw [tie_X_eq_Xa, tie_X_eq_Xa, hXa]
  have h1 : ∀ p : Fin (r + 1), ∃ c : E, F'.fvec p - c • F.fvec p ∈ F.Xa p.val := by
    intro p
    refine Fin.lastCases ?_ (fun a => ?_) p
    · rw [geo_fvec_last, geo_fvec_last]
      have hz : F'.z ∈ F.Xplus := by
        rw [← hXp]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      refine ⟨c, ?_⟩
      rw [← hxy, add_sub_cancel_right, Fin.val_last, ← tie_X_eq_Xa]
      exact hx
    · rw [geo_fvec_cast, geo_fvec_cast]
      exact scal_Xa_succ F a _ (by rw [← hXa]; exact geo_e_mem_Xa F' a _ (Nat.lt_succ_self _))
  choose cs hcs using h1
  have hfn : ∀ i : Fin r, F.fvec i.succ ∉ F.Xa (i.val + 1) := by
    intro i h
    by_cases hi : i.val + 1 < r
    · have e : i.succ = Fin.castSucc ⟨i.val + 1, hi⟩ := Fin.ext rfl
      rw [e, geo_fvec_cast] at h
      exact scal_e_notMem F ⟨i.val + 1, hi⟩ h
    · have e : i.succ = Fin.last r := Fin.ext (by rw [Fin.val_succ, Fin.val_last]; have := i.isLt; omega)
      rw [e, geo_fvec_last] at h
      have hzX := geo_Xa_le_X F _ h
      have h0 := geo_X_X F _ _ hzX hzX
      rw [F.z_norm] at h0
      exact hT0 (neg_eq_zero.1 h0)
  have hstep := scal_step K F F' htr hXa hrel cs hcs hfn
  have hall : ∀ p : Fin (r + 1), cs p = cs 0 := by
    intro p
    induction p using Fin.induction with
    | zero => rfl
    | succ i ih => exact (hstep i).trans ih
  have hc : ∀ p, cs p = cs (Fin.last r) := fun p => (hall p).trans (hall _).symm
  have hzc : F'.z - cs (Fin.last r) • F.z ∈ F.X := by
    have := hcs (Fin.last r)
    rw [geo_fvec_last, geo_fvec_last, Fin.val_last, ← tie_X_eq_Xa] at this
    exact this
  refine ⟨cs (Fin.last r), ?_, fun a => ?_, hzc⟩
  · set c := cs (Fin.last r) with hcdef
    set x := F'.z - c • F.z with hx
    have hz' : F'.z = c • F.z + x := by rw [hx]; abel
    have hzx : S.hT F.z x = 0 := by
      have := geo_fvec_X F x hzc (Fin.last r)
      rwa [geo_fvec_last] at this
    have hxz : S.hT x F.z = 0 := Formalism.MainNotions.LatticeGluingRadicals.p_symm_zero S hzx
    have hxx : S.hT x x = 0 := geo_X_X F _ _ hzc hzc
    have hn := F'.z_norm
    rw [hz'] at hn
    simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, hzx, hxz, hxx,
      F.z_norm, mul_zero, add_zero, starRingEnd_apply] at hn
    have : (c * star c) * T = 1 * T := by linear_combination -hn
    exact mul_right_cancel₀ hT0 this
  · have := hcs a.castSucc
    rw [geo_fvec_cast, geo_fvec_cast, hc] at this
    exact this
end Formalism.MainNotions.BridgeLemma
