-- Prove2me | solution 1 for PI.NRL.tv_mem_NLam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:39:25.295246+00:00
-- url     : https://prove2.me/submissions/22324f8d-6b06-4265-91ef-a0b2d7ab3ecf

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_13.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_TvMapApply
import Definitions.hex_04.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ExistsMulEqOneAddSmulOfRowsGe
import Definitions.hex_f0.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ActsByFrameAct
import Theorems.hex_7e.hex_65.Thm_PI_NRL_tvMap_isom
import Theorems.hex_5e.hex_58.Thm_PI_NRL_tvMap_mem
import Theorems.hex_d7.hex_c8.Thm_PI_NRL_gmap_eq_iff
import Theorems.hex_46.hex_7e.Thm_PI_NRL_tvEquiv_apply
import Theorems.hex_48.hex_2e.Thm_PI_NRL_span_zero
import Theorems.hex_b3.hex_57.Thm_PI_NRL_e_mem_Xflag
import Theorems.hex_c2.hex_18.Thm_PI_NRL_e_mem_Xsp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c1.hex_e1.Thm_PI_NRL_tvMap_apply
import Theorems.hex_71.hex_73.Thm_PI_NRL_tvMap_comp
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
open scoped Classical
open PI PI.NRL
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {r : ℕ} {T : E}
namespace PI.NRL
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (hint : IntLat Λ) (F : LFlag S r T) (a : Fin r)
    (hea : F.fl.e a ∈ Λ) (v : S.V) (hv : v ∈ Λ) (hperp : ∀ i : Fin r, i ≤ a → S.hT v (F.fl.e i) = 0)
    (l : 𝓞 E) (hl : (l : E) + star (l : E) = -S.hT v v) (hee hev hve) :
    tvEquiv (F.fl.e a) v (l : E) hee hev hve ∈ NLam Λ F := by
  simp only [NLam, IsAutLam, Set.mem_setOf_eq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y
    exact tvMap_isom (F.fl.e a) v (l : E) hee hev hl x y
  · rw [gmap_eq_iff]
    refine ⟨fun y hy => tvMap_mem hint hea hv l hy, fun y hy => ?_⟩
    obtain ⟨ov, hov⟩ := hint v hv v hv
    refine ⟨tvMap (F.fl.e a) (-v) ((-ov - l : 𝓞 E) : E) y,
      tvMap_mem hint hea (Λ.neg_mem hv) (-ov - l) hy, ?_⟩
    have hc : ((-ov - l : 𝓞 E) : E) = -S.hT v v - (l : E) := by
      first
        | (rw [hov]; push_cast; ring)
        | (rw [hov]; push_cast)
        | simp [hov]
    have h := tvMap_comp (F.fl.e a) (-v) (-S.hT v v - (l : E)) (l : E) hee (by simp [hev])
      (by simp [hve]) y
    rw [neg_neg] at h
    have hz : -S.hT v v - (l : E) + S.hT (-v) (-v) + (l : E) = 0 := by
      simp only [map_neg, LinearMap.neg_apply, neg_neg]
      ring
    rw [tvEquiv_apply, hc, h, hz, mul_zero, zero_smul, add_zero]
  · intro j x hx
    have hex : S.hT (F.fl.e a) x = 0 :=
      span_zero (fun y hy => by
        obtain ⟨i, _, rfl⟩ := hy
        exact F.fl.e_iso a i) hx
    rw [tvEquiv_apply, tvMap_apply, hex, zero_smul, sub_zero, mul_zero, zero_smul, add_zero,
      add_sub_cancel_left]
    by_cases haj : a.val < j
    · exact Submodule.smul_mem _ _ (e_mem_Xflag F a j haj)
    · have hvx : S.hT v x = 0 :=
        span_zero (φ := S.hT v) (fun y hy => by
          obtain ⟨i, hi, rfl⟩ := hy
          have hi' : i.val < j + 1 := hi
          exact hperp i (by rw [Fin.le_def]; omega)) hx
      rw [hvx, zero_smul]
      exact Submodule.zero_mem _
  · intro x hx
    simp only [orth, Submodule.mem_iInf, LinearMap.mem_ker] at hx
    have hex : S.hT (F.fl.e a) x = 0 := hx _ (e_mem_Xsp F a)
    rw [tvEquiv_apply, tvMap_apply, hex, zero_smul, sub_zero, mul_zero, zero_smul, add_zero,
      add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (e_mem_Xsp F a)
end PI.NRL
