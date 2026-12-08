-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.FacSys.liftable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T17:07:08.196055+00:00
-- url     : https://prove2.me/submissions/49bcae5f-76de-4a66-8824-bd9ba919b062

import Definitions.hex_3c.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestRawTail1Of
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
import Theorems.hex_1c.hex_5c.Thm_Formalism_MainNotions_ColumnSystems_Pf_tail_of_wj
import Theorems.hex_ae.hex_d3.Thm_Formalism_MainNotions_ColumnSystems_Pf_tail_of_ssg
import Theorems.hex_ef.hex_0d.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_pow
import Theorems.hex_78.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_prod
import Theorems.hex_4a.hex_e3.Thm_Formalism_MainNotions_ColumnSystems_Pf_inWj_div
import Theorems.hex_f9.hex_be.Thm_Formalism_MainNotions_ColumnSystems_Pf_tail_cls
import Theorems.hex_1a.hex_9e.Thm_Formalism_CountingSumsFrames_RoomIProof_core
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_96.hex_bb.Thm_Formalism_MainNotions_ColumnSystems_Pf_C_mul_eq_smul
import Theorems.hex_2d.hex_1b.Thm_Formalism_MainNotions_ColumnSystems_Pf_inWj_mul
import Theorems.hex_d9.hex_4b.Thm_Formalism_MainNotions_ColumnSystems_Pf_inWj_pow
import Theorems.hex_0c.hex_1a.Thm_Formalism_MainNotions_ColumnSystems_Pf_inWj_prod
import Theorems.hex_00.hex_89.Thm_Formalism_MainNotions_ColumnSystems_Pf_wj_mono
import Theorems.hex_76.hex_34.Thm_Formalism_MainNotions_ColumnSystems_Pf_wj_smul_pow
import Theorems.hex_eb.hex_94.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_mul
import Theorems.hex_18.hex_e3.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_pow
import Theorems.hex_8d.hex_c3.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_prod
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
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {w : O} {mm : ℝ} {n o : ℕ} {σ : RHH O X}
namespace Formalism.MainNotions.ColumnSystems.Pf
namespace FacSys
theorem _root_.solution (hw : w ≠ 0) (F : FacSys C0 Cde CE1 CE2 X O w mm n o σ) :
    σ ∈ liftSub C0 Cde CE1 CE2 X O w mm n o := by
  classical
  let _ := F.fin
  have hK : algebraMap O (KK O) w ≠ 0 := fun h0 => hw (IsFractionRing.injective O (KK O) (by rw [h0, map_zero]))
  set wK := algebraMap O (KK O) w with hwK
  set Ftot := F.fR * ∏ a, F.f a ^ F.mult a with hFtot
  have hsgA : ∀ u : F.κ → ℕ, InWj w (F.sgR * ∏ a, F.sg a ^ u a) 0 := by
    intro u
    have h1 := inWj_prod (w := w) Finset.univ (fun a => F.sg a ^ u a) (fun a => u a * 0)
      (fun a _ => inWj_pow ((inA_iff_wj w).1 (F.fac a).sgInt) (u a))
    have h2 := inWj_mul ((inA_iff_wj w).1 F.rigInt) h1
    simpa using h2
  refine ⟨C ((wK ^ o)⁻¹) * Ftot, ⟨?_, ?_, fun g' hg' hne => ?_⟩, ?_⟩
  · rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ F.total
  · rw [← mul_assoc, ← C_mul, map_pow, mul_inv_cancel₀ (pow_ne_zero _ hK), C_1, one_mul, inA_iff_wj w]
    have h1 := inWj_prod (w := w) Finset.univ (fun a => F.f a ^ F.mult a) (fun a => F.mult a * 0)
      (fun a _ => inWj_pow ((inA_iff_wj w).1 (F.fac a).inA) (F.mult a))
    have h2 := inWj_mul ((inA_iff_wj w).1 F.rigA) h1
    simpa using h2
  · unfold InWjRg
    rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
    exact inWj_div hw (F.clean g' hg' hne)
  · set t : F.κ → RHH O X := fun a => C ((wK ^ F.od a)⁻¹) * lift1 X O w (F.f a) - F.sg a with ht
    have h1 : ∀ a, lift1 X O w (F.f a) = C (wK ^ F.od a) * (t a + F.sg a) := by
      intro a
      simp only [ht, sub_add_cancel]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (pow_ne_zero _ hK), C_1, one_mul]
    have h2 : lift1 X O w Ftot = C (wK ^ o) * (F.sgR * ∏ a, (t a + F.sg a) ^ F.mult a) := by
      rw [hFtot, map_mul, map_prod, F.rigLift, ← C_mul_eq_smul]
      simp only [map_pow, h1, mul_pow]
      rw [Finset.prod_mul_distrib]
      have this' : ∏ a, ((C wK : RHH O X) ^ F.od a) ^ F.mult a = C wK ^ (∑ a, F.mult a * F.od a) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_congr rfl fun a _ => by rw [← pow_mul, mul_comm]
      have ho : (C wK : RHH O X) ^ o = C wK ^ F.oR * C wK ^ (∑ a, F.mult a * F.od a) := by rw [← pow_add, F.ordEq]
      rw [this', ho]
      ring
    have h3 : lift1 X O w (C ((wK ^ o)⁻¹) * Ftot) = F.sgR * ∏ a, (t a + F.sg a) ^ F.mult a := by
      rw [map_mul, MvPolynomial.algHom_C, h2, MvPolynomial.algebraMap_eq, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (pow_ne_zero _ hK), C_1, one_mul]
    have hcls : ∀ a, TCls w (F.dg a) (F.od a) 1 (t a) := fun a =>
      tail_cls hw (F.fac a) (F.sgHom a) (F.liftPol a) (F.sgPol a)

    have h4 : ∏ a, (t a + F.sg a) ^ F.mult a =
        ∑ u ∈ Fintype.piFinset (fun a => Finset.range (F.mult a + 1)),
          ∏ a, (t a ^ u a * F.sg a ^ (F.mult a - u a) * ((F.mult a).choose (u a) : RHH O X)) := by
      simp only [add_pow]
      exact Finset.prod_univ_sum _ _
    have h0mem : (fun _ => 0 : F.κ → ℕ) ∈ Fintype.piFinset (fun a => Finset.range (F.mult a + 1)) := by
      simp [Fintype.mem_piFinset]
    have h5 : lift1 X O w (C ((wK ^ o)⁻¹) * Ftot) - σ =
        ∑ u ∈ (Fintype.piFinset (fun a => Finset.range (F.mult a + 1))).erase (fun _ => 0),
          F.sgR * ∏ a, (t a ^ u a * F.sg a ^ (F.mult a - u a) * ((F.mult a).choose (u a) : RHH O X)) := by
      have h0t : F.sgR * ∏ a, (t a ^ (0 : ℕ) * F.sg a ^ (F.mult a - 0) * ((F.mult a).choose 0 : RHH O X)) = σ := by
        simpa using F.symEq
      rw [h3, h4, ← Finset.add_sum_erase _ _ h0mem, mul_add, ← Finset.mul_sum]
      beta_reduce
      rw [h0t, add_sub_cancel_left]
    rw [h5]
    refine Submodule.sum_mem _ fun u hu => ?_
    have hu0 : u ≠ fun _ => 0 := (Finset.mem_erase.1 hu).1
    have hule : ∀ a, u a ≤ F.mult a := fun a => by
      have := Fintype.mem_piFinset.1 (Finset.mem_erase.1 hu).2 a
      exact Nat.lt_succ_iff.1 (Finset.mem_range.1 this)
    have hpos : 1 ≤ ∑ a, u a := by
      by_contra h
      have h' : ∑ a, u a = 0 := by omega
      exact hu0 (funext fun a => (Finset.sum_eq_zero_iff.1 h') a (Finset.mem_univ a))
    set U := F.sgR * ∏ a, F.sg a ^ (F.mult a - u a) with hU
    set Pu := ∏ a, t a ^ u a with hPu
    have hPcls : TCls w (fun l => ∑ a, u a * F.dg a l) (∑ a, u a * F.od a) (∑ a, u a * 1) Pu :=
      TCls.prod Finset.univ _ _ _ _ fun a _ => (hcls a).pow (u a)
    have e6 : F.sgR * ∏ a, (t a ^ u a * F.sg a ^ (F.mult a - u a) * ((F.mult a).choose (u a) : RHH O X)) =
        (∏ a, (F.mult a).choose (u a)) • (U * Pu) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, nsmul_eq_mul, Nat.cast_prod, hU, hPu]
      ring
    rw [e6]
    refine Submodule.smul_of_tower_mem _ _ ?_
    rw [← MvPolynomial.support_sum_monomial_coeff Pu, Finset.mul_sum]
    refine Submodule.sum_mem _ fun M hM => ?_
    obtain ⟨hdeg, c, hc⟩ := hPcls M
    have hdeg' := hdeg (MvPolynomial.mem_support_iff.1 hM)
    set e := max (∑ a, u a * 1) (ndM X M - ∑ a, u a * F.od a) with he
    have e7 : U * monomial M (Pu.coeff M) = c • ((w ^ e) • (U * monomial M 1)) := by
      rw [hc, smul_smul, mul_comm c, ← mul_smul_comm]
      congr 1
      rw [← algebraMap_smul (KK O) (w ^ e * c), MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [e7]
    refine Submodule.smul_mem _ _ ?_
    have hsum1 : ∑ a, u a * 1 = ∑ a, u a := by simp
    by_cases hen : e < n
    · refine tail_of_ssg (Finset.mem_Ico.2 ⟨?_, hen⟩) ?_
      · rw [he, hsum1]; exact le_trans hpos (le_max_left _ _)
      · refine F.core u hule M e ?_ ?_ hen hdeg' ?_
        · rw [he, hsum1]; exact le_trans hpos (le_max_left _ _)
        · rw [he, hsum1]; exact le_max_left _ _
        · have := le_max_right (∑ a, u a * 1) (ndM X M - ∑ a, u a * F.od a)
          omega
    · refine tail_of_wj ?_
      have hUM : InWj w (U * monomial M 1) 0 := by
        have hm : InWj w (monomial M (1 : KK O) : RHH O X) 0 := by
          intro m'
          rw [MvPolynomial.coeff_monomial]
          by_cases h : M = m'
          · exact ⟨1, by simp [h]⟩
          · exact ⟨0, by simp [h]⟩
        simpa using inWj_mul (hsgA _) hm
      have := wj_smul_pow hUM e
      rw [zero_add] at this
      exact wj_mono (by omega) this
end FacSys
end Formalism.MainNotions.ColumnSystems.Pf
