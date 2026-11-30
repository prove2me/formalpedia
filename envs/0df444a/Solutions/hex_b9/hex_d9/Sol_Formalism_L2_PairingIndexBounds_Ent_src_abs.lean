-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.src_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:30:24.803588+00:00
-- url     : https://prove2.me/submissions/e1f278f0-bb64-494d-8a3b-41d3f4577d7e

import Definitions.hex_1f.hex_05.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FockRSmulLeft
import Definitions.hex_26.hex_74.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_CoefProd
import Definitions.hex_19.hex_46.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FinalTheorems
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
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_68.hex_c0.Thm_Formalism_L2_PairingIndexBounds_Ent_prod_span
import Theorems.hex_4d.hex_6f.Thm_Formalism_L2_PairingIndexBounds_Ent_rowAct_one
import Theorems.hex_28.hex_b1.Thm_Formalism_L2_PairingIndexBounds_Ent_rowAct_rowAct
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
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.MainNotions.G
variable {O K Kc : Type} [CommRing O] [Field K] [Algebra O K] [Infinite K] [Field Kc] [Algebra K Kc]
  {B τ τx : Type} [Fintype B] [DecidableEq B] {n : ℕ} (em : B → Fin n × Fin n → τ)
  (xm : B → ℕ × Fin n → τx) (hxm : Function.Injective fun x : B × (ℕ × Fin n) => xm x.1 x.2)
  (ν : B → Fin n → ℕ)
  (h hi : B → Matrix (Fin n) (Fin n) K) (hh : ∀ b, hi b * h b = 1)
  (M : AddSubgroup Kc) (hM : ∀ (o : O), ∀ a ∈ M, algebraMap K Kc (algebraMap O K o) * a ∈ M)
  (Hg : B → GenR K n)
  (hQ : ∀ b, (weyl O n n le_rfl (ν b)).map (toK O K) ≤ Submodule.span O (Set.range fun m => coeff m (Hg b)))
  (Φ : MvPolynomial τ K →ₗ[K] Kc) (A : MvPolynomial τx Kc) (hA : ∀ m, coeff m A ∈ M)
  (hnum : ∀ x : τx → K, Φ (∏ b, rename (em b) (rowAct K (hi b) (evX (fun s => x (xm b s)) (Hg b)))) =
    eval (fun t => algebraMap K Kc (x t)) A)
include hxm hh hM hQ hA hnum
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution (hI : Interp) (hCP : CoefProd) (F : B → MvPolynomial (Fin n × Fin n) K)
    (hF : ∀ b, F b ∈ deltaL O K n (ν b) (h b)) : Φ (∏ b, rename (em b) (F b)) ∈ M := by
  classical
  have hh' : ∀ b, h b * hi b = 1 := fun b => mul_eq_one_comm.1 (hh b)
  let ψ : ∀ b, MvPolynomial (Fin n × Fin n) K →ₐ[K] MvPolynomial τ K := fun b => (rename (em b)).comp (rowAct K (hi b))
  let HH : MvPolynomial τx (MvPolynomial τ K) := ∏ b, rename (xm b) (map (ψ b : MvPolynomial (Fin n × Fin n) K →+* MvPolynomial τ K) (Hg b))
  have hcoef : ∀ p : B → (ℕ × Fin n →₀ ℕ), coeff (∑ b, (p b).mapDomain (xm b)) HH = ∏ b, ψ b (coeff (p b) (Hg b)) := by
    intro p
    rw [hCP (MvPolynomial τ K) B (ℕ × Fin n) τx xm hxm]
    exact Finset.prod_congr rfl fun b _ => coeff_map _ _ _
  have hev : ∀ x : τx → K, eval₂ (RingHom.id (MvPolynomial τ K)) (fun t => C (x t)) HH =
      ∏ b, rename (em b) (rowAct K (hi b) (evX (fun s => x (xm b s)) (Hg b))) := by
    intro x
    show eval₂Hom (RingHom.id (MvPolynomial τ K)) (fun t => C (x t)) HH = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [coe_eval₂Hom, eval₂_rename, eval₂_map]
    show _ = ψ b (eval₂ (RingHom.id _) (fun s => C (x (xm b s))) (Hg b))
    rw [← AlgHom.coe_toRingHom, eval₂_comp_left]
    congr 1
    funext s
    show C (x (xm b s)) = ψ b (C (x (xm b s)))
    exact ((ψ b).commutes (x (xm b s))).symm
  have hw : ∀ m, Φ (coeff m HH) = coeff m A := by
    intro m
    by_cases hm : m ∈ HH.support ∪ A.support
    · have := hI K τx Kc (HH.support ∪ A.support) (fun m => Φ (coeff m HH) - coeff m A) ?_ m hm
      · exact sub_eq_zero.1 this
      · intro x
        simp only [smul_sub]
        rw [Finset.sum_sub_distrib, sub_eq_zero]
        have e1 : ∑ m ∈ HH.support ∪ A.support, (m.prod fun t k => x t ^ k) • Φ (coeff m HH) =
            Φ (eval₂ (RingHom.id (MvPolynomial τ K)) (fun t => C (x t)) HH) := by
          rw [eval₂_eq, map_sum, ← Finset.sum_subset Finset.subset_union_left]
          · refine Finset.sum_congr rfl fun d _ => ?_
            rw [← map_smul]
            congr 1
            rw [RingHom.id_apply, smul_eq_C_mul, mul_comm, Finsupp.prod, map_prod]
            simp only [map_pow]
          · intro d _ hd
            rw [notMem_support_iff.1 hd, map_zero, smul_zero]
        have e2 : ∑ m ∈ HH.support ∪ A.support, (m.prod fun t k => x t ^ k) • coeff m A =
            eval (fun t => algebraMap K Kc (x t)) A := by
          rw [eval_eq, ← Finset.sum_subset Finset.subset_union_right]
          · refine Finset.sum_congr rfl fun d _ => ?_
            rw [Algebra.smul_def, mul_comm, Finsupp.prod, map_prod]
            simp only [map_pow]
          · intro d _ hd
            rw [notMem_support_iff.1 hd, smul_zero]
        rw [e1, e2, hev, hnum]
    · rw [Finset.mem_union, not_or] at hm
      rw [notMem_support_iff.1 hm.1, notMem_support_iff.1 hm.2, map_zero]
  let T : Submodule O (MvPolynomial τ K) :=
    { carrier := {G | Φ G ∈ M}
      add_mem' := fun {a b} ha hb => by
        show Φ (a + b) ∈ M
        rw [map_add]; exact M.add_mem ha hb
      zero_mem' := by show Φ 0 ∈ M; rw [map_zero]; exact M.zero_mem
      smul_mem' := fun o G hG => by
        show Φ (o • G) ∈ M
        rw [← algebraMap_smul K o G, map_smul, Algebra.smul_def]
        exact hM o _ hG }
  refine prod_span (R := O) (fun b => Set.range fun m => ψ b (coeff m (Hg b))) T ?_ _ ?_
  · intro f hf
    choose p hp using hf
    show Φ _ ∈ M
    rw [← Finset.prod_congr rfl fun b _ => hp b, ← hcoef, hw]
    exact hA _
  · intro b
    have h2 : rowAct K (h b) (F b) ∈ Submodule.span O (Set.range fun m => coeff m (Hg b)) := hQ b (hF b)
    have h3 : rename (em b) (F b) = ψ b (rowAct K (h b) (F b)) := by
      show _ = rename (em b) (rowAct K (hi b) (rowAct K (h b) (F b)))
      rw [rowAct_rowAct, hh' b, rowAct_one]
    rw [h3]
    have h4 := Submodule.mem_map_of_mem (f := (ψ b).toLinearMap.restrictScalars O) h2
    rw [Submodule.map_span, ← Set.range_comp] at h4
    exact h4
end Formalism.L2.PairingIndexBounds.Ent
