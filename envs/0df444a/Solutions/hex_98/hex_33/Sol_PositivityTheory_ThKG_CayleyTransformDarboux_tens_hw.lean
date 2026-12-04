-- Prove2me | solution 1 for PositivityTheory.ThKG.CayleyTransformDarboux.tens_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:51:10.739154+00:00
-- url     : https://prove2.me/submissions/5a20f5ce-eddd-4bc0-85a9-66aae5c25b66

import Definitions.hex_40.hex_1c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ShiftLow
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_14.hex_a5.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_SumPlSingle
import Theorems.hex_3e.hex_68.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_side_one
import Theorems.hex_a6.hex_c6.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_sumPl_single
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_2b.hex_77.Thm_P2M_PositivityTheory_KReal_genG_le__7406e1e366d6
import Theorems.hex_0d.hex_8d.Thm_PI_FockOneDegW_Core_key
import Theorems.hex_25.hex_7c.Thm_PositivityTheory_KReal_exists_factor
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open FockH1Action PositivityTheory.KReal Polynomial
open scoped TensorProduct
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {r s : ℕ}
open GlobalTheory.RealLift
namespace PositivityTheory.ThKG.CayleyTransformDarboux
theorem _root_.solution {ι P M : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup P] [Module ℂ P] [AddCommGroup M] [Module ℂ M]
    {T : ι → Type} [∀ w, AddCommGroup (T w)] [∀ w, Module ℂ (T w)] (La : ι → Ix r s → ℚ)
    (aT : ∀ w, Mat r s →ₗ[ℂ] Module.End ℂ (T w)) (hS : ∀ w, Side (La w) (T w) (aT w))
    (aP : ι → Mat r s →ₗ[ℂ] Module.End ℂ P) (hP : ∀ w, IsLie (aP w)) (mk : ∀ w, P →ₗ[ℂ] T w)
    (hmk : ∀ w, Function.Surjective (mk w)) (hmka : ∀ w Y y, mk w (aP w Y y) = aT w Y (mk w y))
    (q : (⨂[ℂ] _ : ι, P) →ₗ[ℂ] M) (hq : Function.Surjective q)
    (hk : ∀ w y x, mk w x = 0 → q (PiTensorProduct.tprod ℂ (Function.update y w x)) = 0)
    (act : (ι → Mat r s) →ₗ[ℂ] Module.End ℂ M)
    (ha : ∀ Y t, act Y (q t) = q (sumPl (V := fun _ => P) (fun i => aP i (Y i)) t)) :
    ∃ f, HWMod act (fun w a => (La w a : ℂ)) f := by
  classical
  choose f0 hf1 hf2 hf3 using fun w => side_one (hS w)
  choose f hf using fun w => hmk w (f0 w)
  have a1 : ∀ w Y y, act (Pi.single w Y) (q (PiTensorProduct.tprod ℂ y)) =
      q (PiTensorProduct.tprod ℂ (Function.update y w (aP w Y (y w)))) := fun w Y y => by rw [ha, sumPl_single]
  have ext : ∀ {A B : Module.End ℂ M}, (∀ y, A (q (PiTensorProduct.tprod ℂ y)) = B (q (PiTensorProduct.tprod ℂ y))) → A = B := by
    intro A B h
    have : A ∘ₗ q = B ∘ₗ q := PiTensorProduct.ext (MultilinearMap.ext h)
    refine LinearMap.ext fun m => ?_
    obtain ⟨t, rfl⟩ := hq m
    exact LinearMap.congr_fun this t
  have sl : ∀ w y, ∃ φ : T w →ₗ[ℂ] M, ∀ x, φ (mk w x) = q (PiTensorProduct.tprod ℂ (Function.update y w x)) := fun w y =>
    exists_factor (mk w) (hmk w) (q ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap y w) fun x hx => hk w y x hx
  choose φ hφ using sl
  have hφa : ∀ w y Y x, φ w y (aT w Y x) = act (Pi.single w Y) (φ w y x) := fun w y Y x => by
    obtain ⟨x, rfl⟩ := hmk w x
    rw [← hmka, hφ, hφ, a1, Function.update_idem, Function.update_self]
  have hφ0 : ∀ w y, q (PiTensorProduct.tprod ℂ y) = φ w y (mk w (y w)) := fun w y => by rw [hφ, Function.update_eq_self]
  have L1 : ∀ w w' X Y, act (Pi.single w X) * act (Pi.single w' Y) - act (Pi.single w' Y) * act (Pi.single w X) =
      act (Pi.single w X * Pi.single w' Y - Pi.single w' Y * Pi.single w X) := by
    intro w w' X Y
    refine ext fun y => ?_
    by_cases e : w = w'
    · subst e
      rw [← Pi.single_mul, ← Pi.single_mul, ← Pi.single_sub, hφ0 w y, ← hφa, ← (hS w).1 X Y]
      simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub, hφa]
    · have z : ∀ {a b : ι} (U V : Mat r s), a ≠ b → (Pi.single a U * Pi.single b V : ι → Mat r s) = 0 := fun {a b} U V h => by
        funext i
        by_cases h' : i = a
        · subst h'; simp [Pi.single_eq_of_ne h]
        · simp [Pi.single_eq_of_ne h']
      rw [z _ _ e, z _ _ (Ne.symm e), sub_zero, map_zero, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
        a1, a1, a1, a1, Function.update_of_ne e, Function.update_of_ne (Ne.symm e), Function.update_comm e, sub_self,
        LinearMap.zero_apply]
  have hL : Lie act := by
    intro X Y
    rw [← Finset.univ_sum_single X, ← Finset.univ_sum_single Y]
    simp only [map_sum, Finset.sum_mul_sum, map_sub]
    rw [Finset.sum_comm (f := fun i j => act (Pi.single i (Y i)) * act (Pi.single j (X j))),
      Finset.sum_comm (f := fun i j => act ((Pi.single i (Y i) : ι → Mat r s) * (Pi.single j (X j) : ι → Mat r s))), ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [L1, map_sub]
  refine ⟨q (PiTensorProduct.tprod ℂ f), hL, fun w a => ?_, fun w a b e => ?_, fun W hW hs => ?_, fun u h1 h2 => ?_⟩
  · rw [hφ0 w, un, ← hφa, hf, show aT w (Matrix.single a a 1) (f0 w) = _ from (hf1 w).1 a, map_smul]
  · rw [hφ0 w, un, ← hφa, hf, show aT w (Matrix.single a b 1) (f0 w) = _ from (hf1 w).2 a b e, map_zero]
  · have key : ∀ S : Finset ι, ∀ y, (∀ i ∉ S, y i = f i) → q (PiTensorProduct.tprod ℂ y) ∈ W := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro y hy; rw [show y = f from funext fun i => hy i (by simp)]; exact hW
      | insert w S hw ih =>
        intro y hy
        have : genG (aT w) (Submodule.span ℂ {f0 w}) ≤ W.comap (φ w y) := by
          refine genG_le' ?_ fun Y x hx => ?_
          · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap, ← hf, hφ]
            refine ih _ fun i hi => ?_
            by_cases e : i = w
            · subst e; simp
            · rw [Function.update_of_ne e]; exact hy i (by simp [e, hi])
          · rw [Submodule.mem_comap, hφa]; exact hs _ trivial _ hx
        rw [hf2] at this
        rw [hφ0 w]
        exact this trivial
    rw [eq_top_iff]
    intro m _
    obtain ⟨t, rfl⟩ := hq m
    have : (⊤ : Submodule ℂ (⨂[ℂ] _ : ι, P)) ≤ W.comap q := by
      rw [← PiTensorProduct.span_tprod_eq_top, Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      exact key Finset.univ y fun i hi => absurd (Finset.mem_univ i) hi
    exact this trivial
  · have key : ∀ S : Finset ι, u ∈ Submodule.span ℂ {m | ∃ y, (∀ i ∈ S, y i = f i) ∧ m = q (PiTensorProduct.tprod ℂ y)} := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        obtain ⟨t, rfl⟩ := hq u
        have : (⊤ : Submodule ℂ (⨂[ℂ] _ : ι, P)) ≤ (Submodule.span ℂ
            {m | ∃ y, (∀ i ∈ (∅ : Finset ι), y i = f i) ∧ m = q (PiTensorProduct.tprod ℂ y)}).comap q := by
          rw [← PiTensorProduct.span_tprod_eq_top, Submodule.span_le]
          rintro _ ⟨y, rfl⟩
          exact Submodule.subset_span ⟨y, by simp, rfl⟩
        exact this trivial
      | insert w S hw ih =>
        obtain ⟨n, c, g, e⟩ := Submodule.mem_span_set'.1 ih
        choose y hy hy' using fun i => (g i).2
        have e' : ∑ i, φ w (y i) (c i • mk w (y i w)) = u := by
          rw [← e]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ← hφ0, hy']
        obtain ⟨c', hc'⟩ := hf3 w M (act ∘ₗ LinearMap.single ℂ (fun _ => Mat r s) w)
          (fun X Y => by
            have := L1 w w X Y
            rwa [← Pi.single_mul, ← Pi.single_mul, ← Pi.single_sub] at this)
          (Fin n) (fun i => φ w (y i)) (fun i => c i • mk w (y i w)) (fun i Y x => hφa w (y i) Y x)
          (by rw [e']; exact ⟨fun a => h1 w a, fun a b h => h2 w a b h⟩)
        rw [← e', hc']
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, by rw [← hf, hφ]⟩)
        intro j hj
        by_cases e : j = w
        · subst e; simp
        · rw [Function.update_of_ne e]; exact hy i j ((Finset.mem_insert.1 hj).resolve_left e)
    have : Submodule.span ℂ {m | ∃ y, (∀ i ∈ (Finset.univ : Finset ι), y i = f i) ∧ m = q (PiTensorProduct.tprod ℂ y)} ≤
        Submodule.span ℂ {q (PiTensorProduct.tprod ℂ f)} := Submodule.span_mono (by
      rintro _ ⟨y, hy, rfl⟩
      rw [show y = f from funext fun i => hy i (Finset.mem_univ i)]
      rfl)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (this (key Finset.univ))
    exact ⟨c, hc.symm⟩
end PositivityTheory.ThKG.CayleyTransformDarboux
