-- Prove2me | solution 1 for GlobalTheory.OneFunctional.contracts_fockOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:04:13.592881+00:00
-- url     : https://prove2.me/submissions/29f1b1f4-7256-439a-b03e-528d6ff7eeab

import Mathlib
import Definitions.hex_50.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BranchesAlongOfIrreducible
import Definitions.hex_5a.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqRepTopVecOfUnitriangular
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_9f.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPiTensorShuffleEquivStatement
import Definitions.hex_10.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiTensorMapSurjectiveAndKerStatement
import Definitions.hex_05.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContractsTensorProductChainStatement
import Definitions.hex_6b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorRepresentationIntertwinerCompatStatement
import Definitions.hex_fe.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContractsOfIsoDirectSumStatement
import Definitions.hex_a5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunDualTprodEquivStatement
import Definitions.hex_08.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsoOuterDualStatement
import Definitions.hex_44.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsoTwistDetIrrShiftStatement
import Definitions.hex_3f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsoUnitaryIrrepConjDualStatement
import Definitions.hex_42.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryIrrepCompConjIsoDualStatement
import Definitions.hex_d8.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockOnePlaceIsoDirectSumPartitionsStatement
import Definitions.hex_d3.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterTensorFockOnePlaceIsoUnitaryFockStatement
import Definitions.hex_5e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterIrrIsoWeylRepStatement
import Definitions.hex_5c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGanGrossPrasadRowWeightsStatement
import Definitions.hex_de.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGanGrossPrasadColumnWeightsStatement
import Definitions.hex_e5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StrictInterlaceGanGrossPrasadBigSmallStatement
import Definitions.hex_77.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinrankInvFunBranch
import Theorems.hex_96.hex_85.Thm_GlobalTheory_OneFunctional_domWeight_ext
import Theorems.hex_cf.hex_b4.Thm_GlobalTheory_OneFunctional_iso_twist_conj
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
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_06.hex_ba.Thm_GlobalTheory_Branching_intertwining_unitary_eq_zero
import Theorems.hex_c5.hex_5c.Thm_GlobalTheory_Branching_isIrreducible_smallRep_unitary
import Theorems.hex_34.hex_2a.Thm_GlobalTheory_GLDuality_pad_injective
import Theorems.hex_51.hex_a1.Thm_GlobalTheory_GLDuality_pad_w_of_le
import Theorems.hex_ee.hex_28.Thm_GlobalTheory_GLDuality_pad_w_of_lt
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_e9.hex_1b.Thm_GlobalTheory_OneFunctional_Contracts_congr
import Theorems.hex_ac.hex_22.Thm_GlobalTheory_OneFunctional_Iso_finrank_invFun
import Theorems.hex_f8.hex_87.Thm_GlobalTheory_OneFunctional_Iso_invFun_eq_bot
import Theorems.hex_1e.hex_71.Thm_GlobalTheory_OneFunctional_Iso_refl
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_a6.hex_d7.Thm_GlobalTheory_OneFunctional_conjU_coe
import Theorems.hex_3b.hex_3d.Thm_GlobalTheory_T_fockOnePlace_iso_directSum_partitions
import Theorems.hex_4f.hex_ba.Thm_GlobalTheory_T_iso_twist_detU_pow_irr_of_weight_shift
import Theorems.hex_03.hex_80.Thm_GlobalTheory_T_nonempty_invFun_dual_tprod_equiv_intertwiningMap
import Theorems.hex_ce.hex_0e.Thm_P2M_GlobalTheory_T_contracts_of_iso_directSum__6f69f5435ee5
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.GLDuality.pieceRep_tmul
attribute [local simp] GlobalTheory.OneFunctional.conjU_coe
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
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
noncomputable section
open GlobalTheory GlobalTheory.OneFunctional
namespace GlobalTheory.OneFunctional
theorem _root_.solution {a b : ℕ} (hab : a < b) (α β : ℤ) (lam : DomWeight a) (lam' : DomWeight b)
    (h : StepW α β lam lam') : Contracts (fockOne a b α β) (irr a lam) (irr b lam') := by
  have hm : min a b = a := min_eq_left hab.le
  have hpos : ∀ i, 0 ≤ lam.w i + α := fun i => by
    have h1 := h ⟨i.1, i.2.trans hab⟩
    have h2 := h ⟨a, hab⟩
    have h3 := lam'.anti (show (⟨i.1, i.2.trans hab⟩ : Fin b) ≤ ⟨a, hab⟩ from i.2.le)
    simp only [i.2, dite_true, lt_irrefl, dite_false] at h1 h2
    have : lam.w ⟨i.1, i.2⟩ = lam.w i := rfl
    omega
  let i₀ : GlobalTheory.GLDuality.Part (min a b) := ⟨fun i => (lam.w (Fin.cast hm i) + α).toNat, fun i j hij => by
    have := lam.anti (show Fin.cast hm i ≤ Fin.cast hm j from hij)
    simp only
    omega⟩
  have ha : addW (GlobalTheory.GLDuality.pad a i₀) (-α) = lam := domWeight_ext fun i => by
    have := hpos i
    have e : Fin.cast hm ⟨i.1, by omega⟩ = i := rfl
    simp only [addW, GlobalTheory.GLDuality.pad_w_of_lt i₀ i (by omega), i₀, e]
    omega
  refine (GlobalTheory.T.contracts_of_iso_directSum' _ _ _ _ _ _ _ _ _ _ (irr a lam) i₀ (GlobalTheory.T.fockOnePlace_iso_directSum_partitions a b α β) (fun i hi => ?_) ?_).congr (Iso.refl _) (Iso.refl _)
    (GlobalTheory.T.iso_twist_detU_pow_irr_of_weight_shift b β _ _ fun i => ?_)
  · refine ((iso_twist_conj a α _).tprod (Iso.refl _)).invFun_eq_bot ?_
    obtain ⟨e⟩ := GlobalTheory.T.nonempty_invFun_dual_tprod_equiv_intertwiningMap _ _ _ (irr a (addW (GlobalTheory.GLDuality.pad a i) (-α))) (irr a lam)
    have hne : lam ≠ addW (GlobalTheory.GLDuality.pad a i) (-α) := fun e' => hi (GlobalTheory.GLDuality.pad_injective (min_le_left a b)
      (domWeight_ext fun j => by
        have := congrArg (fun w : DomWeight a => w.w j) (ha.trans e')
        simp only [addW] at this
        omega))
    have : Subsingleton ((irr a lam).IntertwiningMap (irr a (addW (GlobalTheory.GLDuality.pad a i) (-α)))) :=
      ⟨fun x y => (intertwining_unitary_eq_zero a _ _ hne x).trans (intertwining_unitary_eq_zero a _ _ hne y).symm⟩
    rw [← Submodule.subsingleton_iff_eq_bot]
    exact e.toEquiv.subsingleton
  · rw [((iso_twist_conj a α _).tprod (Iso.refl _)).finrank_invFun, ha]
    obtain ⟨e⟩ := GlobalTheory.T.nonempty_invFun_dual_tprod_equiv_intertwiningMap _ _ _ (irr a lam) (irr a lam)
    have := isIrreducible_smallRep_unitary a lam
    rw [e.finrank_eq]
    exact Representation.IsIrreducible.finrank_intertwiningMap_self _
  · rw [h i]
    split_ifs with hi
    · have := hpos ⟨i.1, hi⟩
      have e : Fin.cast hm ⟨i.1, by omega⟩ = ⟨i.1, hi⟩ := rfl
      simp only [GlobalTheory.GLDuality.pad_w_of_lt i₀ i (by omega), i₀, e]
      omega
    · rw [GlobalTheory.GLDuality.pad_w_of_le i₀ i (by omega), zero_add]
end GlobalTheory.OneFunctional
