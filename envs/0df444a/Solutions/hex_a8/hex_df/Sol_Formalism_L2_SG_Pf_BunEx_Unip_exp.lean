-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BunEx.Unip.exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:43:30.426543+00:00
-- url     : https://prove2.me/submissions/2c75a493-c92a-41ab-a3b0-9601944c22f1

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_aa.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrdStronglyMeasurable
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_82.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdIndexEq
import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Theorems.hex_55.hex_cb.Thm_Formalism_L2_SG_Pf_BunEx_Unip_Z_neg
import Theorems.hex_1e.hex_e0.Thm_Formalism_L2_SG_Pf_BunEx_Unip_Rc_add
import Theorems.hex_10.hex_93.Thm_Formalism_L2_SG_Pf_BunEx_Unip_Rc_smul
import Theorems.hex_6a.hex_0b.Thm_Formalism_L2_SG_Pf_BunEx_Unip_Rc_Lf
import Theorems.hex_c8.hex_0d.Thm_Formalism_L2_SG_Pf_BunEx_Unip_gen_ok
import Theorems.hex_c4.hex_05.Thm_Formalism_L2_SG_Pf_BunEx_Unip_Zsym
import Theorems.hex_18.hex_de.Thm_Formalism_L2_SG_Pf_BunEx_Unip_Zsym0
import Theorems.hex_e5.hex_b4.Thm_Formalism_L2_SG_Pf_BunEx_Unip_sig_ite
import Theorems.hex_64.hex_ef.Thm_Formalism_L2_SG_Pf_BunEx_Unip_Z0
import Theorems.hex_e5.hex_96.Thm_Formalism_L2_SG_Pf_BunEx_Unip_bwbw
import Theorems.hex_c7.hex_5b.Thm_Formalism_L2_SG_Pf_BunEx_Unip_bdbd
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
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
import Theorems.hex_ac.hex_82.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Z_sub
import Theorems.hex_1d.hex_42.Thm_Formalism_L2_SG_Pf_unitaryCongruence_smul_mem_mL
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
open Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.unitaryCongruence Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BunEx
open Formalism.L2.SG.Pf.BunEx.Unip
variable {I : AutInst} {g : ℕ} {r k : ℕ} {e0 f0 : Fin r → VA I} {z0 : VA I} {bw bwd : Fin k → VA I}
  {ew : I.E ⊗[I.F] Af I.F}
namespace Formalism.L2.SG.Pf.BunEx.Unip
theorem _root_.solution (h : FH I g e0 f0 z0 bw bwd ew) : ∀ w ∈ I.Lf, w - Rc I e0 f0 z0 bw bwd w ∈ mL I g := by
  let P : Submodule (IntAf I.F I.E) (VA I) :=
    { carrier := {w | w - Rc I e0 f0 z0 bw bwd w ∈ mL I g}
      add_mem' := fun {w w'} hw hw' => by
        show w + w' - Rc I e0 f0 z0 bw bwd (w + w') ∈ mL I g
        rw [Rc_add]
        have : w + w' - (Rc I e0 f0 z0 bw bwd w + Rc I e0 f0 z0 bw bwd w') =
          (w - Rc I e0 f0 z0 bw bwd w) + (w' - Rc I e0 f0 z0 bw bwd w') := by abel
        rw [this]; exact add_mem hw hw'
      zero_mem' := by
        show (0 : VA I) - Rc I e0 f0 z0 bw bwd 0 ∈ mL I g
        have : Rc I e0 f0 z0 bw bwd 0 = 0 := by
          have := Rc_smul I e0 f0 z0 bw bwd 0 0
          rwa [zero_smul, zero_smul] at this
        rw [this, sub_zero]; exact zero_mem _
      smul_mem' := fun c w hw => by
        show (c : I.E ⊗[I.F] Af I.F) • w - Rc I e0 f0 z0 bw bwd ((c : I.E ⊗[I.F] Af I.F) • w) ∈ mL I g
        rw [Rc_smul, ← smul_sub]
        exact (mL I g).smul_mem c hw }
  have hm := h.mem
  have hgen : Set.range e0 ∪ Set.range f0 ∪ {z0} ∪ Set.range bw ∪ Set.range bwd ⊆ P := by
    rintro u ((((⟨b, rfl⟩ | ⟨b, rfl⟩) | hz) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · refine gen_ok I g e0 f0 z0 bw bwd hm (e0 b) (fun a => if a = b then 1 else 0) 0 0 0 0 (by simp [ite_smul])
        (fun a => ?_) (fun a => Z0 (h.gram a b).1) ?_ (fun i => Zsym0 ((h.W i).2.2 b).2.2.1)
        (fun i => Zsym0 ((h.W i).2.2 b).1)
      · have := Zsym (h.gram b a).2.2
        rw [sig_ite] at this
        simpa [eq_comm] using this
      · have := Z_neg I g (h.zz.2 b).1
        have h2 := Zsym0 (I := I) (g := g) (h.zz.2 b).1
        simpa using Z_neg I g (Z_sub I g h2 (Z_zero I g))
    · refine gen_ok I g e0 f0 z0 bw bwd hm (f0 b) 0 (fun a => if a = b then 1 else 0) 0 0 0 (by simp [ite_smul])
        (fun a => Z0 (h.gram a b).2.1) (fun a => (h.gram a b).2.2) ?_ (fun i => Zsym0 ((h.W i).2.2 b).2.2.2)
        (fun i => Zsym0 ((h.W i).2.2 b).2.1)
      have h2 := Zsym0 (I := I) (g := g) (h.zz.2 b).2
      simpa using Z_neg I g (Z_sub I g h2 (Z_zero I g))
    · rw [Set.mem_singleton_iff] at hz
      rw [hz]
      refine gen_ok I g e0 f0 z0 bw bwd hm z0 0 0 1 0 0 (by simp) (fun a => Z0 (h.zz.2 a).2)
        (fun a => Z0 (h.zz.2 a).1) ?_ (fun i => Zsym0 (h.W i).2.1) (fun i => Zsym0 (h.W i).1)
      have := Z_neg I g h.zz.1
      have e : -(hA I z0 z0 + 1) = -hA I z0 z0 - 1 := by ring
      rwa [e] at this
    · refine gen_ok I g e0 f0 z0 bw bwd hm (bw j) 0 0 0 (fun i => if i = j then ew else 0) 0 ?_
        (fun a => Z0 ((h.W j).2.2 a).2.1) (fun a => Z0 ((h.W j).2.2 a).1) ?_ (fun i => h.dual i j)
        (fun i => by rw [bwbw h]; exact Z0 (Z_zero I g))
      · simp only [ite_smul, zero_smul, Pi.zero_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true,
          Finset.sum_const_zero, add_zero, zero_add]
        exact h.bw_w j
      · simpa using Z_neg I g (h.W j).1
    · refine gen_ok I g e0 f0 z0 bw bwd hm (bwd j) 0 0 0 0 (fun i => if i = j then sigA I ew else 0) ?_
        (fun a => Z0 ((h.W j).2.2 a).2.2.2) (fun a => Z0 ((h.W j).2.2 a).2.2.1) ?_
        (fun i => by rw [bdbd h]; exact Z0 (Z_zero I g)) (fun i => ?_)
      · simp only [ite_smul, zero_smul, Pi.zero_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true,
          Finset.sum_const_zero, add_zero, zero_add]
        exact h.bwd_w j
      · simpa using Z_neg I g (h.W j).2.1
      · have := Zsym (h.dual j i)
        have e : sigA I (if j = i then ew else 0) = if i = j then sigA I ew else 0 := by
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd h1.symm h2
          · exact absurd h2.symm h1
          · simp
        rwa [e] at this
  have hmL : mL I g ≤ P := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    show (g : I.E ⊗[I.F] Af I.F) • y - Rc I e0 f0 z0 bw bwd ((g : I.E ⊗[I.F] Af I.F) • y) ∈ mL I g
    rw [Rc_smul, ← smul_sub]
    exact smul_mem_mL I (sub_mem hy (Rc_Lf I e0 f0 z0 bw bwd hm hy))
  intro w hw
  exact (sup_le (Submodule.span_le.2 hgen) hmL) (h.span w hw)
end Formalism.L2.SG.Pf.BunEx.Unip
