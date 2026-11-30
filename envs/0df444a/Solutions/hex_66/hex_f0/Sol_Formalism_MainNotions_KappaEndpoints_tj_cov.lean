-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.tj_cov
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:22:36.986291+00:00
-- url     : https://prove2.me/submissions/67eb5600-7e0d-4fa4-b7c0-bcb61bf32df6

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_b8.hex_52.Thm_Formalism_MainNotions_KappaEndpoints_tj_symm
import Theorems.hex_2c.hex_17.Thm_Formalism_MainNotions_KappaEndpoints_tj_e_mem
import Theorems.hex_78.hex_af.Thm_P2M_Formalism_MainNotions_KappaEndpoints_tj_e_mem__67e474c0502d
import Theorems.hex_26.hex_0d.Thm_Formalism_MainNotions_KappaEndpoints_tj_X_le
import Theorems.hex_d0.hex_2c.Thm_P2M_Formalism_MainNotions_KappaEndpoints_tj_X_le__d637d3af36a8
import Theorems.hex_3c.hex_81.Thm_Formalism_MainNotions_KappaEndpoints_tj_side
import Theorems.hex_a4.hex_b0.Thm_Formalism_MainNotions_KappaEndpoints_tj_lift
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_83.hex_ca.Thm_Formalism_HermitianLatticeCounting_Final_S6_liftIsoW
import Theorems.hex_da.hex_fe.Thm_Formalism_HermitianLatticeCounting_Final_S6_liftUnitary
import Theorems.hex_df.hex_c6.Thm_Formalism_HermitianLatticeCounting_Final_S6_lift_fixes_base_vector
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.HermitianLatticeCounting.S6
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution [FiniteDimensional K V] (F F' : FlagD H r) (j : ℕ) (hj : j ≤ r) (c : K) (hN : NFFull F F' j hj c)
    (hA : F.Aniso) (hA' : F'.Aniso) {U : Type} [AddCommGroup U] [Module K U] (q : U → U → K)
    (hq : ∀ w, (∀ w', q w w' = 0) → w = 0) (κ κ' : U →ₗ[K] V)
    (hκ : ∀ w w', H.B (κ w) (κ w') = q w w') (hκ' : ∀ w w', H.B (κ' w) (κ' w') = q w w')
    (hp : ∀ w a, H.B (F.e a) (κ w) = 0) (hp' : ∀ w a, H.B (F'.e a) (κ' w) = 0)
    (hs : ∀ y, (∀ a, H.B (F.e a) y = 0) → ∃ w, y - κ w ∈ F.X)
    (hs' : ∀ y, (∀ a, H.B (F'.e a) y = 0) → ∃ w, y - κ' w ∈ F'.X) :
    ∃ θ : U ≃ₗ[K] U, (∀ w w', q (θ w) (θ w') = q w w') ∧
      ((∀ w p, (∀ y ∈ V0 F F', H.B y p = 0) → κ w - p ∈ F.X → κ' w - p ∈ F'.X) → ∀ w, θ w = w) ∧
      ∀ h : U ≃ₗ[K] U, (∀ w w', q (h w) (h w') = q w w') →
        ∃ σ : V ≃ₗ[K] V, (∀ x y, H.B (σ x) (σ y) = H.B x y) ∧ (∀ y ∈ V0 F F', σ y = y) ∧
          (∀ w, σ (κ w) - κ (h w) ∈ F.X) ∧ (∀ w, σ (κ' w) - κ' (θ.symm (h (θ w))) ∈ F'.X) := by
  have hI : ∀ i ∈ II F F', ∀ y ∈ V0 F F', H.B y i = 0 := fun i hi y hy =>
    tj_symm ((hN.2.2.2.1 i (tj_X_le F F' hi.1)).2 hi y hy)
  obtain ⟨Wt, hL⟩ := tj_lift F F' hI
  obtain ⟨L1, L2⟩ := Formalism.HermitianLatticeCounting.Final.S6.liftIsoW K V H r F F' j hj c Wt hN hL
  obtain ⟨b, hb1, hb2, hb3⟩ := tj_side F Wt (fun w hw a => hL.1 w hw _ (tj_e_mem F F' a)) L1 q hq κ hκ hp hs
  obtain ⟨b', hb1', hb2', hb3'⟩ := tj_side F' Wt (fun w hw a => hL.1 w hw _ (tj_e_mem' F F' a)) L2 q hq κ' hκ' hp' hs'
  refine ⟨b'.trans b.symm, ?_, ?_, ?_⟩
  · intro w w'
    rw [← hb2, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, hb2']
  · intro hn w
    have h1 : ((b w : Wt) : V) = b' w := hb3' w _ (b w).2 (hn w _ (hL.1 _ (b w).2) (hb1 w))
    rw [LinearEquiv.trans_apply, ← Subtype.ext h1, LinearEquiv.symm_apply_apply]
  · intro h hh
    let ht : Wt →ₗ[K] Wt := (b.symm.trans (h.trans b)).toLinearMap
    have hta : ∀ x, ht x = b (h (b.symm x)) := fun x => rfl
    have hti : ∀ x y : Wt, H.B (ht x : V) (ht y : V) = H.B (x : V) (y : V) := by
      intro x y
      rw [hta, hta, hb2, hh, ← hb2, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    obtain ⟨g, ⟨hg1, hg2, hg3⟩, -⟩ := Formalism.HermitianLatticeCounting.Final.S6.liftUnitary K V H r F F' Wt ht hA hA' hL hti
    have hfix := (Formalism.HermitianLatticeCounting.Final.S6.lift_fixes_base_vector K V H r F F' Wt g hL hg1).1
    refine ⟨LinearEquiv.ofBijective g hg2, hg1.1, hfix, ?_, ?_⟩
    · intro w
      show g (κ w) - κ (h w) ∈ F.X
      have e0 : κ w = (κ w - b w) + b w := by abel
      have e1 : g (κ w) = (κ w - b w) + b (h w) := by
        conv_lhs => rw [e0]
        rw [map_add, hfix _ (tj_X_le F F' (hb1 w)), hg3 (b w), hta, LinearEquiv.symm_apply_apply]
      have e2 : g (κ w) - κ (h w) = (κ w - b w) - (κ (h w) - b (h w)) := by rw [e1]; abel
      rw [e2]
      exact F.X.sub_mem (hb1 w) (hb1 (h w))
    · intro w
      show g (κ' w) - κ' ((b'.trans b.symm).symm (h ((b'.trans b.symm) w))) ∈ F'.X
      set v := (b'.trans b.symm).symm (h ((b'.trans b.symm) w)) with hv
      have hbv : b' v = b (h (b.symm (b' w))) := by
        rw [hv]
        simp [LinearEquiv.trans_apply]
      have e0 : κ' w = (κ' w - b' w) + b' w := by abel
      have e1 : g (κ' w) = (κ' w - b' w) + b' v := by
        conv_lhs => rw [e0]
        rw [map_add, hfix _ (tj_X_le' F F' (hb1' w)), hg3 (b' w), hta, hbv]
      have e2 : g (κ' w) - κ' v = (κ' w - b' w) - (κ' v - b' v) := by rw [e1]; abel
      rw [e2]
      exact F'.X.sub_mem (hb1' w) (hb1' v)
end Formalism.MainNotions.KappaEndpoints
