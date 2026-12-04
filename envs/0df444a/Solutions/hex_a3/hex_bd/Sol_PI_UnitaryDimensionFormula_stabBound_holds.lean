-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.stabBound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:13:21.563149+00:00
-- url     : https://prove2.me/submissions/a7d9671a-8c11-465e-8b8e-9f7c78d9c496

import Mathlib
import Definitions.hex_6d.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DimFormCOfThree
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_fc.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_StabBoundHolds
import Theorems.hex_2f.hex_e0.Thm_PI_UnitaryDimensionFormula_StabB_gOf_isom
import Theorems.hex_a2.hex_46.Thm_PI_UnitaryDimensionFormula_StabB_matOf_spec
import Theorems.hex_94.hex_cd.Thm_PI_UnitaryDimensionFormula_StabB_gOf_e
import Theorems.hex_db.hex_bb.Thm_PI_UnitaryDimensionFormula_StabB_gOf_f
import Theorems.hex_ab.hex_3e.Thm_PI_UnitaryDimensionFormula_StabB_gOf_stabF
import Theorems.hex_04.hex_94.Thm_PI_UnitaryDimensionFormula_StabB_latS_mul
import Theorems.hex_a5.hex_24.Thm_PI_UnitaryDimensionFormula_StabB_fix_span
import Theorems.hex_51.hex_6f.Thm_PI_UnitaryDimensionFormula_StabB_perp_pres
import Theorems.hex_02.hex_da.Thm_PI_UnitaryDimensionFormula_StabB_indQ_mk
import Theorems.hex_0f.hex_ff.Thm_PI_UnitaryDimensionFormula_StabB_eq_of_ind
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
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
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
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
import Theorems.hex_f3.hex_7c.Thm_PI_UnitaryDimensionFormula_kuStab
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
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
open PI PI.UnitaryDimensionFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open StabB
namespace PI.UnitaryDimensionFormula
theorem _root_.solution : StabBound := by
  intro D X Y u _ Λ _ hfin
  set A : Set (Hfin X u) := {η | η ∈ (iotaF X u).range ∧ ∃ h h' : Hfin X u,
    latS X u (h : X.B.I.Gf) = (Λ : Set (VS D).V) ∧ latS X u (h' : X.B.I.Gf) = (Λ : Set (VS D).V) ∧
    ∃ κ ∈ Ku X u Y.hK, h' = η * h * κ} with hAdef
  have hgm : ∀ η ∈ A, Formalism.HermitianLatticesTheory.gmap (gOf X (matOf X (η : X.B.I.Gf))) Λ = Λ := by
    rintro η ⟨hη, h, h', hh, hh', κ, hκ, he⟩
    have hk : latS X u ((η : X.B.I.Gf) * (h : X.B.I.Gf) * (κ : X.B.I.Gf)) =
        latS X u ((η : X.B.I.Gf) * (h : X.B.I.Gf)) := kuStab D X u Y.hK _ ⟨κ, hκ⟩
    have e : latS X u (h' : X.B.I.Gf) =
        gOf X (matOf X (η : X.B.I.Gf)) '' latS X u (h : X.B.I.Gf) := by
      rw [he, Subgroup.coe_mul, Subgroup.coe_mul, hk, latS_mul X u η hη]
    apply SetLike.coe_injective
    calc ((Formalism.HermitianLatticesTheory.gmap (gOf X (matOf X (η : X.B.I.Gf))) Λ : Submodule _ _) : Set (VS D).V)
        = gOf X (matOf X (η : X.B.I.Gf)) '' latS X u (h : X.B.I.Gf) := by
          rw [hh, Formalism.HermitianLatticesTheory.gmap, Submodule.map_coe]; rfl
      _ = Λ := e.symm.trans hh'
  have hX : ∀ η ∈ A, ∀ x ∈ (X.Fu u).X, gOf X (matOf X (η : X.B.I.Gf)) x = x := fun η hA =>
    fix_span (X.Fu u) _ (fun a => by rw [X.Fu_e]; exact gOf_e X u η hA.1 a)
  have hp : ∀ η ∈ A, ∀ y ∈ perpS (VS D) (X.Fu u).X,
      gOf X (matOf X (η : X.B.I.Gf)) y ∈ perpS (VS D) (X.Fu u).X := fun η hA =>
    perp_pres (X.Fu u) _ (gOf_isom X _ (matOf_spec X u η hA.1).1)
      (fun a => by rw [X.Fu_e]; exact gOf_e X u η hA.1 a)
  let φ : A → autLz D (X.Fu u) Λ := fun η =>
    ⟨indQ (X.Fu u) _ (hp η.1 η.2) (hX η.1 η.2),
      ⟨_, gOf_stabF X u η.1 η.2.1, hgm η.1 η.2, fun x hx => indQ_mk (X.Fu u) _ _ _ x hx⟩⟩
  have hinj : Function.Injective φ := by
    intro η1 η2 h12
    have hfun : ∀ q, indQ (X.Fu u) _ (hp η1.1 η1.2) (hX η1.1 η1.2) q =
        indQ (X.Fu u) _ (hp η2.1 η2.2) (hX η2.1 η2.2) q :=
      fun q => congrFun (congrArg Subtype.val h12) q
    have hg : gOf X (matOf X (η1.1 : X.B.I.Gf)) = gOf X (matOf X (η2.1 : X.B.I.Gf)) := by
      apply eq_of_ind X u _ _ (gOf_isom X _ (matOf_spec X u _ η1.2.1).1)
        (gOf_isom X _ (matOf_spec X u _ η2.2.1).1) (gOf_f X u _ η1.2.1) (gOf_f X u _ η2.2.1)
      intro x hx
      have h3 := hfun (Submodule.Quotient.mk ⟨x, hx⟩)
      rw [indQ_mk _ _ _ _ _ (hp η1.1 η1.2 x hx), indQ_mk _ _ _ _ _ (hp η2.1 η2.2 x hx)] at h3
      have h4 := (Submodule.Quotient.eq _).1 h3
      simpa using h4
    have hM : ((matOf X (η1.1 : X.B.I.Gf) : GL (Fin X.B.I.n) X.B.I.E) :
          Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) =
        ((matOf X (η2.1 : X.B.I.Gf) : GL (Fin X.B.I.n) X.B.I.E) :
          Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) := by
      have hl := congrArg LinearEquiv.toLinearMap hg
      have hl' : hmat X (matOf X (η1.1 : X.B.I.Gf) : Matrix _ _ _) =
          hmat X (matOf X (η2.1 : X.B.I.Gf) : Matrix _ _ _) :=
        (Matrix.toLin X.bas X.bas).injective hl
      exact Matrix.map_injective (by exact X.ιE.injective) hl'
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Units.ext
    have f1 := (matOf_spec X u _ η1.2.1).2
    have f2 := (matOf_spec X u _ η2.2.1).2
    change X.B.I.fmat (η1.1 : X.B.I.Gf) = X.B.I.fmat (η2.1 : X.B.I.Gf)
    rw [f1, f2, hM]
  have : Finite (autLz D (X.Fu u) Λ) := hfin.to_subtype
  have : Finite A := Finite.of_injective φ hinj
  refine ⟨A, Set.toFinite A, Nat.card_le_card_of_injective φ hinj, ?_⟩
  intro h h' hh hh' γ hγ κ hκ he
  exact ⟨hγ, h, h', hh, hh', κ, hκ, he⟩
end PI.UnitaryDimensionFormula
