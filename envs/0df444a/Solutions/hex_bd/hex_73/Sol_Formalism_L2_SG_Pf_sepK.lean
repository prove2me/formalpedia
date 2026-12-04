-- Prove2me | solution 1 for Formalism.L2.SG.Pf.sepK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:51:37.352413+00:00
-- url     : https://prove2.me/submissions/a1e31bc4-dd1b-4333-b953-e5e5059a4b10

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Theorems.hex_88.hex_05.Thm_Formalism_L2_SG_Pf_af_iInter
import Theorems.hex_91.hex_59.Thm_Formalism_L2_SG_Pf_trC_intAf
import Theorems.hex_8c.hex_4f.Thm_Formalism_L2_SG_Pf_trC_nondeg
import Theorems.hex_77.hex_68.Thm_Formalism_L2_SG_Pf_nt_Lf_int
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
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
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
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
variable (I : AutInst)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (x : I.Gf) (hx : ∀ g : ℕ, 1 ≤ g → x ∈ I.Kg g) : x = 1 := by
  classical
  obtain ⟨s, hs⟩ := I.L_fg
  have hsL : ∀ l ∈ s, l ∈ I.L := fun l hl => hs ▸ Submodule.subset_span hl
  have hspan : Submodule.span I.E (s : Set (Fin I.n → I.E)) = ⊤ := by
    rw [eq_top_iff, ← I.L_span, Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, ← hs] at hx
    exact Submodule.span_le_restrictScalars (𝓞 I.E) I.E _ hx
  obtain ⟨c1, hc1, hLf⟩ := nt_Lf_int I
  have hLfI : ∀ l ∈ I.L, Formalism.L2.SG.HidaSetting.incl I l ∈ I.Lf := fun l hl =>
    Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩
  have hunit : IsUnit (Formalism.UG.inclE (F := I.F) (Af I.F) (c1 : I.E)) :=
    (Ne.isUnit (Int.cast_ne_zero.2 hc1)).map _
  have hfix : ∀ l ∈ (s : Set (Fin I.n → I.E)), I.fmat x *ᵥ Formalism.L2.SG.HidaSetting.incl I l = Formalism.L2.SG.HidaSetting.incl I l := by
    intro l hl
    funext i
    have hu : ∀ x' : 𝓞 I.E, trC I x' (Formalism.UG.inclE (F := I.F) (Af I.F) (c1 : I.E) *
        ((I.fmat x - 1) *ᵥ Formalism.L2.SG.HidaSetting.incl I l) i) = 0 := by
      intro x'
      apply af_iInter
      intro g hg
      obtain ⟨z, hz, hwz⟩ := (hx g hg).2 (Formalism.L2.SG.HidaSetting.incl I l) (hLfI l (hsL l hl))
      refine ⟨trC I x' (Formalism.UG.inclE (F := I.F) (Af I.F) (c1 : I.E) * z i), trC_intAf I x' (hLf z hz i), ?_⟩
      have e1 : ((I.fmat x - 1) *ᵥ Formalism.L2.SG.HidaSetting.incl I l) i = (g : I.E ⊗[I.F] Af I.F) * z i := by
        rw [hwz]; rfl
      rw [e1, mul_left_comm, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, map_natCast]
    have hu0 := trC_nondeg I _ hu
    have hw0 : ((I.fmat x - 1) *ᵥ Formalism.L2.SG.HidaSetting.incl I l) i = 0 := hunit.mul_right_eq_zero.1 hu0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, sub_eq_zero] at hw0
    exact hw0
  have hall : ∀ y : Fin I.n → I.E, I.fmat x *ᵥ Formalism.L2.SG.HidaSetting.incl I y = Formalism.L2.SG.HidaSetting.incl I y := by
    intro y
    have hy : y ∈ Submodule.span I.E (s : Set (Fin I.n → I.E)) := hspan ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem l hl => exact hfix l hl
    | zero =>
      have : Formalism.L2.SG.HidaSetting.incl I (0 : Fin I.n → I.E) = 0 := by funext i; simp [Formalism.L2.SG.HidaSetting.incl]
      rw [this, Matrix.mulVec_zero]
    | add a b _ _ ha hb =>
      have : Formalism.L2.SG.HidaSetting.incl I (a + b) = Formalism.L2.SG.HidaSetting.incl I a + Formalism.L2.SG.HidaSetting.incl I b := by
        funext i; simp [Formalism.L2.SG.HidaSetting.incl]
      rw [this, Matrix.mulVec_add, ha, hb]
    | smul r a _ ha =>
      have : Formalism.L2.SG.HidaSetting.incl I (r • a) = Formalism.UG.inclE (F := I.F) (Af I.F) r • Formalism.L2.SG.HidaSetting.incl I a := by
        funext i; simp [Formalism.L2.SG.HidaSetting.incl]
      rw [this, Matrix.mulVec_smul, ha]
  have hX : I.fmat x = 1 := by
    ext i j
    have h1 := congrFun (hall (Pi.single j 1)) i
    have e : Formalism.L2.SG.HidaSetting.incl I (Pi.single j (1 : I.E)) = Pi.single j 1 := by
      funext k
      by_cases hk : k = j
      · subst hk; simp [Formalism.L2.SG.HidaSetting.incl]
      · simp [Formalism.L2.SG.HidaSetting.incl, hk]
    rw [e, Matrix.mulVec_single_one] at h1
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h1
  apply Subtype.ext; apply Units.ext
  exact hX
end Formalism.L2.SG.Pf
