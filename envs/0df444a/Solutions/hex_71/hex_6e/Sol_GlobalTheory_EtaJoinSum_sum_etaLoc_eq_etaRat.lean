-- Prove2me | solution 1 for GlobalTheory.EtaJoinSum.sum_etaLoc_eq_etaRat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:40:16.379746+00:00
-- url     : https://prove2.me/submissions/e5065cb0-644f-4659-8eb3-6f8f77ae89b5

import Mathlib
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Definitions.hex_27.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedLengthLatticeQuotientBaseChangeEqStatement
import Definitions.hex_de.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeProjectionBaseChangeDvrCommStatement
import Definitions.hex_39.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeInfSubspaceBaseChangeDvrStatement
import Definitions.hex_be.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CongruenceLengthFinsetSupEqSumStatement
import Definitions.hex_ad.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralFormLatticeEqSumLocalisedLatticesStatement
import Definitions.hex_5f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeEigenspaceSumDisjointComplStatement
import Definitions.hex_9c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEmbeddingIntegersResCharUnitStatement
import Definitions.hex_a9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthLatticeProjectionQuotientStatement
import Definitions.hex_90.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodEigSumSupComplEigSumEqTopStatement
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalFormEqSumLocalisationProjectionsStatement
import Definitions.hex_94.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FgInfSupOfIsComplStatement
import Definitions.hex_7a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanImageSemilinearLatticeEqStatement
import Definitions.hex_d4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DisjointFinsetSupOfSupIndepSupStatement
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLocalCongruenceLengthEqRationalLength
import Theorems.hex_aa.hex_93.Thm_GlobalTheory_EtaJoinSum_mem_gK
import Theorems.hex_b9.hex_84.Thm_GlobalTheory_EtaJoinSum_length_loc
import Theorems.hex_9d.hex_9c.Thm_GlobalTheory_EtaJoinSum_etaLoc_eq_loc
import Theorems.hex_2c.hex_a6.Thm_GlobalTheory_EtaJoinSum_zrat_loc
import Theorems.hex_4a.hex_dd.Thm_GlobalTheory_EtaJoinSum_castInv_mem
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_d6.hex_1f.Thm_Formalism_L2_NCov_disjoint_part_off
import Theorems.hex_a6.hex_40.Thm_Formalism_L2_finite_chooseBasisIndex
import Theorems.hex_b3.hex_56.Thm_Formalism_L2_finrank_V
import Theorems.hex_ce.hex_88.Thm_Formalism_L2_gens_hypsTw
import Theorems.hex_31.hex_ff.Thm_Formalism_L2_psiO_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
import Theorems.hex_af.hex_e1.Thm_GlobalTheory_T_coeffEmbedding_integers_resChar_unit
import Theorems.hex_3c.hex_54.Thm_GlobalTheory_T_congruenceLength_finset_sup_eq_sum
import Theorems.hex_e6.hex_4b.Thm_GlobalTheory_T_finiteLength_lattice_projection_quotient
import Theorems.hex_9f.hex_0b.Thm_GlobalTheory_T_goodEigSum_sup_compl_eigSum_eq_top
import Theorems.hex_14.hex_c3.Thm_GlobalTheory_T_heckeEigenspaceSum_disjoint_compl
import Theorems.hex_94.hex_37.Thm_GlobalTheory_T_integralFormLattice_eq_sum_localised_lattices
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_T_latticeProjection_baseChange_dvr_comm
import Theorems.hex_9d.hex_12.Thm_GlobalTheory_T_lattice_inf_subspace_baseChange_dvr
import Theorems.hex_cf.hex_e4.Thm_GlobalTheory_T_normalizedLength_latticeQuotient_baseChange_eq
import Theorems.hex_99.hex_93.Thm_GlobalTheory_T_rationalForm_eq_sum_localisation_projections
import Theorems.hex_a0.hex_a6.Thm_GlobalTheory_T_span_image_semilinear_lattice_eq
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
import Theorems.hex_35.hex_ed.Thm_P2M_GlobalTheory_T_disjoint_finset_sup_of_supIndep_sup__6d5eb6bbcc7e
import Theorems.hex_a0.hex_26.Thm_P2M_GlobalTheory_T_fg_inf_sup_of_isCompl__cc7428ca342a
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
attribute [local simp] Formalism.NG.epsMap_apply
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
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin
noncomputable section
open GlobalTheory GlobalTheory.EtaJoinSum
variable {D : D7} {M : MtFam D}
namespace GlobalTheory.EtaJoinSum
theorem _root_.solution : ∀ (D : D7) (M : MtFam D) (T : NormalizedLocalCompatibility D M) (j : ℕ) (w : D.what₂.places.Pl), 1 ≤ j → j ≤ D.R.m → D.what₂.muAt w ≠ D.what₂.mu0 → HeckeStdTw T.B → LatStable T.B j w → ZRat D (D.what₂.muTw w) j → (∀ i ∈ D.nd.locs j w, SpecPr D i) → D.what₂.etaJ j w = etaRat D (D.what₂.muTw w) j w := by
  intro D M T j w h1 h2 hw hstd hlat hZ hSP
  classical
  rw [D.etaJ_tie j w h1 h2]
  set F := (D.nd.locs j w).attach with hF
  set U := ratSub D (D.what₂.muTw w) j (Idx.Z0 D (D.what₂.muTw w) j) with hU
  set U' := ratSub D (D.what₂.muTw w) j (Idx.Z0 D (D.what₂.muTw w) j)ᗮ with hU'
  set G' := Submodule.span (FractionRing (T.B.Oc j w)) (T.B.iV j w '' (U : Set _)) with hG'
  set B' := Submodule.span (FractionRing (T.B.Oc j w)) (T.B.iV j w '' (U' : Set _)) with hB'
  set GK : {i // i ∈ D.nd.locs j w} → Submodule (FractionRing (T.B.Oc j w)) (T.B.V j w) :=
    fun i => gK T i ↑(D.nd.Zgood i.1) with hGK
  set BK : {i // i ∈ D.nd.locs j w} → Submodule (FractionRing (T.B.Oc j w)) (T.B.V j w) :=
    fun i => gK T i (↑(D.nd.Zgood i.1))ᶜ with hBK

  have hfin : ∀ i ∈ F, qLen ((GK i).restrictScalars (T.B.Oc j w)) (lO T i)
      ((BK i).restrictScalars (T.B.Oc j w)) ≠ ⊤ := by
    intro i _
    rw [hGK, hBK]
    simp only []
    rw [length_loc]
    have hZi := zrat_loc i.2 hZ
    have hfg : (D.nd.MtIn i.1).FG := by
      unfold NData.MtIn
      rw [LinearMap.range_eq_map]
      exact Module.Finite.fg_top.map _
    have hspan : Submodule.span (FractionRing (D.nd.O i.1)) (↑(D.nd.MtIn i.1) : Set (TensorProduct (D.nd.O i.1) (FractionRing (D.nd.O i.1)) (D.nd.Mt i.1))) = ⊤ := by
      rw [eq_top_iff]
      rintro z -
      induction z using TensorProduct.induction_on with
      | zero => exact Submodule.zero_mem _
      | tmul k m =>
        have e : k ⊗ₜ[D.nd.O i.1] m = k • ((1 : FractionRing (D.nd.O i.1)) ⊗ₜ[D.nd.O i.1] m) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [e]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
      | add x y hx hy => exact Submodule.add_mem _ hx hy
    exact (GlobalTheory.T.finiteLength_lattice_projection_quotient (D.nd.O i.1) (FractionRing (D.nd.O i.1)) _ (D.nd.MtIn i.1) _ _ hfg (GlobalTheory.T.heckeEigenspaceSum_disjoint_compl D i.1 _)).resolve_right
      (not_not.2 ⟨hspan, GlobalTheory.T.goodEigSum_sup_compl_eigSum_eq_top D i.1 hZi (hSP i.1 i.2)⟩)

  obtain ⟨hint, hlw, hunit⟩ := GlobalTheory.T.coeffEmbedding_integers_resChar_unit D M T.B j w
  have hfinI := finite_chooseBasisIndex (D := D) j w
  haveI := Fintype.ofFinite (Module.Free.ChooseBasisIndex D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j))
  let b := Module.Free.chooseBasis D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j)
  haveI : FiniteDimensional D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j) := Module.Finite.of_basis b
  have hb := T.B.iV_basis j w b
  have hjinj : Function.Injective (D.what₂.jMt (D.what₂.muTw w) j) := by
    have hli := (D.what₂.jMt_basis (D.what₂.muTw w) j b).1
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    have hsum := b.sum_repr y
    rw [← hsum, map_sum] at hy
    simp only [LinearMap.map_smulₛₗ] at hy
    have hz := Fintype.linearIndependent_iff.1 hli _ hy
    rw [← hsum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [(map_eq_zero_iff _ D.what₂.embLL.injective).1 (hz a), zero_smul]
  have hc : IsCompl U U' := by
    refine ⟨Submodule.disjoint_def.2 fun x hx hx' => hjinj ?_, codisjoint_iff.2 hZ⟩
    rw [map_zero]
    exact Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint _) _ hx hx'
  have hup : Submodule.span (T.B.Oc j w) (T.B.iV j w '' (up D (D.what₂.muTw w) j : Set _)) =
      G'.restrictScalars (T.B.Oc j w) ⊓ (Submodule.span (T.B.Oc j w) (T.B.iV j w '' (lat D (D.what₂.muTw w) j : Set _)) ⊔ B'.restrictScalars (T.B.Oc j w)) :=
    GlobalTheory.T.latticeProjection_baseChange_dvr_comm D.what₂.LL (T.B.Oc j w) (T.B.ec j w) _ (T.B.V j w) (T.B.iV j w) _ b hb.1 hint
      (lat D (D.what₂.muTw w) j) U U' hc
  have hlow : Submodule.span (T.B.Oc j w) (T.B.iV j w '' (low D (D.what₂.muTw w) j : Set _)) =
      Submodule.span (T.B.Oc j w) (T.B.iV j w '' (lat D (D.what₂.muTw w) j : Set _)) ⊓ G'.restrictScalars (T.B.Oc j w) :=
    GlobalTheory.T.lattice_inf_subspace_baseChange_dvr D.what₂.LL (T.B.Oc j w) (T.B.ec j w) _ (T.B.V j w) (T.B.iV j w) _ b hb.1 hint
      (lat D (D.what₂.muTw w) j) U
  have hlatFG : (lat D (D.what₂.muTw w) j).FG := by
    have hfs : (genSet D (D.what₂.muTw w) j).Finite :=
      Set.Finite.preimage hjinj.injOn (D.what₂.MtLat (D.what₂.muTw w) j).gen.finite_toSet
    exact ⟨hfs.toFinset, by rw [Set.Finite.coe_toFinset]; rfl⟩
  have hupFG : (up D (D.what₂.muTw w) j).FG :=
    GlobalTheory.T.fg_inf_sup_of_isCompl' D.what₂.LL _ (lat D (D.what₂.muTw w) j) U U' hlatFG hc
  have hlowle : low D (D.what₂.muTw w) j ≤ up D (D.what₂.muTw w) j :=
    le_inf inf_le_right (inf_le_left.trans le_sup_left)
  have hlen := GlobalTheory.T.normalizedLength_latticeQuotient_baseChange_eq D.what₂.LL (T.B.Oc j w) (T.B.ec j w) _ (T.B.V j w) (T.B.iV j w) _ b hb.1 hint
    (D.plEq w) (D.what₂.places.resChar w) (D.what₂.places.resChar_prime w) hlw hunit
    (up D (D.what₂.muTw w) j) (low D (D.what₂.muTw w) j) hupFG hlowle
  have hlatC : Submodule.span (T.B.Oc j w) (T.B.iV j w '' (lat D (D.what₂.muTw w) j : Set _)) = latC T.B j w :=
    GlobalTheory.T.span_image_semilinear_lattice_eq D.what₂.LL (T.B.Oc j w) (T.B.ec j w) _ (T.B.V j w) (T.B.iV j w) hint _
  have hglob : etaRat D (D.what₂.muTw w) j w =
      ((qLen (G'.restrictScalars (T.B.Oc j w)) (latC T.B j w) (B'.restrictScalars (T.B.Oc j w))).toNat : ℚ) /
      ((Module.length (T.B.Oc j w) (T.B.Oc j w ⧸ Ideal.span {((D.what₂.places.resChar w : ℕ) : T.B.Oc j w)})).toNat : ℚ) := by
    rw [show etaRat D (D.what₂.muTw w) j w = Formalism.L2.Col.lenUW (D.plEq w) (up D (D.what₂.muTw w) j) (low D (D.what₂.muTw w) j) from rfl, ← hlen]
    unfold lenUnit qLen
    rw [hup, hlow, hlatC]

  obtain ⟨hfd, -⟩ := finrank_V T.B j w
  haveI := hfd
  obtain ⟨hS, -, -⟩ := gens_hypsTw T.B hstd h1 h2 (Or.inl hw)
  have hinjK := IsFractionRing.injective (T.B.Oc j w) (FractionRing (T.B.Oc j w))
  have hpart : ∀ (i : {i // i ∈ D.nd.locs j w}) (Y : Set (D.nd.X i.1)),
      gK T i Y ≤ NCov.part (heckeAlg T.B j w) (T.mx j w i.1) := by
    intro i Y z hz
    obtain ⟨y, -, rfl⟩ := (mem_gK T i Y z).1 hz
    exact (T.Psi_range j w i.1 i.2 _).2 ⟨y, rfl⟩
  have hindP : F.SupIndep (fun i : {i // i ∈ D.nd.locs j w} =>
      NCov.part (heckeAlg T.B j w) (T.mx j w i.1)) := by
    rw [Finset.supIndep_iff_disjoint_erase]
    intro i _
    refine (NCov.disjoint_part_off hinjK hS (T.mx j w i.1)).mono_right (Finset.sup_le fun i' hi' => ?_)
    have hne : T.mx j w i'.1 ≠ T.mx j w i.1 := fun e =>
      Finset.ne_of_mem_erase hi' (Subtype.ext (T.mx_inj j w i'.2 i.2 e))
    unfold NCov.part NCov.off
    exact iSup₂_le fun ψ hψ => le_iSup₂_of_le (f := fun ψ (_ : NCov.cls ψ ≠ T.mx j w i.1) =>
      NCov.W (heckeAlg T.B j w) (NCov.pt ψ)) ψ (hψ ▸ hne) le_rfl
  have hindGB : F.SupIndep (fun i => GK i ⊔ BK i) := by
    rw [Finset.supIndep_iff_disjoint_erase] at hindP ⊢
    intro i hi
    exact (hindP i hi).mono (sup_le (hpart i _) (hpart i _))
      (Finset.sup_mono_fun fun i' _ => sup_le (hpart i' _) (hpart i' _))
  have hdisGB : ∀ i ∈ F, Disjoint (GK i) (BK i) := by
    intro i _
    rw [Submodule.disjoint_def]
    intro z hz hz'
    obtain ⟨y, hy, rfl⟩ := (mem_gK T i _ z).1 hz
    obtain ⟨y', hy', e⟩ := (mem_gK T i _ _).1 hz'
    have e' := T.Psi_inj j w i.1 i.2 e
    have h0 : y = 0 := Submodule.disjoint_def.1 (GlobalTheory.T.heckeEigenspaceSum_disjoint_compl D i.1 _) y hy (e' ▸ hy')
    rw [h0, map_zero]
  have hdS := GlobalTheory.T.disjoint_finset_sup_of_supIndep_sup' (FractionRing (T.B.Oc j w)) (T.B.V j w) _ F GK BK hindGB hdisGB
  have hGle : G' ≤ F.sup GK := Submodule.span_le.2 (by
    rintro _ ⟨y, hy, rfl⟩
    rw [GlobalTheory.T.rationalForm_eq_sum_localisation_projections D M T j w h1 h2 hw hstd y]
    refine Submodule.sum_mem _ fun i hi => Finset.le_sup (f := GK) hi ?_
    exact (mem_gK T i _ _).2 ⟨_, (hSP i.1 i.2).1 _ ((castInv_mem i.2 y).1 hy), rfl⟩)
  have hBle : B' ≤ F.sup BK := Submodule.span_le.2 (by
    rintro _ ⟨y, hy, rfl⟩
    rw [GlobalTheory.T.rationalForm_eq_sum_localisation_projections D M T j w h1 h2 hw hstd y]
    refine Submodule.sum_mem _ fun i hi => Finset.le_sup (f := BK) hi ?_
    exact (mem_gK T i _ _).2 ⟨_, (hSP i.1 i.2).2 _ ((castInv_mem i.2 y).2 hy), rfl⟩)
  have htop : G' ⊔ B' = ⊤ := by
    have hUU : U ⊔ U' = ⊤ := hZ
    rw [eq_top_iff, ← hb.2]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    have hm : b a ∈ U ⊔ U' := by rw [hUU]; exact Submodule.mem_top
    obtain ⟨u, hu, u', hu', e⟩ := Submodule.mem_sup.1 hm
    show T.B.iV j w (b a) ∈ G' ⊔ B'
    rw [← e, map_add]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨u, hu, rfl⟩) (Submodule.subset_span ⟨u', hu', rfl⟩)
  have key : ∀ {a c d e : Submodule (FractionRing (T.B.Oc j w)) (T.B.V j w)},
      a ≤ c → d ≤ e → a ⊔ d = ⊤ → Disjoint c e → c = a := by
    intro a c d e hac hde had hce
    refine le_antisymm ?_ hac
    calc c = (a ⊔ d) ⊓ c := by rw [had, top_inf_eq]
      _ = a ⊔ d ⊓ c := sup_inf_assoc_of_le d hac
      _ ≤ a := sup_le le_rfl fun x hx => by
        rw [Submodule.disjoint_def.1 hce x hx.2 (hde hx.1)]
        exact a.zero_mem
  have hEGK : F.sup GK = G' := key hGle hBle htop hdS
  have hEBK : F.sup BK = B' := key hBle hGle (by rw [sup_comm]; exact htop) hdS.symm
  have hrs : ∀ (s : Finset {i // i ∈ D.nd.locs j w})
      (f : {i // i ∈ D.nd.locs j w} → Submodule (FractionRing (T.B.Oc j w)) (T.B.V j w)),
      s.sup (fun i => (f i).restrictScalars (T.B.Oc j w)) = (s.sup f).restrictScalars (T.B.Oc j w) := fun s f =>
    (map_finset_sup (Submodule.restrictScalarsLatticeHom (T.B.Oc j w) (FractionRing (T.B.Oc j w)) (T.B.V j w)) s f).symm
  have hEG : F.sup (fun i => (GK i).restrictScalars (T.B.Oc j w)) = G'.restrictScalars (T.B.Oc j w) := by
    rw [hrs, hEGK]
  have hEB : F.sup (fun i => (BK i).restrictScalars (T.B.Oc j w)) = B'.restrictScalars (T.B.Oc j w) := by
    rw [hrs, hEBK]
  have hindO : F.SupIndep (fun i => (GK i).restrictScalars (T.B.Oc j w) ⊔ (BK i).restrictScalars (T.B.Oc j w)) := by
    simp only [← Submodule.restrictScalars_sup]
    rw [Finset.supIndep_iff_disjoint_erase] at hindGB ⊢
    intro i hi
    rw [hrs]
    exact Submodule.disjoint_def.2 fun x hx hx' => Submodule.disjoint_def.1 (hindGB i hi) x hx hx'
  have hdisO : ∀ i ∈ F, Disjoint ((GK i).restrictScalars (T.B.Oc j w)) ((BK i).restrictScalars (T.B.Oc j w)) :=
    fun i hi => Submodule.disjoint_def.2 fun x hx hx' => Submodule.disjoint_def.1 (hdisGB i hi) x hx hx'
  have hLle : ∀ i ∈ F, lO T i ≤ (GK i).restrictScalars (T.B.Oc j w) ⊔ (BK i).restrictScalars (T.B.Oc j w) := by
    intro i _ z hz
    haveI := RingHomInvPair.of_ringEquiv (T.phO j w i.1 i.2)
    unfold lO at hz
    obtain ⟨y, -, rfl⟩ := Submodule.mem_map.1 hz
    have hy : y ∈ D.nd.eigSum i.1 ↑(D.nd.Zgood i.1) ⊔ D.nd.eigSum i.1 (↑(D.nd.Zgood i.1))ᶜ := by
      rw [GlobalTheory.T.goodEigSum_sup_compl_eigSum_eq_top D i.1 (zrat_loc i.2 hZ) (hSP i.1 i.2)]; exact Submodule.mem_top
    obtain ⟨a, ha, c, hc', e⟩ := Submodule.mem_sup.1 hy
    rw [← Submodule.restrictScalars_sup, Submodule.restrictScalars_mem, psiO_apply, ← e, map_add]
    exact Submodule.add_mem_sup ((mem_gK T i _ _).2 ⟨a, ha, rfl⟩) ((mem_gK T i _ _).2 ⟨c, hc', rfl⟩)
  have hEL : F.sup (lO T) = latC T.B j w := by
    ext y
    rw [Finset.sup_eq_iSup, Submodule.mem_iSup_finset_iff_exists_sum]
    change _ ↔ y ∈ latLoc T.B j w
    rw [GlobalTheory.T.integralFormLattice_eq_sum_localised_lattices D M T j w h1 h2 hw hstd hlat y]
    constructor
    · rintro ⟨μ, hμ⟩
      have hch : ∀ i : {i // i ∈ D.nd.locs j w}, ∃ z ∈ D.nd.MtIn i.1, T.Psi j w i.1 i.2 z = μ i := fun i => by
        haveI := RingHomInvPair.of_ringEquiv (T.phO j w i.1 i.2)
        obtain ⟨z, hz, e⟩ := Submodule.mem_map.1 (μ i).2
        exact ⟨z, hz, e⟩
      choose zf hzf hzf' using hch
      refine ⟨fun i => if h : i ∈ D.nd.locs j w then zf ⟨i, h⟩ else 0, fun i => ?_, ?_⟩
      · dsimp only
        by_cases h : i ∈ D.nd.locs j w
        · rw [dif_pos h]; exact hzf ⟨i, h⟩
        · rw [dif_neg h]; exact Submodule.zero_mem _
      · rw [← hμ]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only
        rw [dif_pos i.2]
        exact (hzf' i).symm
    · rintro ⟨z, hz, rfl⟩
      refine ⟨fun i => ⟨T.Psi j w i.1 i.2 (z i.1), ?_⟩, rfl⟩
      haveI := RingHomInvPair.of_ringEquiv (T.phO j w i.1 i.2)
      exact Submodule.mem_map_of_mem (f := psiO T i.2) (hz i.1)
  have asum : qLen (F.sup (fun i => (GK i).restrictScalars (T.B.Oc j w))) (F.sup (lO T))
      (F.sup (fun i => (BK i).restrictScalars (T.B.Oc j w))) =
      ∑ i ∈ F, qLen ((GK i).restrictScalars (T.B.Oc j w)) (lO T i) ((BK i).restrictScalars (T.B.Oc j w)) :=
    GlobalTheory.T.congruenceLength_finset_sup_eq_sum (T.B.Oc j w) (T.B.V j w) _ F (lO T) (fun i => (GK i).restrictScalars (T.B.Oc j w))
      (fun i => (BK i).restrictScalars (T.B.Oc j w)) hindO hdisO hLle
  rw [← hEG, ← hEB, ← hEL, asum] at hglob
  rw [hglob, ← Finset.sum_attach (D.nd.locs j w) D.nd.etaLoc, ← hF, ENat.toNat_sum hfin, Nat.cast_sum,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => etaLoc_eq_loc T i
end GlobalTheory.EtaJoinSum
