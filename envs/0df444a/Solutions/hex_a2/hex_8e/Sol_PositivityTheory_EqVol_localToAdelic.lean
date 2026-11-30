-- Prove2me | solution 1 for PositivityTheory.EqVol.localToAdelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:46:24.047388+00:00
-- url     : https://prove2.me/submissions/498675d8-79db-4863-a2aa-357928f0cea3

import Definitions.hex_5b.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_StrongApproximation_Assembly
import Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_ExistsDualBasis
import Definitions.hex_b4.hex_39.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_CptLact
import Definitions.hex_6d.hex_07.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_LocalToAdelic
import Theorems.hex_ba.hex_2c.Thm_PositivityTheory_EqVol_mem_hat_iff
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_b1.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_StrongApprox_AENeighbourhoods_full_dd20660e7273
import Theorems.hex_c1.hex_23.Thm_P2M_GroundTheory_Heights__Heights_StrongApprox_AETopologicalRing_full_6578c044b741
import Theorems.hex_7d.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_StrongApprox_ClosureIsSubmonoid_full_3cf579e82384
import Theorems.hex_86.hex_66.Thm_P2M_GroundTheory_Heights__Heights_StrongApprox_EDenseInAE_full_6a6771c566a1
import Theorems.hex_be.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_StrongApprox_EichlerAtPlace_full_0e04afb80990
import Theorems.hex_3c.hex_10.Thm_P2M_GroundTheory_Heights__Heights_StrongApprox_EichlerDense_full_0eaf7b7a458e
import Theorems.hex_e4.hex_54.Thm_P2M_GroundTheory_Heights__Heights_StrongApprox_HypPairExists_full_2fa6d033f2a6
import Theorems.hex_17.hex_15.Thm_P2M_GroundTheory_Heights__Heights_StrongApprox_LocalInClosure_full_05dd9bb2cdba
import Theorems.hex_49.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_StrongApprox_LocalRingHypotheses_full_651b2eb758f8
import Theorems.hex_15.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_StrongApprox_OrthProjection_full_2a79a453c5bd
import Theorems.hex_39.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_StrongApprox_PlaceMaps_full_1278e54dd43b
import Theorems.hex_51.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_StrongApprox_SAHolds_full_5ea00a358f81
import Theorems.hex_ae.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_StrongApprox_SAOpenHolds_full_0cc46538e607
import Theorems.hex_85.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_StrongApprox_Truncation_full_1cc30e595d13
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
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



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField MeasureTheory GlobalTheory.CompanionTheory.Ar.Cmp ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
  ReciprocityTheory.L2DbarEstimates
open IsDedekindDomain
open scoped TensorProduct
open GroundTheory.Heights₂.Heights.StrongApprox
namespace PositivityTheory.EqVol
theorem _root_.solution : LocalToAdelic := by
  intro E _ _ _ r G L L' hL hL' ⟨γ, hγ, hfin⟩
  classical
  obtain ⟨hsep, hv⟩ := PlaceMaps.full (maximalRealSubfield E) E (IsCMField.complexConj E)
    (Algebra.IsQuadraticExtension.finrank_eq_two _ _) (IsCMField.complexConj_ne_one E)
  have hsepM : ∀ A B : Matrix (Fin r) (Fin r) (Adf (maximalRealSubfield E) E),
      (∀ v, A.map (compAt E v) = B.map (compAt E v)) → A = B := fun A B h =>
    Matrix.ext fun i j => hsep _ _ fun v => congrFun (congrFun (h v) i) j
  have glue : ∀ M : ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)),
      Matrix (Fin r) (Fin r) (GlobalTheory.SelfDualGenus.LocAlg v), (∀ v, γ v = 1 → M v = 1) →
      ∃ A : Matrix (Fin r) (Fin r) (Adf (maximalRealSubfield E) E), ∀ v, A.map (compAt E v) = M v := by
    intro M hM
    refine ⟨1 + ∑ w ∈ hfin.toFinset, (M w - 1).map (singleV E w), fun v => Matrix.ext fun i j => ?_⟩
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply, map_add, map_sum]
    rw [Finset.sum_eq_single v (fun w _ hw => (hv w).2.1 v hw.symm _) (fun h => by
      rw [hM v (by simpa using h)]; simp), (hv v).1, Matrix.one_apply, apply_ite (compAt E v), map_one, map_zero,
      Matrix.sub_apply, Matrix.one_apply]
    ring
  obtain ⟨A, hA⟩ := glue (fun v => γ v) fun v h => by rw [h, Units.val_one]
  obtain ⟨B, hB⟩ := glue (fun v => ((γ v)⁻¹ : GL (Fin r) _)) fun v h => by rw [h, inv_one, Units.val_one]
  have h1 : ∀ v, (1 : Matrix (Fin r) (Fin r) (Adf (maximalRealSubfield E) E)).map (compAt E v) = 1 := fun v =>
    Matrix.map_one _ (map_zero _) (map_one _)
  refine ⟨⟨A, B, hsepM _ _ fun v => by rw [Matrix.map_mul, hA, hB, Units.mul_inv, h1],
    hsepM _ _ fun v => by rw [Matrix.map_mul, hA, hB, Units.inv_mul, h1]⟩, hsepM _ _ fun v => ?_, fun x => ?_⟩
  · have e1 : (G.map (inclAd (maximalRealSubfield E) E)).map (compAt E v) = G.map (GlobalTheory.SelfDualGenus.locEmb v) :=
      Matrix.ext fun i j => (hv v).2.2.2.2.2.2.2.1 _
    have e2 : (A.map (sigAd (IsCMField.complexConj E))).map (compAt E v) =
        (A.map (compAt E v)).map (GlobalTheory.SelfDualGenus.locConj v) :=
      Matrix.ext fun i j => (hv v).2.2.2.2.2.2.1 _
    show (Aᵀ * _ * A.map _).map _ = _
    rw [Matrix.map_mul, Matrix.map_mul, e1, e2, Matrix.transpose_map, hA]
    exact (hγ v).1.symm
  · rw [mem_hat_iff hL, mem_hat_iff hL']
    refine forall_congr' fun v => ((hγ v).2 _).trans ?_
    rw [← hA]
    have : (A.map (compAt E v)) *ᵥ (fun i => compAt E v (x i)) = fun i => compAt E v ((A *ᵥ x) i) :=
      funext fun i => (RingHom.map_mulVec (compAt E v) A x i).symm
    rw [this]
end PositivityTheory.EqVol
