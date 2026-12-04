-- Prove2me | solution 1 for GlobalTheory.OneMapRef.Flip.exists_flip_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:11:13.443479+00:00
-- url     : https://prove2.me/submissions/f8fe2c72-e35f-41cf-8962-817cc0224f81

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_b6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SmulMemOfIsIntegral
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsInvariantNatLengthLattice
import Definitions.hex_dd.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyDerivRenameOfConvex
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConvexAndDifferentiableOnTsumCexp
import Definitions.hex_b7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateModelSameThetaFunctions
import Theorems.hex_74.hex_c9.Thm_GlobalTheory_OneMapRef_Flip_exists_flip
import Theorems.hex_b6.hex_d4.Thm_GlobalTheory_OneMapRef_Flip_zR_flip
import Theorems.hex_ce.hex_db.Thm_GlobalTheory_OneMapRef_Flip_thA_congr
import Theorems.hex_57.hex_75.Thm_GlobalTheory_OneMapRef_Flip_heisG_congr
import Theorems.hex_d4.hex_26.Thm_GlobalTheory_OneMapRef_Flip_EF_flip
import Theorems.hex_71.hex_45.Thm_GlobalTheory_OneMapRef_Flip_exists_bas
import Theorems.hex_cd.hex_ed.Thm_GlobalTheory_OneMapRef_Flip_polyDeriv_thA_rename
import Theorems.hex_f9.hex_0b.Thm_GlobalTheory_OneMapRef_Flip_gram_frOf
import Theorems.hex_ef.hex_7b.Thm_GlobalTheory_OneMapRef_Flip_negM_rev
import Theorems.hex_6d.hex_35.Thm_GlobalTheory_OneMapRef_Flip_aeval_rename_eq
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open GlobalTheory GlobalTheory.OneMapRef GlobalTheory.OneMapRef.Flip
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
namespace GlobalTheory.OneMapRef.Flip
theorem _root_.solution : ∀ (D : D7) (S T : HSp D) (r g : ℕ) (hr : T.rank = r) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (X : Data D.host.E r) (eT : D.what₂.Tau ≃ X.Ψ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (hS : IsSet ψ θ S T hr X eT bas), ∀ (q0 : ℕ) (hq : X.p0 + q0 = r), ∃ (X' : Data D.host.E T.rank) (m : GlobalTheory.Ker.Match S T X') (hq' : X'.p0 + X.p0 = T.rank) (bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X'.Λ) (idx' : Fin g ≃ X'.Ψ × Fin T.rank) (hs : IsSympl X' bas') (π : Equiv.Perm (Fin T.rank)), X'.Λ = latW hr X.Λ ∧ (∀ u v : Fin T.rank → D.host.E, EF X' u v = EF X (u ∘ Fin.cast hr.symm) (v ∘ Fin.cast hr.symm)) ∧ (∀ (y : Matrix (Fin S.rank) (Fin r) D.host.E) (φ : TF S.rank g), heisG X' bas' (y.submatrix id (Fin.cast hr)) φ = heisG X bas y φ) ∧ ∀ Z : Fam T, (IsONeg T X.p0 Z ↔ (ctxOf hS.1 hS.2.1 hS.2.2.2.1 X' m hq' bas' idx' hs).IsB (fun ρ => (Z ρ).submatrix id π)) ∧ (IsONeg T X.p0 Z → (ctxOf hS.1 hS.2.1 hS.2.2.2.1 X' m hq' bas' idx' hs).sB (fun ρ => (Z ρ).submatrix id π) = cartZ T X.p0 Z ∧ (∀ (φ : TF S.rank g) (f : WO S T → ℂ), (ctxOf hS.1 hS.2.1 hS.2.2.2.1 X' m hq' bas' idx' hs).IsZak ((ctxOf hS.1 hS.2.1 hS.2.2.2.1 X' m hq' bas' idx' hs).xB (fun ρ => (Z ρ).submatrix id π)) φ f ↔ Zak ψ θ hr eT bas idx (frOf hr eT Z) φ f) ∧ ∀ (φ : TF S.rank g) (Q : MvPolynomial (FVar D T.rank S.rank) ℂ), thP X' hq' bas' idx' φ ((ctxOf hS.1 hS.2.1 hS.2.2.2.1 X' m hq' bas' idx' hs).toH (MvPolynomial.rename (fun v => (v.1, π.symm v.2.1, v.2.2)) Q)) ((ctxOf hS.1 hS.2.1 hS.2.2.2.1 X' m hq' bas' idx' hs).xB (fun ρ => (Z ρ).submatrix id π)) = thP X hq bas idx φ (toP S hr eT hq Q) (frOf hr eT Z)) := by
  classical
  intro D S T r g hr ψ θ X eT bas idx hS q0 hq
  subst hr
  obtain ⟨X', hΨ, hG, hp, hΛ, hκ⟩ := exists_flip X hq
  have hGm : X.Gm = -T.gramᵀ := by simpa using hS.2.2.2.2.1.1
  have hcc : ∀ σ : D.host.E →+* ℂ, ComplexEmbedding.conjugate (ComplexEmbedding.conjugate σ) = σ :=
    fun σ => star_star σ
  let e : X.Ψ ≃ X'.Ψ :=
    { toFun := fun τ => ⟨ComplexEmbedding.conjugate τ.1, by rw [hΨ]; exact Finset.mem_image_of_mem _ τ.2⟩
      invFun := fun σ => ⟨ComplexEmbedding.conjugate σ.1, by
        obtain ⟨τ, h1, h2⟩ := Finset.mem_image.1 (hΨ.le σ.2)
        rwa [← h2, hcc]⟩
      left_inv := fun τ => Subtype.ext (hcc _)
      right_inv := fun τ => Subtype.ext (hcc _) }
  have he : ∀ τ, (e τ).1 = ComplexEmbedding.conjugate τ.1 := fun _ => rfl
  let m : GlobalTheory.Ker.Match S T X' :=
    ⟨hS.2.2.1, by rw [hG, hGm, neg_neg], eT.trans e,
      fun τ => by rw [Equiv.trans_apply, he, hS.2.2.2.2.2.2.1], by rw [hκ, hS.2.2.2.2.2.1, neg_neg]⟩
  have hq' : X'.p0 + X.p0 = T.rank := by omega
  obtain ⟨bas', hb⟩ := exists_bas hΛ bas
  let idx' : Fin g ≃ X'.Ψ × Fin T.rank := idx.trans (e.prodCongr Fin.revPerm)
  have hi : ∀ j, idx' j = (e (idx j).1, (idx j).2.rev) := fun _ => rfl
  have hs : IsSympl X' bas' := fun a b => by
    rw [EF_flip hG hκ, hb, hb]; exact hS.2.2.2.2.2.2.2 a b
  refine ⟨X', m, hq', bas', idx', hs, Fin.revPerm, hΛ, EF_flip hG hκ, heisG_congr hb, fun Z => ⟨?_, fun hZ => ?_⟩⟩
  · refine forall_congr' fun ρ => ?_
    change _ ↔ ((Z ρ).submatrix id Fin.revPerm)ᴴ * gramAt D T ρ * (Z ρ).submatrix id Fin.revPerm = sgnM X'
    rw [← negM_rev X' hq']
    change _ ↔ ((Z ρ)ᴴ * gramAt D T ρ * Z ρ).submatrix Fin.revPerm Fin.revPerm = _
    exact ⟨fun h => by rw [h], fun h => (Matrix.reindex Fin.revPerm.symm Fin.revPerm.symm).injective h⟩
  set C := ctxOf hS.1 hS.2.1 hS.2.2.2.1 X' m hq' bas' idx' hs with hC
  set x' : Frame X'.Ψ T.rank := C.xB fun ρ => (Z ρ).submatrix id Fin.revPerm with hx'
  have hx := gram_frOf eT hGm hS.2.2.2.2.2.2.1 hZ
  have hxx : ∀ τ a b, x' (e τ) a b = conj (frOf rfl eT Z τ a b.rev) := fun τ a b => by
    change conj (Z (eT.symm (e.symm (e τ))) a b.rev) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hper : ∀ s, perMat X' bas' idx' s x' = perMat X bas idx s (frOf rfl eT Z) := fun s => by
    ext i k
    have := zR_flip (n := 1) e he hG hq' hi hx hxx
      (v := Ker.embR X (Matrix.of fun _ => (bas (Pi.single (s k) 1) : Fin T.rank → D.host.E)))
      (v' := Ker.embR X' (Matrix.of fun _ => (bas (Pi.single (s k) 1) : Fin T.rank → D.host.E)))
      (fun τ k a => ComplexEmbedding.conjugate_coe_eq _ _)
    rw [perMat_apply, perMat_apply, hb]
    exact congrFun (congrFun this 0) i
  refine ⟨funext fun ρ => ?_, fun φ f => ?_, fun φ Q => ?_⟩
  · change (Z ρ).submatrix id Fin.revPerm * sgnM X' * ((Z ρ).submatrix id Fin.revPerm)⁻¹ = _
    have := Matrix.inv_submatrix_equiv (Z ρ) (Equiv.refl _) Fin.revPerm
    rw [Equiv.coe_refl] at this
    rw [this, ← negM_rev X' hq', Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rfl
  · refine and_congr Iff.rfl (forall_congr' fun w => imp_congr_right fun _ => ?_)
    have hz : Ker.zR X' idx' x' (C.realPt w) = Ker.zR X idx (frOf rfl eT Z) (rePt θ rfl eT w) :=
      zR_flip e he hG hq' hi hx hxx fun τ k a => by
        change conj (compAt θ (eT.symm (e.symm (e τ))) w a k) = _
        rw [Equiv.symm_apply_apply]
        rfl
    change f w = Ker.thR X' bas' idx' φ x' (C.realPt w) ↔ _
    unfold Ker.thR
    rw [hz, (thA_congr hper φ).1, (thA_congr hper φ).2]
  · let ρ : Harm.Var X.Ψ q0 X.p0 (Fin S.rank) ≃ Harm.Var X'.Ψ X.p0 X'.p0 (Fin S.rank) :=
      e.prodCongr (((rowIdx hq).trans (Fin.revPerm.trans (rowIdx hq').symm)).prodCongr (Equiv.refl _))
    have h1 : C.toH (MvPolynomial.rename (fun v : FVar D T.rank S.rank => (v.1, Fin.revPerm.symm v.2.1, v.2.2)) Q) =
        MvPolynomial.rename ρ (toP S rfl eT hq Q) := by
      refine aeval_rename_eq (ι := FVar D T.rank S.rank) (fun v => (v.1, Fin.revPerm.symm v.2.1, v.2.2)) ρ
        (fun v => ((2 / fockScale D v.1 : ℝ) : ℂ)) (fun v => (eT v.1, (rowIdx hq).symm v.2.1, v.2.2))
        (fun v => (e (eT v.1), (rowIdx hq').symm v.2.1, v.2.2)) (fun _ => rfl) (fun v => ?_) Q
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      exact congrArg (fun a => (rowIdx hq').symm (Fin.rev a)) ((rowIdx hq).apply_symm_apply _).symm
    have h2 : letterDir X' hq' idx' ∘ ρ = letterDir X hq idx := by
      funext l
      refine congrArg (fun i : Fin g => (Pi.single l.2.2 (Pi.single i 1) : Fin S.rank → Fin g → ℂ)) ?_
      rw [Equiv.symm_apply_eq, hi, Equiv.apply_symm_apply]
      exact Prod.ext rfl ((rowIdx hq').apply_symm_apply _)
    unfold thP
    rw [h1, polyDeriv_thA_rename φ ρ ρ.injective, h2, (thA_congr hper φ).1]
end GlobalTheory.OneMapRef.Flip
