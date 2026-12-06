-- Prove2me | solution 1 for GlobalTheory.IsoCompl.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:45:21.657202+00:00
-- url     : https://prove2.me/submissions/9538a180-0ba6-4aac-b7f0-c0869465593a

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalComplementIsotropicSandwich
import Theorems.hex_f3.hex_49.Thm_GlobalTheory_IsoCompl_exists_left_inv
import Theorems.hex_a6.hex_ed.Thm_GlobalTheory_IsoCompl_smat_mulVec
import Theorems.hex_18.hex_0e.Thm_GlobalTheory_IsoCompl_proj_sum
import Theorems.hex_5e.hex_92.Thm_GlobalTheory_IsoCompl_map_id_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_MixModel_adj_giA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_40.hex_21.Thm_GlobalTheory_MixModel_adj_neg
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
import Theorems.hex_12.hex_a4.Thm_GlobalTheory_MixModel_gA_giA_cancel
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_MixModel_giA_gA_cancel
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.MixModel.adj_add
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_giA
attribute [local simp] GlobalTheory.MixModel.adj_mul
attribute [local simp] GlobalTheory.MixModel.adj_neg
attribute [local simp] GlobalTheory.MixModel.adj_one
attribute [local simp] GlobalTheory.MixModel.adj_smul
attribute [local simp] GlobalTheory.MixModel.adj_sub
attribute [local simp] GlobalTheory.MixModel.adj_zero
attribute [local simp] GlobalTheory.MixModel.cA_half
attribute [local simp] GlobalTheory.MixModel.gA_giA_cancel
attribute [local simp] GlobalTheory.MixModel.gA_mul_giA
attribute [local simp] GlobalTheory.MixModel.giA_gA_cancel
attribute [local simp] GlobalTheory.MixModel.mt_ofMat
attribute [local simp] GlobalTheory.MixModel.mt_one
attribute [local simp] GlobalTheory.MixModel.rat_add
attribute [local simp] GlobalTheory.MixModel.rat_neg
attribute [local simp] GlobalTheory.MixModel.rat_smul
attribute [local simp] GlobalTheory.MixModel.rat_sub
attribute [local simp] GlobalTheory.MixModel.rat_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsoCompl
variable {E R : Type} [Field E] [CommRing R] {w v a b : ℕ}
namespace GlobalTheory.IsoCompl
theorem _root_.solution (ι : E →+* R) (P : Matrix (Fin w) (Fin a) E) (Q : Matrix (Fin b) (Fin v) E)
    (A : Matrix (Fin a) (Fin w) E) (C : Matrix (Fin v) (Fin b) E)
    (A' : Matrix (Fin w) (Fin a) E) (C' : Matrix (Fin b) (Fin v) E)
    (P' : Matrix (Fin a) (Fin w) E) (Q' : Matrix (Fin v) (Fin b) E)
    (hA : A * A' = 1) (hC : C' * C = 1) (hP : P' * P = 1) (hQ : Q * Q' = 1)
    (hiso : ∀ y : Matrix (Fin a) (Fin b) E, A * (P * y * Q) * C = 0) :
    ∃ (k : ℕ) (B : Fin k → Matrix (Fin w) (Fin v) E),
      (∀ i, A * B i * C = 0) ∧
      (∀ κ : Matrix (Fin w) (Fin v) E, A * κ * C = 0 →
        ∃ (c : Fin k → E) (y : Matrix (Fin a) (Fin b) E), κ = ∑ i, c i • B i + P * y * Q) ∧
      (∀ x : Matrix (Fin w) (Fin v) R, A.map ι * x * C.map ι = 0 →
        ∃ (z : Fin k → R) (y : Matrix (Fin a) (Fin b) R), x = ∑ i, z i • (B i).map ι + P.map ι * y * Q.map ι) ∧
      (∀ (z : Fin k → R) (y : Matrix (Fin a) (Fin b) R),
        ∑ i, z i • (B i).map ι + P.map ι * y * Q.map ι = 0 → z = 0 ∧ y = 0) ∧
      (∀ (z : Fin k → R) (y : Matrix (Fin a) (Fin b) R) (γ : Matrix (Fin w) (Fin v) E),
        ∑ i, z i • (B i).map ι + P.map ι * y * Q.map ι = γ.map ι →
          (∃ c : Fin k → E, z = ι ∘ c) ∧ ∃ y₀ : Matrix (Fin a) (Fin b) E, y = y₀.map ι) := by
  classical
  let K : Submodule E (Matrix (Fin w) (Fin v) E) :=
    { carrier := {κ | A * κ * C = 0}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq] at *
        rw [Matrix.mul_add, Matrix.add_mul, hx, hy, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_setOf_eq] at *
        rw [Matrix.mul_smul, Matrix.smul_mul, hx, smul_zero] }
  let Xs : Submodule E (Matrix (Fin w) (Fin v) E) :=
    { carrier := {x | ∃ y : Matrix (Fin a) (Fin b) E, x = P * y * Q}
      add_mem' := fun {x x'} hx hx' => by
        obtain ⟨y, hy⟩ := hx
        obtain ⟨y', hy'⟩ := hx'
        exact ⟨y + y', by rw [hy, hy', Matrix.mul_add, Matrix.add_mul]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c x hx => by
        obtain ⟨y, hy⟩ := hx
        exact ⟨c • y, by rw [hy, Matrix.mul_smul, Matrix.smul_mul]⟩ }
  have hXK : Xs ≤ K := by
    rintro _ ⟨y, rfl⟩
    exact hiso y
  obtain ⟨Cm, hCm⟩ := Submodule.exists_isCompl Xs
  have hsup : Xs ⊔ (Cm ⊓ K) = K := by
    rw [← sup_inf_assoc_of_le Cm hXK, hCm.sup_eq_top, top_inf_eq]
  have hinf : ∀ x, x ∈ Xs → x ∈ Cm ⊓ K → x = 0 := fun x h1 h2 => by
    have : x ∈ Xs ⊓ Cm := ⟨h1, h2.1⟩
    rwa [hCm.inf_eq_bot, Submodule.mem_bot] at this
  let bZ := Module.finBasis E (Cm ⊓ K : Submodule E (Matrix (Fin w) (Fin v) E))
  let B : Fin (Module.finrank E (Cm ⊓ K : Submodule E (Matrix (Fin w) (Fin v) E))) → Matrix (Fin w) (Fin v) E :=
    fun i => (bZ i : Matrix (Fin w) (Fin v) E)
  have hBZ : ∀ c : Fin (Module.finrank E (Cm ⊓ K : Submodule E (Matrix (Fin w) (Fin v) E))) → E, ∑ i, c i • B i = ((∑ i, c i • bZ i : (Cm ⊓ K : Submodule E _)) : Matrix (Fin w) (Fin v) E) :=
    fun c => by simp [B, Submodule.coe_sum]
  have hind : ∀ (c : Fin (Module.finrank E (Cm ⊓ K : Submodule E (Matrix (Fin w) (Fin v) E))) → E) (y : Matrix (Fin a) (Fin b) E), ∑ i, c i • B i + P * y * Q = 0 → c = 0 ∧ y = 0 := by
    intro c y h
    have h1 : ∑ i, c i • B i = P * (-y) * Q := by
      rw [eq_neg_of_add_eq_zero_left h, Matrix.mul_neg, Matrix.neg_mul]
    have h0 : ∑ i, c i • B i = 0 := hinf _ ⟨-y, h1⟩ (by rw [hBZ]; exact Subtype.property _)
    have hc : (∑ i, c i • bZ i : (Cm ⊓ K : Submodule E _)) = 0 := Subtype.ext (by rw [← hBZ]; exact h0)
    refine ⟨funext fun i => Fintype.linearIndependent_iff.1 bZ.linearIndependent c hc i, ?_⟩
    rw [h0, zero_add] at h
    calc y = (P' * P) * y * (Q * Q') := by rw [hP, hQ, Matrix.one_mul, Matrix.mul_one]
      _ = P' * (P * y * Q) * Q' := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]
  have hspan : ∀ κ : Matrix (Fin w) (Fin v) E, A * κ * C = 0 →
      ∃ (c : Fin (Module.finrank E (Cm ⊓ K : Submodule E (Matrix (Fin w) (Fin v) E))) → E) (y : Matrix (Fin a) (Fin b) E), κ = ∑ i, c i • B i + P * y * Q := by
    intro κ hκ
    have hκ' : κ ∈ Xs ⊔ (Cm ⊓ K) := by rw [hsup]; exact hκ
    obtain ⟨x1, hx1, z1, hz1, hsum⟩ := Submodule.mem_sup.1 hκ'
    obtain ⟨y, rfl⟩ := hx1
    refine ⟨fun i => bZ.repr ⟨z1, hz1⟩ i, y, ?_⟩
    rw [hBZ, bZ.sum_repr, ← hsum, add_comm]

  let Sm := smat B P Q
  have hinj : Function.Injective Sm.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hu' : Sum.elim (u ∘ Sum.inl)
        (fun rs : Fin a × Fin b => (Matrix.of fun r s => u (Sum.inr (r, s)) : Matrix (Fin a) (Fin b) E) rs.1 rs.2) = u := by
      funext j; rcases j with i | ⟨r, s⟩ <;> rfl
    have h0 : ∑ i, (u ∘ Sum.inl) i • B i + P * (Matrix.of fun r s => u (Sum.inr (r, s))) * Q = 0 := by
      ext p q
      have := smat_mulVec (RingHom.id E) B P Q (u ∘ Sum.inl) (Matrix.of fun r s => u (Sum.inr (r, s))) p q
      simp only [map_id_eq] at this
      rw [← this, hu']
      exact congrFun hu (p, q)
    obtain ⟨h1, h2⟩ := hind (u ∘ Sum.inl) (Matrix.of fun r s => u (Sum.inr (r, s))) h0
    funext j
    rcases j with i | ⟨r, s⟩
    · exact congrFun h1 i
    · exact congrFun (congrFun h2 r) s
  obtain ⟨Rm, hRm⟩ := exists_left_inv Sm hinj
  have hleft : ∀ u : Fin (Module.finrank E (Cm ⊓ K : Submodule E (Matrix (Fin w) (Fin v) E))) ⊕ Fin a × Fin b → R, u = Rm.map ι *ᵥ (Sm.map ι *ᵥ u) := by
    intro u
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hRm, Matrix.map_one _ (map_zero ι) (map_one ι), Matrix.one_mulVec]
  refine ⟨_, B, fun i => (bZ i).2.2, hspan, ?_, ?_, ?_⟩
  · intro x hx
    let κ : Fin w × Fin v → Matrix (Fin w) (Fin v) E := fun pq' =>
      Matrix.single pq'.1 pq'.2 (1 : E) - A' * A * Matrix.single pq'.1 pq'.2 (1 : E) * (C * C')
    have hκK : ∀ pq', A * κ pq' * C = 0 := fun pq' => by
      have e : A * (A' * A * Matrix.single pq'.1 pq'.2 (1 : E) * (C * C')) * C =
          A * A' * A * Matrix.single pq'.1 pq'.2 (1 : E) * C * (C' * C) := by simp only [Matrix.mul_assoc]
      simp only [κ]
      rw [Matrix.mul_sub, Matrix.sub_mul, e, hA, hC, Matrix.one_mul, Matrix.mul_one, sub_self]
    choose cc yy hcy using fun pq' => hspan (κ pq') (hκK pq')
    let Cm2 : Matrix (Fin (Module.finrank E (Cm ⊓ K : Submodule E (Matrix (Fin w) (Fin v) E))) ⊕ Fin a × Fin b)
        (Fin w × Fin v) E := Matrix.of fun j pq' => Sum.elim (cc pq') (fun rs => yy pq' rs.1 rs.2) j
    let Pm : Matrix (Fin w × Fin v) (Fin w × Fin v) E := Matrix.of fun pq pq' => κ pq' pq.1 pq.2
    have hPm : Sm * Cm2 = Pm := by
      ext pq pq'
      have := smat_mulVec (RingHom.id E) B P Q (cc pq') (yy pq') pq.1 pq.2
      simp only [map_id_eq] at this
      rw [← hcy pq'] at this
      exact this
    have hfx : (A' * A).map ι * x * (C * C').map ι = 0 := by
      calc (A' * A).map ι * x * (C * C').map ι = A'.map ι * (A.map ι * x * C.map ι) * C'.map ι := by
            rw [Matrix.map_mul, Matrix.map_mul]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hx, Matrix.mul_zero, Matrix.zero_mul]
    have hPx : Pm.map ι *ᵥ (fun pq : Fin w × Fin v => x pq.1 pq.2) = fun pq => x pq.1 pq.2 := by
      funext pq
      exact proj_sum ι (A' * A) (C * C') x hfx pq.1 pq.2
    refine ⟨fun i => (Cm2.map ι *ᵥ (fun pq : Fin w × Fin v => x pq.1 pq.2)) (Sum.inl i),
      Matrix.of fun r s => (Cm2.map ι *ᵥ (fun pq : Fin w × Fin v => x pq.1 pq.2)) (Sum.inr (r, s)), ?_⟩
    ext p q
    rw [← smat_mulVec]
    have hu' : Sum.elim (fun i => (Cm2.map ι *ᵥ (fun pq : Fin w × Fin v => x pq.1 pq.2)) (Sum.inl i))
        (fun rs : Fin a × Fin b => (Matrix.of fun r s => (Cm2.map ι *ᵥ (fun pq : Fin w × Fin v => x pq.1 pq.2))
          (Sum.inr (r, s)) : Matrix (Fin a) (Fin b) R) rs.1 rs.2) =
        Cm2.map ι *ᵥ (fun pq : Fin w × Fin v => x pq.1 pq.2) := by
      funext j; rcases j with i | ⟨r, s⟩ <;> rfl
    rw [hu', Matrix.mulVec_mulVec, ← Matrix.map_mul, hPm, hPx]
  · intro z y h
    have hS : Sm.map ι *ᵥ Sum.elim z (fun rs => y rs.1 rs.2) = 0 := funext fun pq => by
      rw [smat_mulVec, h]; rfl
    have hu := hleft (Sum.elim z (fun rs => y rs.1 rs.2))
    rw [hS, Matrix.mulVec_zero] at hu
    exact ⟨funext fun i => congrFun hu (Sum.inl i), Matrix.ext fun r s => congrFun hu (Sum.inr (r, s))⟩
  · intro z y γ h
    have hS : Sm.map ι *ᵥ Sum.elim z (fun rs => y rs.1 rs.2) = ι ∘ (fun pq : Fin w × Fin v => γ pq.1 pq.2) :=
      funext fun pq => by rw [smat_mulVec, h]; rfl
    have hu := hleft (Sum.elim z (fun rs => y rs.1 rs.2))
    rw [hS] at hu
    have hu2 : ∀ j, Sum.elim z (fun rs => y rs.1 rs.2) j =
        ι ((Rm *ᵥ (fun pq : Fin w × Fin v => γ pq.1 pq.2)) j) := fun j => by
      rw [RingHom.map_mulVec, ← hu]
    exact ⟨⟨fun i => (Rm *ᵥ (fun pq : Fin w × Fin v => γ pq.1 pq.2)) (Sum.inl i), funext fun i => hu2 (Sum.inl i)⟩,
      Matrix.of fun r s => (Rm *ᵥ (fun pq : Fin w × Fin v => γ pq.1 pq.2)) (Sum.inr (r, s)),
      Matrix.ext fun r s => hu2 (Sum.inr (r, s))⟩
end GlobalTheory.IsoCompl
