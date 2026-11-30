-- Prove2me | solution 1 for GlobalTheory.Ker.CutAt.exists_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:29:12.368425+00:00
-- url     : https://prove2.me/submissions/68e28064-8a82-48ac-8bb7-07d5fdc7a0e8

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdempotentAdelesAndSmallAdelicMatrices
import Definitions.hex_bf.hex_21.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryAdelicDecompositionSplitSupport
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRepSuppSplit
import Definitions.hex_b9.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsRationalRealTrivialAtCongruentFactor
import Theorems.hex_17.hex_b5.Thm_GlobalTheory_Ker_CutAt_isUnA_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_ad.hex_22.Thm_GlobalTheory_UnRep_SmallMat_exists_indicator
import Theorems.hex_77.hex_83.Thm_GlobalTheory_UnRep_Space_exists_rep_suppSplit
import Theorems.hex_b6.hex_35.Thm_GlobalTheory_UnRep_SplitRep_isUnA_mix
import Theorems.hex_8f.hex_74.Thm_GlobalTheory_UnRep_SplitRep_mix_inv_val
import Theorems.hex_11.hex_75.Thm_GlobalTheory_UnRep_SplitRep_mix_mul_mix
import Theorems.hex_f2.hex_59.Thm_GlobalTheory_UnRep_SplitRep_mix_val
import Theorems.hex_d0.hex_80.Thm_GlobalTheory_UnRep_exists_rep_suppSplit
import Theorems.hex_23.hex_bf.Thm_GlobalTheory_UnRep_idempotent_adeles_small_matrices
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.CutAt
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep GlobalTheory.UnRep.SplitRep
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.Ker.CutAt
theorem _root_.solution (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (hG : IsHermForm c G)
    (h2 : Module.finrank F E = 2) (L : Submodule (𝓞 E) (Fin n → E)) (hfg : L.FG)
    (hsp : Submodule.span E (L : Set (Fin n → E)) = ⊤) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (M : ℕ) (hM : 0 < M)
    (g : GL (Fin n) (RA F E)) (hg : IsUnA c G g.1) :
    ∃ (γ : GL (Fin n) E) (h k : GL (Fin n) (RA F E)) (e : FiniteAdeleRing (𝓞 F) F),
      IsUnE c G γ.1 ∧ IsUnA c G h.1 ∧ IsUnA c G k.1 ∧ g.1 = fm F γ.1 * h.1 * k.1 ∧
      (∀ v : HeightOneSpectrum (𝓞 F), I ≤ v.asIdeal → e v = 1) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), ¬ I ≤ v.asIdeal → e v = 0) ∧
      (e ⊗ₜ[F] (1 : E) : RA F E) • (h.1 - 1) = 0 ∧ (e ⊗ₜ[F] (1 : E) : RA F E) • (k.1 - 1) = k.1 - 1 ∧
      (∀ z ∈ hat F (L : Set (Fin n → E)), ∃ w ∈ hat F (L : Set (Fin n → E)), k.1 *ᵥ z - z = M • w) ∧
      ∀ z ∈ hat F (L : Set (Fin n → E)), (k⁻¹).1 *ᵥ z ∈ hat F (L : Set (Fin n → E)) := by
  classical

  have ha0 : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have haI : ((Ideal.absNorm I : ℕ) : 𝓞 F) ∈ I := Ideal.absNorm_mem I
  have hN : 0 < M * Ideal.absNorm I := Nat.mul_pos hM (Nat.pos_of_ne_zero ha0)
  obtain ⟨γ, h₀, k₀, hγ, hh₀, hk₀, hg_eq, ⟨e₀, -, -, he₀s, he₀h⟩, hk₀c, hk₀i⟩ :=
    GlobalTheory.UnRep.exists_rep_suppSplit F E c n G hG h2 L hfg hsp g (M * Ideal.absNorm I) hg hN

  have hfin : {v : HeightOneSpectrum (𝓞 F) | I ≤ v.asIdeal}.Finite := by
    have h0 : I ≠ 0 := hI
    simpa [Ideal.dvd_iff_le] using Ideal.finite_factors h0
  obtain ⟨e, he1, he0⟩ := GlobalTheory.UnRep.SmallMat.exists_indicator (F := F) hfin.toFinset
  have he1' : ∀ v : HeightOneSpectrum (𝓞 F), I ≤ v.asIdeal → e v = 1 :=
    fun v hv => he1 v (by simpa using hv)
  have he0' : ∀ v : HeightOneSpectrum (𝓞 F), ¬ I ≤ v.asIdeal → e v = 0 :=
    fun v hv => he0 v (by simpa using hv)
  have hee : e * e = e := by
    ext v
    by_cases hv : I ≤ v.asIdeal
    · simp [he1' v hv]
    · simp [he0' v hv]
  have hee₀ : e * e₀ = 0 := by
    ext v
    by_cases hv : I ≤ v.asIdeal
    · have : e₀ v = 0 := by
        by_contra hne
        apply (he₀s v hne).2
        rw [Nat.cast_mul]
        exact Ideal.mul_mem_left _ _ (hv haI)
      simp [this]
    · simp [he0' v hv]
  have hint : ∀ b : FiniteAdeleRing (𝓞 F) F, (∀ v, b v ∈ v.adicCompletionIntegers F) →
      ∀ z ∈ hat F (L : Set (Fin n → E)), (b ⊗ₜ[F] (1 : E)) • z ∈ hat F (L : Set (Fin n → E)) :=
    (GlobalTheory.UnRep.idempotent_adeles_small_matrices F E n L hfg hsp).2.2.2.2
  have he_int : ∀ v, e v ∈ v.adicCompletionIntegers F := by
    intro v
    by_cases hv : I ≤ v.asIdeal
    · rw [he1' v hv]; exact one_mem _
    · rw [he0' v hv]; exact zero_mem _
  have he_int' : ∀ v, (1 - e) v ∈ v.adicCompletionIntegers F := by
    intro v
    by_cases hv : I ≤ v.asIdeal
    · simp [he1' v hv]
    · simp [he0' v hv]
  set ε : RA F E := e ⊗ₜ[F] (1 : E) with hεdef
  have hε : ε * ε = ε := by
    rw [hεdef, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hee]
  have hε1 : (1 - ε) * (1 - ε) = 1 - ε := by
    have : (1 - ε) * (1 - ε) = 1 - 2 * ε + ε * ε := by ring
    rw [this, hε]; ring
  have hε2 : (1 - (1 - ε)) * (1 - (1 - ε)) = 1 - (1 - ε) := by
    rw [sub_sub_cancel, hε]
  have hεc : ε * (1 - ε) = 0 := by rw [mul_sub, mul_one, hε, sub_self]
  have h1ε : 1 - ε = (1 - e) ⊗ₜ[F] (1 : E) := by
    rw [TensorProduct.sub_tmul, ← Algebra.TensorProduct.one_def]
  have hsε : sg (FiniteAdeleRing (𝓞 F) F) c ε = ε := by
    simp [hεdef, sg, Algebra.TensorProduct.map_tmul]
  have hs1 : sg (FiniteAdeleRing (𝓞 F) F) c (1 - ε) = 1 - ε := by
    rw [map_sub, map_one, hsε]
  have hs2 : sg (FiniteAdeleRing (𝓞 F) F) c (1 - (1 - ε)) = 1 - (1 - ε) := by
    rw [map_sub, map_one, hs1]
  set X := mix (1 - ε) hε1 k₀ with hXdef
  set Y := mix (1 - (1 - ε)) hε2 k₀ with hYdef
  have hX : X.1 - 1 = (1 - ε) • (k₀.1 - 1) := by
    rw [hXdef, mix_val]
    simp only [sub_sub_cancel, smul_sub, sub_smul, one_smul]
    abel
  have hY : Y.1 - 1 = ε • (k₀.1 - 1) := by
    rw [hYdef, mix_val]
    simp only [sub_sub_cancel, smul_sub, sub_smul, one_smul]
    abel
  have hεh : ε • (h₀.1 - 1) = 0 := by
    rw [← he₀h, smul_smul]
    have : ε * (e₀ ⊗ₜ[F] (1 : E)) = 0 := by
      rw [hεdef, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hee₀, TensorProduct.zero_tmul]
    rw [this, zero_smul]
  refine ⟨γ, h₀ * X, Y, e, hγ, ?_, ?_, ?_, he1', he0', ?_, ?_, ?_, ?_⟩
  · rw [Units.val_mul]
    exact isUnA_mul c G _ _ hh₀ (isUnA_mix c G (1 - ε) hε1 hs1 k₀ hk₀)
  · exact isUnA_mix c G _ hε2 hs2 k₀ hk₀
  · rw [hg_eq, hXdef, hYdef]
    simp only [Units.val_mul, mul_assoc, mix_mul_mix]
  · have : (h₀ * X).1 - 1 = (h₀.1 - 1) * X.1 + (X.1 - 1) := by
      rw [Units.val_mul, sub_mul, one_mul]; abel
    rw [this, smul_add, hX, smul_smul, hεc, zero_smul, add_zero, ← smul_mul_assoc, hεh, zero_mul]
  · rw [hY, smul_smul, hε]
  · intro z hz
    obtain ⟨w, hw, hkw⟩ := hk₀c z hz
    refine ⟨ε • (Ideal.absNorm I • w), hint e he_int _ (AddSubgroup.nsmul_mem _ hw _), ?_⟩
    have : Y.1 *ᵥ z - z = (Y.1 - 1) *ᵥ z := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [this, hY, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hkw, mul_smul, smul_comm]
  · intro z hz
    rw [hYdef, mix_inv_val]
    simp only [sub_sub_cancel]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h1ε]
    exact AddSubgroup.add_mem _ (hint e he_int _ (hk₀i z hz)) (hint _ he_int' z hz)
end GlobalTheory.Ker.CutAt
