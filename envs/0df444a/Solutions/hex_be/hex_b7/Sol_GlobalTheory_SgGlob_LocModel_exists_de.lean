-- Prove2me | solution 1 for GlobalTheory.SgGlob.LocModel.exists_de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:45:06.177428+00:00
-- url     : https://prove2.me/submissions/c311ee69-61c3-4f8b-a1b1-c259cfca8396

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Theorems.hex_96.hex_48.Thm_GlobalTheory_SgGlob_LocModel_isCompact_int
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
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
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
open ValuativeRel IsDedekindDomain NumberField Formalism.MainNotions.S.Loc MeasureTheory
open GlobalTheory GlobalTheory.SgGlob GlobalTheory.SgGlob.LocModel
variable {K B : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CommRing B] [Algebra K B] [TopologicalSpace B] [IsModuleTopology K B]
namespace GlobalTheory.SgGlob.LocModel
theorem _root_.solution (l : ℕ) [Fact l.Prime] [Algebra ℚ_[l] K] (hc : Continuous (algebraMap ℚ_[l] K))
    [FiniteDimensional ℚ_[l] K] : ∃ de : K, de ≠ 0 ∧
      ∀ x : K, (∀ y ∈ 𝒪[K], ‖Algebra.trace ℚ_[l] K (x * y)‖ ≤ 1) ↔ de * x ∈ 𝒪[K] := by
  haveI : ContinuousSMul ℚ_[l] K := continuousSMul_of_algebraMap _ _ hc
  haveI : T2Space K := by
    letI := IsTopologicalAddGroup.rightUniformSpace K
    haveI := isUniformAddGroup_of_addCommGroup (G := K)
    infer_instance
  have htr : Continuous (Algebra.trace ℚ_[l] K) := LinearMap.continuous_of_finiteDimensional _
  have hsm : ∀ (c : ℚ_[l]) (y : K), Algebra.trace ℚ_[l] K (algebraMap ℚ_[l] K c * y) = c * Algebra.trace ℚ_[l] K y :=
    fun c y => by rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  obtain ⟨C, hC⟩ := (isCompact_int.image htr).isBounded.exists_norm_le
  obtain ⟨x₁, hx₁, hD₁⟩ : ∃ x : K, x ≠ 0 ∧ ∀ y ∈ 𝒪[K], ‖Algebra.trace ℚ_[l] K (x * y)‖ ≤ 1 := by
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[l] (max C 0)
    have hc0 : 0 < ‖c‖ := lt_of_le_of_lt (le_max_right _ _) hc
    have hc1 : c ≠ 0 := norm_pos_iff.1 hc0
    refine ⟨algebraMap ℚ_[l] K c⁻¹, by simpa using hc1, fun y hy => ?_⟩
    rw [hsm, norm_mul, norm_inv, inv_mul_le_one₀ hc0]
    exact (hC _ ⟨y, hy, rfl⟩).trans ((le_max_left _ _).trans hc.le)
  obtain ⟨x₀, hx₀⟩ : ∃ x : K, ¬ ‖Algebra.trace ℚ_[l] K x‖ ≤ 1 := by
    have h1 : Algebra.trace ℚ_[l] K 1 ≠ 0 := by
      rw [← map_one (algebraMap ℚ_[l] K), Algebra.trace_algebraMap]
      simpa using (Module.finrank_pos (R := ℚ_[l]) (M := K)).ne'
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[l] 1
    refine ⟨algebraMap ℚ_[l] K (c / Algebra.trace ℚ_[l] K 1) * 1, ?_⟩
    rw [hsm, div_mul_cancel₀ _ h1]; exact not_le.2 hc
  have hx0 : x₀ ≠ 0 := by rintro rfl; simp at hx₀
  have hmem : ∀ x : K, (∀ y ∈ 𝒪[K], ‖Algebra.trace ℚ_[l] K (x * y)‖ ≤ 1) → x / x₀ ∈ 𝒪[K] := by
    intro x hx
    by_cases hx' : x = 0
    · simp [hx']
    rcases ValuationRing.isInteger_or_isInteger 𝒪[K] (x / x₀) with ⟨y, hy⟩ | ⟨y, hy⟩
    · rw [← hy]; exact y.2
    · exfalso
      apply hx₀
      have := hx y y.2
      have e : (y : K) = (x / x₀)⁻¹ := hy
      rwa [e, inv_div, mul_div_cancel₀ _ hx'] at this
  let I : Ideal 𝒪[K] :=
    { carrier := {a | ∀ y ∈ 𝒪[K], ‖Algebra.trace ℚ_[l] K (x₀ * a * y)‖ ≤ 1}
      zero_mem' := fun y _ => by simp
      add_mem' := fun {a b} ha hb y hy => by
        have : x₀ * ((a + b : 𝒪[K]) : K) * y = x₀ * a * y + x₀ * b * y := by push_cast; ring
        rw [this, map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha y hy) (hb y hy))
      smul_mem' := fun c a ha y hy => by
        have : x₀ * ((c • a : 𝒪[K]) : K) * y = x₀ * a * (c * y) := by
          simp only [smul_eq_mul]; push_cast; ring
        rw [this]
        exact ha _ (mul_mem c.2 hy) }
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
  have hI : ∀ b : 𝒪[K], (∀ y ∈ 𝒪[K], ‖Algebra.trace ℚ_[l] K (x₀ * b * y)‖ ≤ 1) ↔ a ∣ b := fun b => by
    rw [← Ideal.mem_span_singleton]
    change b ∈ I ↔ _
    rw [ha]
  have ha0 : (a : K) ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := (hI ⟨x₁ / x₀, hmem _ hD₁⟩).1 (by simpa only [mul_div_cancel₀ _ hx0] using hD₁)
    have := congrArg Subtype.val hc
    simp only [MulMemClass.coe_mul, h0, zero_mul] at this
    exact div_ne_zero hx₁ hx0 this
  refine ⟨(x₀ * a)⁻¹, inv_ne_zero (mul_ne_zero hx0 ha0), fun x => ⟨fun hx => ?_, fun hx y hy => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (hI ⟨x / x₀, hmem _ hx⟩).1 (by simpa only [mul_div_cancel₀ _ hx0] using hx)
    have e : x / x₀ = a * c := congrArg Subtype.val hc
    have : (x₀ * a)⁻¹ * x = c := by
      rw [div_eq_iff hx0] at e
      rw [e]; field_simp
    rw [this]; exact c.2
  · have := (hI a).2 dvd_rfl _ (mul_mem hx hy)
    convert this using 3
    field_simp
end GlobalTheory.SgGlob.LocModel
