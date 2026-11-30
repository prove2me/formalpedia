-- Prove2me | solution 1 for GlobalTheory.UCls.NormOne.exists_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:17:13.498432+00:00
-- url     : https://prove2.me/submissions/c59b5b1e-fb60-4d60-9f79-2ab2caafc13d

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_70.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentIsUnitOneAddOrSubAdele
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_04.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleQuadraticExistsUnitEqMulSg
import Theorems.hex_41.hex_f3.Thm_GlobalTheory_UCls_NormOne_sg_tmul
import Theorems.hex_6c.hex_93.Thm_GlobalTheory_UCls_NormOne_sg_sg
import Theorems.hex_67.hex_9f.Thm_GlobalTheory_UCls_NormOne_finiteAdele_quadratic_exists_unit_eq_mul_sg
import Theorems.hex_dd.hex_85.Thm_GlobalTheory_UCls_NormOne_exists_nat_mul_mem
import Theorems.hex_8a.hex_da.Thm_GlobalTheory_UCls_NormOne_exists_ideal
import Theorems.hex_fc.hex_1e.Thm_GlobalTheory_UCls_NormOne_exists_quot
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2d.hex_cc.Thm_GlobalTheory_AdIdem_mul_mem_hat
import Theorems.hex_ba.hex_a3.Thm_GlobalTheory_AdLat_galoisAut_mem_adelicCompletionOfElementSet
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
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
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.NormOne
open NumberField IsDedekindDomain GlobalTheory.AdLat
open scoped TensorProduct nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.UCls.NormOne
theorem _root_.solution (c : E ≃ₐ[F] E) (hcc : ∀ x, c (c x) = x)
    (hfix : ∀ x, c x = x → ∃ t : F, x = algebraMap F E t) (hc : c ≠ 1) :
    ∃ f : {t : RA F E // IsTA c t} → ClassGroup (𝓞 E), ∀ t s, f t = f s →
      ∃ u : E, u * c u = 1 ∧ ∃ k : RA F E, IsTA c k ∧ k ∈ hat1 F (Set.range (algebraMap (𝓞 E) E)) ∧
        t.1 = ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ u) * s.1 * k := by
  classical
  have h90 : ∀ t : {t : RA F E // IsTA c t}, ∃ z w : RA F E, z * w = 1 ∧
      z ∈ hat1 F (Set.range (algebraMap (𝓞 E) E)) ∧
      t.1 = z * sg (FiniteAdeleRing (𝓞 F) F) c w := by
    intro t
    obtain ⟨x, hx⟩ := finiteAdele_quadratic_exists_unit_eq_mul_sg c hcc hfix hc t.1 t.2
    obtain ⟨d, hd, hdx⟩ := exists_nat_mul_mem (x : RA F E)
    have hdu : IsUnit (d : RA F E) := by
      have := (IsUnit.mk0 (d : F) (Nat.cast_ne_zero.2 hd.ne')).map (algebraMap F (RA F E))
      rwa [map_natCast] at this
    obtain ⟨w, hw⟩ := (hdu.mul x.isUnit).exists_right_inv
    refine ⟨_, w, hw, hdx, ?_⟩
    have h1 := congrArg (sg (FiniteAdeleRing (𝓞 F) F) c) hw
    rw [map_mul, map_mul, map_natCast, map_one] at h1
    linear_combination (-t.1) * h1 - d * sg (FiniteAdeleRing (𝓞 F) F) c w * hx
  choose z w hzw hz ht using h90
  choose I hI hI' using fun t => exists_ideal (z t) (w t) (hzw t) (hz t)
  refine ⟨fun t => ClassGroup.mk0 (I t), fun t s hts => ?_⟩
  obtain ⟨a, b, ha, hb, hab⟩ := ClassGroup.mk0_eq_mk0_iff.1 hts
  obtain ⟨k, hk, ek⟩ := exists_quot hab.le (hI' t) (hI s)
  obtain ⟨k', hk', ek'⟩ := exists_quot hab.ge (hI' s) (hI t)
  have ha' : (a : E) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : E) ≠ 0 := by exact_mod_cast hb
  let κ : E →ₐ[F] RA F E := Algebra.TensorProduct.includeRight
  have hκ : ∀ a, (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ a = κ a := fun a => rfl
  have hσκ : ∀ a, sg (FiniteAdeleRing (𝓞 F) F) c (κ a) = κ (c a) := fun a => sg_tmul c 1 a
  simp only [hκ] at ek ek' ⊢
  have hA : κ a * κ (a : E)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha', map_one]
  have hB : κ b * κ (b : E)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hb', map_one]
  have e1 : z t = κ ((b : E) * (a : E)⁻¹) * z s * k := by
    rw [map_mul]
    linear_combination κ (a : E)⁻¹ * z s * ek - z t * hzw s - z t * z s * w s * hA
  have e2 : w t = κ ((a : E) * (b : E)⁻¹) * w s * k' := by
    rw [map_mul]
    linear_combination κ (b : E)⁻¹ * w s * ek' - w t * hzw s - w t * z s * w s * hB
  have e3 : k * k' = 1 := by
    have := hzw t
    rw [e1, e2, map_mul, map_mul] at this
    linear_combination this - (κ a * κ (a : E)⁻¹ * κ b * κ (b : E)⁻¹ * k * k') * hzw s
      - (κ b * κ (b : E)⁻¹ * k * k') * hA - k * k' * hB
  refine ⟨(b : E) * (a : E)⁻¹ * c ((a : E) * (b : E)⁻¹), ?_,
    k * sg (FiniteAdeleRing (𝓞 F) F) c k', ?_, ?_, ?_⟩
  · have : c (a : E) ≠ 0 := (map_ne_zero c).2 ha'
    have : c (b : E) ≠ 0 := (map_ne_zero c).2 hb'
    simp only [map_mul, map_inv₀, hcc]
    field_simp
  · have e4 := congrArg (sg (FiniteAdeleRing (𝓞 F) F) c) e3
    rw [map_mul, map_one] at e4
    unfold IsTA
    rw [map_mul, sg_sg c hcc]
    linear_combination (k * k') * e4 + e3
  · refine GlobalTheory.AdIdem.mul_mem_hat F E hk (galoisAut_mem_adelicCompletionOfElementSet F c ?_ hk')
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨c y, (RingOfIntegers.isIntegral_coe y).map c.toRingEquiv.toRingHom.toIntAlgHom⟩, rfl⟩
  · rw [ht t, ht s, e1, e2, map_mul (sg _ c), map_mul (sg _ c), hσκ, map_mul κ _ (c _)]
    ring
end GlobalTheory.UCls.NormOne
