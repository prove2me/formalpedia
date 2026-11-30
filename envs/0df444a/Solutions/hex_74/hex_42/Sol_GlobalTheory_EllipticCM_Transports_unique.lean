-- Prove2me | solution 1 for GlobalTheory.EllipticCM.Transports.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:03:01.703351+00:00
-- url     : https://prove2.me/submissions/74def67e-f15a-4687-8c3d-f1edc86e323e

import Mathlib
import Definitions.hex_2f.hex_33.Def_ReciprocityTheory_NeutralLocalFields_Reciprocity
import Definitions.hex_c1.hex_cf.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_ExistsMemIdealInvariants
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_a5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsConjLattice
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Theorems.hex_9c.hex_75.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_exists_mul
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_c5.hex_e7.Thm_GlobalTheory_EllipticCM_mem_idealSub
import Theorems.hex_f3.hex_b7.Thm_GlobalTheory_EllipticCM_algebraMap_mem_idealSub
import Theorems.hex_ae.hex_90.Thm_GlobalTheory_EllipticCM_torsionIncl_mk
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_70.hex_23.Thm_GlobalTheory_Idele_idealOf_unitEmbedding
import Theorems.hex_81.hex_90.Thm_GlobalTheory_Idele_mulEquiv_injective
import Theorems.hex_c6.hex_4a.Thm_GlobalTheory_Idele_mulEquiv_mul
import Theorems.hex_3e.hex_e8.Thm_GlobalTheory_Idele_mulEquiv_unitEmbedding_mk
import Theorems.hex_80.hex_cc.Thm_GlobalTheory_exists_variableChange_eq_latticeCurve
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_71.hex_d3.Thm_GlobalTheory_latticePoint_eq_iff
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
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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


attribute [local simp] GlobalTheory.EllipticCM.torsionIncl_mk

set_option autoImplicit false
open NumberField Neutral.B1 GlobalTheory.Idele GlobalTheory.ConjPoint Filter
open scoped nonZeroDivisors IntermediateField Topology
noncomputable section
open GlobalTheory GlobalTheory.EllipticCM
open WeierstrassCurve
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
namespace GlobalTheory.EllipticCM
namespace Transports
theorem _root_.solution {σ : ℂ ≃ₐ[K] ℂ} {t t' : (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)ˣ}
    {X : WeierstrassCurve ℂ} [X.IsElliptic] {𝔞 : FractionalIdeal (𝓞 K)⁰ K} {h𝔞 : 𝔞 ≠ 0}
    {ξ : (ℂ ⧸ idealSub 𝔞) ≃+ X.toAffine.Point} (h : Transports σ t h𝔞 ξ)
    (h' : Transports σ t' h𝔞 ξ) :
    ∃ c : Kˣ, t = IsDedekindDomain.FiniteAdeleRing.unitEmbedding (𝓞 K) K c * t' := by
  obtain ⟨η, ⟨hη, e⟩, -⟩ := h
  obtain ⟨η', ⟨hη', e'⟩, -⟩ := h'
  obtain ⟨L, C, hC⟩ := exists_variableChange_eq_latticeCurve (X.map (σ : ℂ →+* ℂ))
  obtain ⟨α, hα0, hα, a⟩ := hη.exists_mul hC
  obtain ⟨β, hβ0, hβ, b⟩ := hη'.exists_mul hC
  have h0 := Idele.smul_ne_zero t⁻¹ h𝔞
  obtain ⟨x₀, hx0, hx⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger h0
  have hx1 : algebraMap K ℂ (algebraMap (𝓞 K) K x₀) ≠ 0 := by simpa using hx0
  obtain ⟨y₀, -, hy⟩ := mem_idealSub.1 ((hβ (α * algebraMap K ℂ (algebraMap (𝓞 K) K x₀) / β)).2
    (by rw [mul_div_cancel₀ _ hβ0]; exact (hα _).1 (algebraMap_mem_idealSub.2 hx)))
  obtain ⟨c, hc⟩ : ∃ c : K, β * algebraMap K ℂ c = α :=
    ⟨y₀ / algebraMap (𝓞 K) K x₀, by rw [map_div₀, hy]; field_simp⟩
  have hc0 : c ≠ 0 := by rintro rfl; exact hα0 (by simpa using hc.symm)
  set u := IsDedekindDomain.FiniteAdeleRing.unitEmbedding (𝓞 K) K (Units.mk0 c hc0) with hu
  have hJ : t'⁻¹ • 𝔞 = u • t⁻¹ • 𝔞 := by
    ext y
    rw [smul_def u, hu, idealOf_unitEmbedding, FractionalIdeal.mem_singleton_mul]
    obtain ⟨y, rfl⟩ := mul_left_surjective₀ hc0 y
    rw [← algebraMap_mem_idealSub, hβ, map_mul, ← mul_assoc, hc, ← hα, algebraMap_mem_idealSub]
    exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨y', h, e⟩ => mul_left_cancel₀ hc0 e ▸ h⟩
  have hJ' : t'⁻¹ • 𝔞 = (u * t⁻¹) • 𝔞 := by rw [mul_smul, hJ]
  have key : t'⁻¹ = u * t⁻¹ := by
    refine mulEquiv_injective h𝔞 rfl hJ' ?_
    rw [mulEquiv_mul u t⁻¹ h𝔞 h0 rfl hJ]
    ext q
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (mulEquiv t⁻¹ h𝔞 rfl q)
    obtain ⟨y', hy'⟩ := Submodule.Quotient.mk_surjective _ (mulEquiv t'⁻¹ h𝔞 rfl q)
    have := (e' q).symm.trans (e q)
    rw [← hy, ← hy', torsionIncl_mk, torsionIncl_mk, a, b,
      (variableChangePoint_bijective C hC).1.eq_iff, latticePoint_eq_iff, ← hc, mul_assoc,
      ← mul_sub, ← hβ, ← map_mul, ← map_sub, algebraMap_mem_idealSub] at this
    rw [LinearEquiv.trans_apply, ← hy, ← hy']
    exact ((Submodule.Quotient.eq _).2 this).trans
      (mulEquiv_unitEmbedding_mk (Units.mk0 c hc0) h0 hJ y).symm
  exact ⟨Units.mk0 c hc0, by
    rw [← hu, mul_comm, ← inv_mul_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq]; exact key⟩
end Transports
end GlobalTheory.EllipticCM
