-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.finSection_restrictedTensor2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:07:41.198344+00:00
-- url     : https://prove2.me/submissions/3194442f-3aea-4f6a-a408-68d039dc322a

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_c7.hex_a7.Thm_GroundTheory_Automorphic_GodementSection_continuous_localChar
import Theorems.hex_21.hex_3a.Thm_GroundTheory_Automorphic_GodementSection_awayFactor_eq_of_forall
import Theorems.hex_6e.hex_62.Thm_GroundTheory_Automorphic_GodementSection_integral_indicator_mul_awayFactor
import Theorems.hex_81.hex_27.Thm_GroundTheory_Automorphic_GodementSection_finIntegrand_restrictedTensor2
import Theorems.hex_1a.hex_3d.Thm_GroundTheory_Automorphic_GodementSection_finChar_det_mul_finMod_det
import Theorems.hex_e7.hex_c3.Thm_GroundTheory_Automorphic_GodementSection_conductor_mul_inv_primes
import Theorems.hex_04.hex_8b.Thm_GroundTheory_Automorphic_GodementSection_quasiCharExponent_localChar_mul_inv
import Theorems.hex_99.hex_26.Thm_GroundTheory_Automorphic_GodementSection_measurable_awayFactor
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_1a.hex_0b.Thm_GroundTheory_Automorphic_GodementSectionLocal_integrable_localSectionIntegrand
import Theorems.hex_e4.hex_20.Thm_GroundTheory_Automorphic_GodementSection_integral_finiteIdele_prod_local_mul
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_44.hex_26.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_bot
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Global.HeckeCharacter.coeffTerm_bot
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_circleToUnits
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply


attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar

set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Matrix Filter
  Topology
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution (χ₁ χ₂ : HeckeCharacter K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) {Ψ : ∀ v : S, (Fin 2 → v.1.adicCompletion K) → ℂ}
    (hΨ : ∀ v, Ψ v ∈ GodementSectionLocal.schwartzBruhat2 (v.1.adicCompletion K))
    (hχ₁ : ∀ v, v.asIdeal ∣ χ₁.conductor → v ∈ S) (hχ₂ : ∀ v, v.asIdeal ∣ χ₂.conductor → v ∈ S)
    {s : ℂ} (hs : 1 < 2 * s.re) {g : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)}
    (hg : ∀ v ∉ S, glAt v g ∈ GLnLocal.integralGL (v.adicCompletion K) 2) :
    finSection χ₁ χ₂ s (restrictedTensor2 S Ψ) g =
      (∏ v : S, GodementSectionLocal.localSection (localChar χ₁ v.1) (localChar χ₂ v.1) s (Ψ v)
        (glAt v.1 g)) * partialLFunction (χ₁ * χ₂⁻¹) S (2 * s) := by
  set μ := χ₁ * χ₂⁻¹ with hμ
  have hμS := conductor_mul_inv_primes χ₁ χ₂ S hχ₁ hχ₂
  set Fv : ∀ v : S, (v.1.adicCompletion K)ˣ → ℂ := fun v a ↦
    GodementSectionLocal.slice (Ψ v) (glAt v.1 g) (a : v.1.adicCompletion K) *
      (((localChar χ₁ v.1 * (localChar χ₂ v.1)⁻¹) a : ℂˣ) : ℂ) *
      ((LocalField.modulus (a : v.1.adicCompletion K) : ℝ) : ℂ) ^ (2 * s) with hFv
  have hFvi : ∀ v, Integrable (Fv v) (LocalField.multHaar (v.1.adicCompletion K)) := fun v ↦
    GodementSectionLocal.integrable_localSectionIntegrand (continuous_localChar χ₁ v.1)
      (continuous_localChar χ₂ v.1)
      (by rw [quasiCharExponent_localChar_mul_inv, neg_zero]; linarith) (hΨ v) (glAt v.1 g)
  obtain ⟨hint, heq⟩ := integral_indicator_mul_awayFactor μ S hμS (z := 2 * s) (by simpa using hs)
  have hind : (finUnitsAt S ⁻¹' intUnitsAtS S).indicator (awayFactor μ S (2 * s)) =
      fun b ↦ (if ∀ v ∈ S, finiteComponent v b ∈
        (Submonoid.ofClass (v.adicCompletionIntegers K)).units then (1 : ℂ) else 0) *
        awayFactor μ S (2 * s) b := by
    funext b
    by_cases hb : ∀ v ∈ S, finiteComponent v b ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units
    · have hb' : b ∈ finUnitsAt S ⁻¹' intUnitsAtS S := fun v _ ↦ hb v.1 v.2
      rw [Set.indicator_of_mem hb', if_pos hb, one_mul]
    · have hb' : b ∉ finUnitsAt S ⁻¹' intUnitsAtS S := fun h ↦ hb fun v hv ↦ h ⟨v, hv⟩ (Set.mem_univ _)
      rw [Set.indicator_of_notMem hb', if_neg hb, zero_mul]
  obtain ⟨-, hdec⟩ := integral_finiteIdele_prod_local_mul S Fv hFvi (measurable_awayFactor μ S (2 * s))
    (fun b b' h ↦ awayFactor_eq_of_forall μ S (2 * s) h) (by rw [hind]; exact hint)
  have hintegrand : (fun b : (FiniteAdeleRing (𝓞 K) K)ˣ ↦
      restrictedTensor2 S Ψ (![0, (b : FiniteAdeleRing (𝓞 K) K)] ᵥ*
        (g : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K))) *
        (finChar μ b : ℂ) * ((finMod b : ℝ) : ℂ) ^ (2 * s)) =
      fun b ↦ (∏ v : S, Fv v (finUnitAt v.1 b)) * awayFactor μ S (2 * s) b :=
    funext fun b ↦ finIntegrand_restrictedTensor2 χ₁ χ₂ S Ψ hg s b
  have hloc : ∀ v : S, ∫ a, Fv v a ∂LocalField.multHaar (v.1.adicCompletion K) =
      LocalField.localZeta (GodementSectionLocal.slice (Ψ v) (glAt v.1 g))
        (localChar χ₁ v.1 * (localChar χ₂ v.1)⁻¹) (2 * s) := fun v ↦ rfl
  rw [finSection, hintegrand, hdec, hind, heq, finChar_det_mul_finMod_det χ₁ S hχ₁ hg s,
    ← Finset.prod_coe_sort S]
  simp only [hloc, GodementSectionLocal.localSection, GodementSectionLocal.detU,
    Finset.prod_mul_distrib]
  ring
end GroundTheory.Automorphic.GodementSection
