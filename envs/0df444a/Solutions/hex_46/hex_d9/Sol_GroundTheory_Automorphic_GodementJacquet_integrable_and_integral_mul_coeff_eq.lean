-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.integrable_and_integral_mul_coeff_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:15:51.992944+00:00
-- url     : https://prove2.me/submissions/64f22c7c-b7b6-4f8f-970a-ab6168ff3711

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_74.hex_4a.Def_GroundTheory_AutomorphicForms_MeasuresParabolic
import Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_da.hex_b6.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_norm
import Theorems.hex_c2.hex_b8.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_mul
import Theorems.hex_53.hex_48.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_unique
import Theorems.hex_b4.hex_a0.Thm_GroundTheory_Automorphic_GodementJacquet_hasSum_integral_shell
import Theorems.hex_17.hex_04.Thm_GroundTheory_Automorphic_GodementJacquet_integral_mul_coeff_eq
import Theorems.hex_46.hex_d3.Thm_GroundTheory_Automorphic_GodementJacquet_isLocallyConstant_of_mul_right
import Theorems.hex_e7.hex_04.Thm_GroundTheory_Automorphic_GodementJacquet_lintegral_eq_tsum_shell
import Theorems.hex_28.hex_c1.Thm_GroundTheory_Automorphic_GodementJacquet_lintegral_norm_mul_coeff_le
import Theorems.hex_3e.hex_3d.Thm_GroundTheory_Automorphic_GodementJacquet_measurableSet_shell
import Theorems.hex_41.hex_63.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_mul
import Theorems.hex_19.hex_4b.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_of_mem_integralGL
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_b1.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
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
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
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



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Measures GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {α : Type*} [LinearOrder α] {β : Fin n → α} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (levi F n β) W} [MeasurableSpace (GL (Fin n) F)]
  [BorelSpace (GL (Fin n) F)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure]
    {K : Subgroup (GL (Fin n) F)} (hKc : IsCompact (K : Set (GL (Fin n) F)))
    (hKo : IsOpen (K : Set (GL (Fin n) F))) (hK0 : ∀ k ∈ K, k ∈ integralGL F n)
    {lam : Module.Dual ℂ (parabolicIndSpace F n β σ)}
    (hlam : ∀ k ∈ K, ∀ ψ, lam (parabolicInd F n β σ k ψ) = lam ψ)
    {φ : parabolicIndSpace F n β σ} (hφ : φ ∈ fixedVectors (parabolicInd F n β σ) K)
    {R : Finset (GL (Fin n) F)} {ℓ : GL (Fin n) F → Module.Dual ℂ W}
    (hdec : ∀ ψ ∈ fixedVectors (parabolicInd F n β σ) K,
      lam ψ = ∑ x ∈ R, ℓ x ((ψ : GL (Fin n) F → W) x))
    {H : GL (Fin n) F → ℂ} (hHl : ∀ k ∈ K, ∀ g, H (k * g) = H g)
    (hHr : ∀ k ∈ K, ∀ g, H (g * k) = H g)
    (hHc : ∀ j : ℤ, HasCompactSupport ({g : GL (Fin n) F | ordDet g = j}.indicator H))
    (hint : ∀ x ∈ R, Integrable (fun g => H g * ℓ x ((φ : GL (Fin n) F → W) (x * g))) μ) :
    Integrable (fun g => H g * lam (parabolicInd F n β σ g φ)) μ ∧
      ∫ g, H g * lam (parabolicInd F n β σ g φ) ∂μ =
        ∑ x ∈ R, ∫ g, H g * ℓ x ((φ : GL (Fin n) F → W) (x * g)) ∂μ := by
  classical
  set h : ℤ → GL (Fin n) F → ℂ := fun j => {g : GL (Fin n) F | ordDet g = j}.indicator H
    with hhdef
  have hordl : ∀ k ∈ K, ∀ g, ordDet (k * g) = ordDet g := fun k hk g => by
    rw [ordDet_mul, ordDet_of_mem_integralGL (hK0 k hk), zero_add]
  have hordr : ∀ k ∈ K, ∀ g, ordDet (g * k) = ordDet g := fun k hk g => by
    rw [ordDet_mul, ordDet_of_mem_integralGL (hK0 k hk), add_zero]
  have hhl : ∀ j, ∀ k ∈ K, ∀ g, h j (k * g) = h j g := fun j k hk g => by
    simp only [h, Set.indicator_apply, Set.mem_ofPred_eq, hordl k hk, hHl k hk]
  have hhr : ∀ j, ∀ k ∈ K, ∀ g, h j (g * k) = h j g := fun j k hk g => by
    simp only [h, Set.indicator_apply, Set.mem_ofPred_eq, hordr k hk, hHr k hk]
  have hcont : ∀ G' : GL (Fin n) F → ℂ, (∀ g, ∀ k ∈ K, G' (g * k) = G' g) → Continuous G' :=
    fun G' hG' => (isLocallyConstant_of_mul_right hKo hG').continuous
  have hfr : ∀ g, ∀ k ∈ K, lam (parabolicInd F n β σ (g * k) φ) =
      lam (parabolicInd F n β σ g φ) := fun g k hk => by
    rw [map_mul, Module.End.mul_apply, show parabolicInd F n β σ k φ = φ from hφ k hk]
  have hφr : ∀ x g, ∀ k ∈ K, (φ : GL (Fin n) F → W) (x * (g * k)) =
      (φ : GL (Fin n) F → W) (x * g) := fun x g k hk => by
    have := congrArg (fun ψ : parabolicIndSpace F n β σ => (ψ : GL (Fin n) F → W) (x * g))
      (hφ k hk)
    simp only [coe_indRep_apply] at this
    rw [← mul_assoc, this]
  have hhf : ∀ j, Integrable (fun g => ‖h j g * lam (parabolicInd F n β σ g φ)‖) μ := fun j =>
    ((hcont _ fun g k' hk' => by rw [hhr j k' hk', hfr g k' hk']).norm).integrable_of_hasCompactSupport
      (hHc j).mul_right.norm
  have hhint : ∀ j, ∀ x ∈ R, Integrable (fun g => ‖h j g‖ *
      ‖ℓ x ((φ : GL (Fin n) F → W) (x * g))‖) μ := fun j x _ =>
    ((hcont _ fun g k' hk' => by rw [hhr j k' hk']).norm.mul
      (hcont _ fun g k' hk' => by rw [hφr x g k' hk']).norm).integrable_of_hasCompactSupport
      (hHc j).norm.mul_right

  have hInt : Integrable (fun g => H g * lam (parabolicInd F n β σ g φ)) μ := by
    refine ⟨(hcont _ fun g k hk => by rw [hHr k hk, hfr g k hk]).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [← ofReal_norm]
    rw [lintegral_eq_tsum_shell]
    have hterm : ∀ j : ℤ, ∫⁻ g in {g : GL (Fin n) F | ordDet g = j},
        ENNReal.ofReal ‖H g * lam (parabolicInd F n β σ g φ)‖ ∂μ ≤
        ∑ x ∈ R, ∫⁻ g in {g : GL (Fin n) F | ordDet g = j},
          ENNReal.ofReal ‖H g * ℓ x ((φ : GL (Fin n) F → W) (x * g))‖ ∂μ := by
      intro j
      have e1 : ∀ g, {g : GL (Fin n) F | ordDet g = j}.indicator (fun g =>
          ENNReal.ofReal ‖H g * lam (parabolicInd F n β σ g φ)‖) g =
          ENNReal.ofReal ‖h j g * lam (parabolicInd F n β σ g φ)‖ := by
        intro g
        by_cases hg : g ∈ {g : GL (Fin n) F | ordDet g = j}
        · simp [h, Set.indicator_of_mem hg]
        · simp [h, Set.indicator_of_notMem hg]
      have e2 : ∀ x g, {g : GL (Fin n) F | ordDet g = j}.indicator (fun g =>
          ENNReal.ofReal ‖H g * ℓ x ((φ : GL (Fin n) F → W) (x * g))‖) g =
          ENNReal.ofReal (‖h j g‖ * ‖ℓ x ((φ : GL (Fin n) F → W) (x * g))‖) := by
        intro x g
        by_cases hg : g ∈ {g : GL (Fin n) F | ordDet g = j}
        · simp [h, Set.indicator_of_mem hg]
        · simp [h, Set.indicator_of_notMem hg]
      rw [← lintegral_indicator (measurableSet_shell j), lintegral_congr e1]
      simp_rw [← lintegral_indicator (measurableSet_shell j), e2]
      exact lintegral_norm_mul_coeff_le μ hKc hKo hlam hφ hdec (hHc j) (hhl j) (hhr j) (hhf j)
        (hhint j)
    calc ∑' j : ℤ, ∫⁻ g in {g : GL (Fin n) F | ordDet g = j},
          ENNReal.ofReal ‖H g * lam (parabolicInd F n β σ g φ)‖ ∂μ
        ≤ ∑' j : ℤ, ∑ x ∈ R, ∫⁻ g in {g : GL (Fin n) F | ordDet g = j},
            ENNReal.ofReal ‖H g * ℓ x ((φ : GL (Fin n) F → W) (x * g))‖ ∂μ :=
          ENNReal.tsum_le_tsum hterm
      _ = ∑ x ∈ R, ∫⁻ g, ENNReal.ofReal ‖H g * ℓ x ((φ : GL (Fin n) F → W) (x * g))‖ ∂μ := by
          rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
          exact Finset.sum_congr rfl fun x _ => (lintegral_eq_tsum_shell μ _).symm
      _ < ⊤ := by
          refine ENNReal.sum_lt_top.2 fun x hx => ?_
          have := (hint x hx).2
          simpa [HasFiniteIntegral, ofReal_norm] using this
  refine ⟨hInt, ?_⟩
  have hZsum := hasSum_integral_shell μ hInt
  have hTsum : ∀ x ∈ R, HasSum (fun j : ℤ => ∫ g in {g : GL (Fin n) F | ordDet g = j},
      H g * ℓ x ((φ : GL (Fin n) F → W) (x * g)) ∂μ)
      (∫ g, H g * ℓ x ((φ : GL (Fin n) F → W) (x * g)) ∂μ) := fun x hx =>
    hasSum_integral_shell μ (hint x hx)
  have hsum := hasSum_sum hTsum
  have hshell_eq : ∀ j : ℤ, ∫ g in {g : GL (Fin n) F | ordDet g = j},
      H g * lam (parabolicInd F n β σ g φ) ∂μ =
      ∑ x ∈ R, ∫ g in {g : GL (Fin n) F | ordDet g = j},
        H g * ℓ x ((φ : GL (Fin n) F → W) (x * g)) ∂μ := by
    intro j
    rw [← integral_indicator (measurableSet_shell j)]
    simp_rw [Set.indicator_mul_left _ H]
    rw [integral_mul_coeff_eq μ hKc hKo hφ hdec (hHc j) (hhl j) (hhr j)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← integral_indicator (measurableSet_shell j)]
    simp_rw [Set.indicator_mul_left _ H]
  refine hZsum.unique ?_
  convert hsum using 1
  funext j
  exact hshell_eq j
end GroundTheory.Automorphic.GodementJacquet
