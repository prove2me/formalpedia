-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.exists_blockB_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:25:57.497943+00:00
-- url     : https://prove2.me/submissions/25ac81c5-80a9-43e2-b413-d898a80467ff

import Mathlib
import Definitions.hex_2e.hex_c4.Def_GroundTheory_AutomorphicForms_GL2_GJFEHeightsilinear
import Definitions.hex_70.hex_91.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockPoint
import Theorems.hex_62.hex_8a.Thm_GroundTheory_Automorphic_GodementJacquet_isSchwartzBruhat_indGL
import Theorems.hex_63.hex_54.Thm_GroundTheory_Automorphic_GodementJacquet_indGL_support
import Theorems.hex_0f.hex_5c.Thm_GroundTheory_Automorphic_GodementJacquet_integral_indGL_mul
import Theorems.hex_8a.hex_8e.Thm_GroundTheory_Automorphic_GodementJacquet_localMatrixFourier_indGL_mul_right
import Theorems.hex_06.hex_2a.Thm_GroundTheory_Automorphic_GodementJacquet_localMatrixFourier_indGL_mul_left
import Theorems.hex_02.hex_0a.Thm_GroundTheory_Automorphic_GodementJacquet_integrable_blockB
import Theorems.hex_10.hex_fa.Thm_GroundTheory_Automorphic_GodementJacquet_blockBForm_apply
import Theorems.hex_bb.hex_0c.Thm_GroundTheory_Automorphic_GodementJacquet_blockB_comm_H
import Theorems.hex_e7.hex_57.Thm_GroundTheory_Automorphic_GodementJacquet_blockB_indGL_smul
import Theorems.hex_e1.hex_68.Thm_GroundTheory_Automorphic_GodementJacquet_kernel_block
import Theorems.hex_88.hex_ad.Thm_GroundTheory_Automorphic_GodementJacquet_comp_mem_smoothVectors
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_db.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_congr
import Theorems.hex_60.hex_62.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_eq_qs_zpow
import Theorems.hex_e7.hex_bd.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_mul
import Theorems.hex_63.hex_7b.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_of_mem_integralGL
import Theorems.hex_af.hex_e4.Thm_GroundTheory_Automorphic_GodementJacquet_exists_smul_of_bilinear
import Theorems.hex_11.hex_78.Thm_GroundTheory_Automorphic_GodementJacquet_qs_ne_zero
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
variable [MeasurableSpace F] [BorelSpace F] [NeZero m]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [TotallyDisconnectedSpace H]
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (GL (Fin m) F × H) W}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (hσ : IsAdmissible σ) [σ.IsIrreducible] {α : ℂ} (hα0 : α ≠ 0)
    (hα : ∀ v, σ (centralUnif F m, 1) v = α • v)
    (hsupp : ∀ v : W, ∀ ℓ ∈ smoothVectors (Representation.dual σ),
      ∃ C : Set (GL (Fin m) F), IsCompact C ∧
        ∀ g, ℓ (σ (g, 1) v) ≠ 0 → ∃ j : ℤ, centralUnif F m ^ j * g ∈ C)
    (μ : Measure (GL (Fin m) F)) [μ.IsHaarMeasure] {ψ : AddChar F Circle} (hψ : Continuous ψ)
    (hψ1 : ψ ≠ 1) {s : ℂ} (hs : ‖α * qs F s ^ m‖ < 1)
    (hs' : ((LocalField.residueCard F : ℝ) ^ m) ^ (-(m : ℤ)) < ‖α * qs F s ^ m‖)
    {K : Subgroup (GL (Fin m) F)} (hKc : IsCompact (K : Set (GL (Fin m) F)))
    (hKo : IsOpen (K : Set (GL (Fin m) F))) (hKint : K ≤ integralGL F m)
    {K' : Subgroup H} (hK'c : IsCompact (K' : Set H)) (hK'o : IsOpen (K' : Set H)) :
    ∃ c : ℂ, ∀ Φ : Matrix (Fin m) (Fin m) F → ℂ, IsSchwartzBruhat Φ →
      ∀ u ∈ fixedVectors σ (K.prod K'), ∀ ℓ ∈ smoothVectors (Representation.dual σ),
        μ.real (K : Set (GL (Fin m) F)) * blockB μ σ (localMatrixFourier ψ Φ) u ℓ s =
          c * blockA μ σ Φ u ℓ s := by
  have hσs := hσ.1
  have : μ.IsMulRightInvariant := Measures.isMulRightInvariant_GL F m μ
  set e := indGL (K : Set (GL (Fin m) F)) with he_def
  have he : IsSchwartzBruhat e := isSchwartzBruhat_indGL hKc hKo
  have heK := indGL_support hKc
  set ê := localMatrixFourier ψ e with hê_def
  have hê : IsSchwartzBruhat ê := he.localMatrixFourier hψ hψ1
  have hint : ∀ w : W, ∀ ℓ ∈ smoothVectors (Representation.dual σ), Integrable
      (fun g : GL (Fin m) F => ê (g : Matrix (Fin m) (Fin m) F) * detPow g ((m : ℂ) - s) *
        ℓ (σ (g⁻¹, 1) w)) μ :=
    fun w ℓ hℓ => integrable_blockB hσs hα0 hα hsupp μ hê w hℓ hs'
  set b := blockBForm μ σ ê s hint with hb
  set 𝕂 := K.prod K'
  have h𝕂c : IsCompact (𝕂 : Set (GL (Fin m) F × H)) := by
    rw [Subgroup.coe_prod]; exact hKc.prod hK'c
  have h𝕂o : IsOpen (𝕂 : Set (GL (Fin m) F × H)) := by
    rw [Subgroup.coe_prod]; exact hKo.prod hK'o
  have hêR : ∀ k ∈ K, ∀ X, ê (X * (k : Matrix (Fin m) (Fin m) F)) = ê X := fun k hk X =>
    localMatrixFourier_indGL_mul_right hKint hk X
  have hêL : ∀ k ∈ K, ∀ X, ê ((k : Matrix (Fin m) (Fin m) F) * X) = ê X := fun k hk X =>
    localMatrixFourier_indGL_mul_left hKint hk X
  have hdetK : ∀ k ∈ K, ∀ a : ℂ, detPow k a = 1 := fun k hk a =>
    detPow_of_mem_integralGL (hKint hk) a
  have h11 : σ (1, 1) = 1 := by
    rw [show ((1, 1) : GL (Fin m) F × H) = 1 from rfl, map_one]
  have hdet1 : detPow (1 : GL (Fin m) F) s = 1 := detPow_of_mem_integralGL (one_mem _) s
  have hmem1 : ∀ k ∈ K, ((k, (1 : H)) : GL (Fin m) F × H) ∈ 𝕂 := fun k hk =>
    Subgroup.mem_prod.2 ⟨hk, K'.one_mem⟩
  have hmem2 : ∀ k' ∈ K', (((1 : GL (Fin m) F), k') : GL (Fin m) F × H) ∈ 𝕂 := fun k' hk' =>
    Subgroup.mem_prod.2 ⟨K.one_mem, hk'⟩
  have hμK : μ.real (K : Set (GL (Fin m) F)) ≠ 0 := by
    rw [measureReal_ne_zero_iff (hKc.measure_lt_top.ne)]
    exact (hKo.measure_pos μ ⟨1, K.one_mem⟩).ne'

  have hcommG : ∀ w : W, (∀ k ∈ K, σ (k, 1) w = w) → ∀ ℓ : Module.Dual ℂ W,
      ℓ ∈ smoothVectors (Representation.dual σ) → (∀ k ∈ K, ∀ v, ℓ (σ (k, 1) v) = ℓ v) →
      ∀ x : GL (Fin m) F, blockB μ σ ê (σ (x, 1) w) ℓ s = blockB μ σ ê w (ℓ ∘ₗ σ (x, 1)) s := by
    intro w hw ℓ hℓ hℓK x
    have hxKc : IsCompact (x • (K : Set (GL (Fin m) F))) := hKc.smul x
    have hxKo : IsOpen (x • (K : Set (GL (Fin m) F))) := hKo.smul x
    have hk := kernel_block hσs hα0 hα hsupp μ hψ hψ1 he (isSchwartzBruhat_indGL hxKc hxKo)
      (indGL_support hxKc) hs hs' w hℓ
    simp only [mul_assoc] at hk
    rw [integral_indGL_mul μ hxKo.measurableSet (x₀ := x) (fun g hg => ?_),
      integral_indGL_mul μ hKo.measurableSet (x₀ := 1) (fun g hg => ?_)] at hk
    · have hμx : μ.real (x • (K : Set (GL (Fin m) F))) = μ.real (K : Set (GL (Fin m) F)) := by
        simp only [measureReal_def, measure_smul]
      rw [hμx, blockB_indGL_smul, h11, Module.End.one_eq_id, LinearMap.comp_id, hdet1,
        one_mul] at hk
      have hμK' : ((μ.real (K : Set (GL (Fin m) F)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hμK
      have hdx : detPow x s ≠ 0 := by rw [detPow_eq_qs_zpow]; exact zpow_ne_zero _ (qs_ne_zero s)
      exact mul_left_cancel₀ hdx (mul_left_cancel₀ hμK' hk)
    · have hℓg : ℓ ∘ₗ σ (g, 1) = ℓ ∘ₗ σ (1, 1) := by
        ext v
        simp only [LinearMap.comp_apply]
        rw [hℓK g hg, show ((1, 1) : GL (Fin m) F × H) = 1 from rfl, map_one, Module.End.one_apply]
      rw [hdetK g hg, hdetK 1 (one_mem _), hℓg]
    · obtain ⟨k, hk, rfl⟩ := hg
      simp only [smul_eq_mul]
      rw [detPow_mul, hdetK k hk, mul_one,
        show ((x * k, (1 : H)) : GL (Fin m) F × H) = (x, 1) * (k, 1) by simp, map_mul,
        Module.End.mul_apply, hw k hk]
  have hinvR : ∀ u ∈ fixedVectors σ 𝕂, ∀ k ∈ 𝕂, ∀ l, b u (contragredient σ k l) = b u l := by
    intro u hu k hk l
    rw [blockBForm_apply, blockBForm_apply]
    simp only [blockB]
    obtain ⟨k₁, k₂⟩ := k
    obtain ⟨hk₁, hk₂⟩ := Subgroup.mem_prod.1 hk
    have hval : ∀ h : GL (Fin m) F, ((contragredient σ (k₁, k₂) l : smoothVectors
        (Representation.dual σ)) : Module.Dual ℂ W) (σ (h⁻¹, 1) u) =
        (l : Module.Dual ℂ W) (σ ((h * k₁)⁻¹, 1) u) := by
      intro h
      rw [contragredient_apply_apply, ← Module.End.mul_apply, ← map_mul]
      have e1 : ((k₁, k₂) : GL (Fin m) F × H)⁻¹ * (h⁻¹, 1) = ((h * k₁)⁻¹, 1) * (1, k₂⁻¹) := by
        ext <;> simp [mul_inv_rev]
      rw [e1, map_mul, Module.End.mul_apply, hu _ (hmem2 _ (K'.inv_mem hk₂))]
    simp only [hval]
    rw [← integral_mul_right_eq_self (fun h : GL (Fin m) F => ê (h : Matrix (Fin m) (Fin m) F) *
      detPow h ((m : ℂ) - s) * (l : Module.Dual ℂ W) (σ (h⁻¹, 1) u)) k₁]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    simp only
    rw [Units.val_mul, hêR k₁ hk₁, detPow_mul, hdetK k₁ hk₁, mul_one]
  have hinvL : ∀ l ∈ fixedVectors (contragredient σ) 𝕂, ∀ k ∈ 𝕂, ∀ w, b (σ k w) l = b w l := by
    intro l hl k hk w
    rw [blockBForm_apply, blockBForm_apply]
    simp only [blockB]
    obtain ⟨k₁, k₂⟩ := k
    obtain ⟨hk₁, hk₂⟩ := Subgroup.mem_prod.1 hk
    have hlinv := mem_fixedVectors_contragredient.1 hl
    have hval : ∀ h : GL (Fin m) F, (l : Module.Dual ℂ W) (σ (h⁻¹, 1) (σ (k₁, k₂) w)) =
        (l : Module.Dual ℂ W) (σ ((k₁⁻¹ * h)⁻¹, 1) w) := by
      intro h
      rw [← Module.End.mul_apply, ← map_mul]
      have e1 : ((h⁻¹, (1 : H)) : GL (Fin m) F × H) * (k₁, k₂) = (1, k₂) * ((k₁⁻¹ * h)⁻¹, 1) := by
        ext <;> simp [mul_inv_rev]
      rw [e1, map_mul, Module.End.mul_apply, hlinv _ (hmem2 _ hk₂)]
    simp only [hval]
    rw [← integral_mul_left_eq_self (fun h : GL (Fin m) F => ê (h : Matrix (Fin m) (Fin m) F) *
      detPow h ((m : ℂ) - s) * (l : Module.Dual ℂ W) (σ (h⁻¹, 1) w)) k₁⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    simp only
    rw [Units.val_mul, hêL _ (K.inv_mem hk₁), detPow_mul, hdetK _ (K.inv_mem hk₁), one_mul]
  have hcomm : ∀ u ∈ fixedVectors σ 𝕂, ∀ l ∈ fixedVectors (contragredient σ) 𝕂, ∀ z,
      b (σ z u) l = b u (contragredient σ z⁻¹ l) := by
    intro u hu l hl z
    obtain ⟨x, y⟩ := z
    rw [blockBForm_apply, blockBForm_apply]
    have hlinv := mem_fixedVectors_contragredient.1 hl
    have hz : σ (x, y) = σ (x, 1) * σ (1, y) := by
      rw [← map_mul]; congr 1; ext <;> simp
    rw [hz, Module.End.mul_apply]
    rw [hcommG (σ (1, y) u) (fun k hk => ?_) l l.2 (fun k hk v => hlinv _ (hmem1 k hk) v) x]
    · rw [blockB_comm_H]
      congr 1
      ext v
      simp only [LinearMap.comp_apply]
      rw [contragredient_apply_apply, inv_inv, hz, Module.End.mul_apply]
    · rw [← Module.End.mul_apply, ← map_mul,
        show ((k, (1 : H)) : GL (Fin m) F × H) * (1, y) = (1, y) * (k, 1) by ext <;> simp,
        map_mul, Module.End.mul_apply, hu _ (hmem1 k hk)]
  obtain ⟨c, hc⟩ := exists_smul_of_bilinear hσ h𝕂c h𝕂o b hinvR hinvL hcomm
  refine ⟨c, fun Φ hΦ u hu ℓ hℓ => ?_⟩
  have hk := kernel_block hσs hα0 hα hsupp μ hψ hψ1 hΦ he heK hs hs' u hℓ
  simp only [mul_assoc] at hk
  rw [integral_indGL_mul μ hKo.measurableSet (x₀ := 1) (fun g hg => ?_)] at hk
  · rw [hdet1, one_mul, h11, Module.End.one_apply] at hk
    rw [hk, blockA, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    have := hc u hu ⟨ℓ ∘ₗ σ (g, 1), comp_mem_smoothVectors hℓ _⟩
    rw [blockBForm_apply] at this
    simp only
    rw [this]
    simp only [LinearMap.comp_apply]
    ring
  · rw [hdetK g hg, hdet1, hu _ (hmem1 g hg), h11, Module.End.one_apply]
end GroundTheory.Automorphic.GodementJacquet
