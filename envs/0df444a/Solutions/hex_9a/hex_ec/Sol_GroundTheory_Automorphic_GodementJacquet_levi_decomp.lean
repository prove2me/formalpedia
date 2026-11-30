-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.levi_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:32:20.646105+00:00
-- url     : https://prove2.me/submissions/f493bcff-4b09-43e0-b6b9-9ff095071d81

import Mathlib
import Definitions.hex_26.hex_ec.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedParabolic
import Definitions.hex_e1.hex_6e.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedLevi
import Theorems.hex_2f.hex_d6.Thm_GroundTheory_Automorphic_GodementJacquet_cosetFamily_mem
import Theorems.hex_a3.hex_7e.Thm_GroundTheory_Automorphic_GodementJacquet_isSchwartzBruhat_matrixTensor
import Theorems.hex_d3.hex_c6.Thm_GroundTheory_Automorphic_GodementJacquet_exists_matrixTensor_decomp
import Theorems.hex_70.hex_a3.Thm_GroundTheory_Automorphic_GodementJacquet_localMatrixFourier_sum
import Theorems.hex_30.hex_90.Thm_GroundTheory_Automorphic_GodementJacquet_lintegral_lt_top_of_le_sum
import Theorems.hex_b9.hex_0e.Thm_GroundTheory_Automorphic_GodementJacquet_norm_leviIntegrand
import Theorems.hex_9e.hex_12.Thm_GroundTheory_Automorphic_GodementJacquet_norm_leviIntegrandB
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_da.hex_b6.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_norm
import Theorems.hex_db.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_congr
import Theorems.hex_28.hex_0f.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_const_mul
import Theorems.hex_72.hex_aa.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_sum
import Theorems.hex_2d.hex_a0.Thm_GroundTheory_Automorphic_GodementJacquet_integrable_add_unipMatrix
import Theorems.hex_1d.hex_8d.Thm_GroundTheory_Automorphic_GodementJacquet_integral_fourier_matrixTensor_add_unip
import Theorems.hex_e8.hex_ac.Thm_GroundTheory_Automorphic_GodementJacquet_integral_matrixTensor_add_unip
import Theorems.hex_ed.hex_16.Thm_GroundTheory_Automorphic_GodementJacquet_integral_norm_fourier_matrixTensor_add_unip
import Theorems.hex_fa.hex_a3.Thm_GroundTheory_Automorphic_GodementJacquet_integral_norm_matrixTensor_add_unip
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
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
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory GJMatrix
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {ψ : AddChar F Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) {γ : RatFunc ℂ}
    (hL : LeviFE F σ (inducedChar β) (measureM β ψ) ψ γ) {Φ : Matrix (Fin n) (Fin n) F → ℂ}
    (hΦ : IsSchwartzBruhat Φ) (w : W) {ℓ : Module.Dual ℂ W}
    (hℓ : ℓ ∈ smoothVectors (Representation.dual σ)) :
    (∃ s₁ : ℝ, ∀ s : ℂ, s₁ < s.re → ∫⁻ m, ‖leviIntegrand σ (inducedChar β)
        (fun X => ∫ u, ((‖Φ (X + unipMatrix F u)‖ : ℝ) : ℂ) ∂unipMeasure β ψ) w ℓ s m‖ₑ
          ∂measureM β ψ < ⊤) ∧
    (∃ s₁ : ℝ, ∀ s : ℂ, s.re < s₁ → ∫⁻ m, ‖leviIntegrandB σ (inducedChar β)
        (fun X => ∫ u, ((‖localMatrixFourier ψ Φ (X + unipMatrix F u)‖ : ℝ) : ℂ) ∂unipMeasure β ψ)
          w ℓ s m‖ₑ ∂measureM β ψ < ⊤) ∧
    RatFE F γ
      (fun s => ∫ m, leviIntegrand σ (inducedChar β)
        (fun X => ∫ u, Φ (X + unipMatrix F u) ∂unipMeasure β ψ) w ℓ s m ∂measureM β ψ)
      (fun s => ∫ m, leviIntegrandB σ (inducedChar β)
        (fun X => ∫ u, localMatrixFourier ψ Φ (X + unipMatrix F u) ∂unipMeasure β ψ) w ℓ s m
          ∂measureM β ψ) := by
  classical
  obtain ⟨S, c, hc⟩ := exists_matrixTensor_decomp hΦ
  set T : ℤ × (Fin n × Fin n → F) → Matrix (Fin n) (Fin n) F → ℂ :=
    fun p => matrixTensor (cosetFamily p) with hTdef
  set L : ℤ × (Fin n × Fin n → F) → Matrix (Fin n) (Fin n) F → ℂ :=
    fun p => leviTensor β fun s => cosetFamily p s.1 with hLdef
  set Lh : ℤ × (Fin n × Fin n → F) → Matrix (Fin n) (Fin n) F → ℂ :=
    fun p => leviTensorHat β ψ fun s => cosetFamily p s.1 with hLhdef
  set K : ℤ × (Fin n × Fin n → F) → ℂ := fun p => tensorConst β ψ (cosetFamily p) with hKdef
  have hTsb : ∀ p, IsSchwartzBruhat (T p) := fun p =>
    isSchwartzBruhat_matrixTensor fun ij => cosetFamily_mem p ij
  have hLev := fun p => hL (fun s => cosetFamily p s.1) (fun s => cosetFamily_mem p s.1) w ℓ hℓ
  choose sA hA using fun p => (hLev p).1
  choose sB hB using fun p => (hLev p).2.1
  have hR := fun p => (hLev p).2.2
  have hΦeq : Φ = fun X => ∑ p ∈ S, c p * T p X := funext hc

  have hΨA : ∀ X : Matrix (Fin n) (Fin n) F, (∀ i j, β i ≠ β j → X i j = 0) →
      ∫ u, Φ (X + unipMatrix F u) ∂unipMeasure β ψ = ∑ p ∈ S, c p * (K p * L p X) := by
    intro X hX
    rw [hΦeq]
    simp only
    rw [integral_finsetSum _ fun p _ =>
      (integrable_add_unipMatrix (unipMeasure β ψ) (hTsb p) hX).const_mul (c p)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_const_mul, integral_matrixTensor_add_unip ψ _ hX]
  have hΦh : ∀ Z, localMatrixFourier ψ Φ Z = ∑ p ∈ S, c p * localMatrixFourier ψ (T p) Z := by
    intro Z
    rw [hΦeq]
    exact localMatrixFourier_sum ψ hψ S c (fun p _ => hTsb p) Z
  have hΨB : ∀ X : Matrix (Fin n) (Fin n) F, (∀ i j, β i ≠ β j → X i j = 0) →
      ∫ u, localMatrixFourier ψ Φ (X + unipMatrix F u) ∂unipMeasure β ψ =
        ∑ p ∈ S, c p * (K p * Lh p X) := by
    intro X hX
    simp_rw [hΦh]
    rw [integral_finsetSum _ fun p _ =>
      (integrable_add_unipMatrix (unipMeasure β ψ) ((hTsb p).localMatrixFourier hψ hψ1) hX).const_mul
        (c p)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_const_mul, integral_fourier_matrixTensor_add_unip hψ hψ1
      (fun ij => cosetFamily_mem p ij) hX]
  set s₁ : ℝ := ∑ p ∈ S, (|sA p| + |sB p|) with hs₁
  have hsA : ∀ p ∈ S, sA p ≤ s₁ := fun p hp =>
    (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
      (Finset.single_le_sum (f := fun p => |sA p| + |sB p|)
        (fun p _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hp))
  have hsB : ∀ p ∈ S, -s₁ ≤ sB p := fun p hp => by
    have h1 : |sB p| ≤ s₁ := (le_add_of_nonneg_left (abs_nonneg _)).trans
      (Finset.single_le_sum (f := fun p => |sA p| + |sB p|)
        (fun p _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hp)
    linarith [neg_abs_le (sB p)]

  have hRsum : RatFE F γ
      (fun s => ∑ p ∈ S, c p * K p *
        ∫ m, leviIntegrand σ (inducedChar β) (L p) w ℓ s m ∂measureM β ψ)
      (fun s => ∑ p ∈ S, c p * K p *
        ∫ m, leviIntegrandB σ (inducedChar β) (Lh p) w ℓ s m ∂measureM β ψ) :=
    RatFE.sum S fun p _ => RatFE.const_mul (c p * K p) (hR p)
  have hptA : ∀ s : ℂ, ∀ m : levi F n β, leviIntegrand σ (inducedChar β)
      (fun X => ∫ u, Φ (X + unipMatrix F u) ∂unipMeasure β ψ) w ℓ s m =
        ∑ p ∈ S, c p * K p * leviIntegrand σ (inducedChar β) (L p) w ℓ s m := by
    intro s m
    simp only [leviIntegrand]
    rw [hΨA _ (mem_levi.1 m.2), Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hptB : ∀ s : ℂ, ∀ m : levi F n β, leviIntegrandB σ (inducedChar β)
      (fun X => ∫ u, localMatrixFourier ψ Φ (X + unipMatrix F u) ∂unipMeasure β ψ) w ℓ s m =
        ∑ p ∈ S, c p * K p * leviIntegrandB σ (inducedChar β) (Lh p) w ℓ s m := by
    intro s m
    simp only [leviIntegrandB]
    rw [hΨB _ (mem_levi.1 m.2), Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring

  have hnA : ∀ m : levi F n β, ∫ u, ‖Φ (((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) +
      unipMatrix F u)‖ ∂unipMeasure β ψ ≤ ∑ p ∈ S, ‖c p‖ *
        (‖tensorConst β ψ (fun ij x => ((‖cosetFamily p ij x‖ : ℝ) : ℂ))‖ *
          ‖L p ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)‖) := by
    intro m
    have hX := mem_levi.1 m.2
    have hint : ∀ p, Integrable (fun u => T p (((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) +
        unipMatrix F u)) (unipMeasure β ψ) := fun p =>
      integrable_add_unipMatrix (unipMeasure β ψ) (hTsb p) hX
    calc ∫ u, ‖Φ (((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) + unipMatrix F u)‖
          ∂unipMeasure β ψ
        ≤ ∫ u, ∑ p ∈ S, ‖c p‖ * ‖T p (((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) +
            unipMatrix F u)‖ ∂unipMeasure β ψ := by
          refine integral_mono (integrable_add_unipMatrix (unipMeasure β ψ) hΦ hX).norm
            (integrable_finsetSum _ fun p _ => (hint p).norm.const_mul _) fun u => ?_
          rw [hc]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun p _ => norm_mul _ _
      _ = ∑ p ∈ S, ‖c p‖ * (‖tensorConst β ψ (fun ij x => ((‖cosetFamily p ij x‖ : ℝ) : ℂ))‖ *
            ‖L p ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)‖) := by
          rw [integral_finsetSum _ fun p _ => (hint p).norm.const_mul _]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [integral_const_mul, integral_norm_matrixTensor_add_unip ψ _ hX]
  choose C hC0 hC using fun p => integral_norm_fourier_matrixTensor_add_unip (β := β) (ψ := ψ)
    (cosetFamily p)
  have hnB : ∀ m : levi F n β, ∫ u, ‖localMatrixFourier ψ Φ
      (((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) + unipMatrix F u)‖ ∂unipMeasure β ψ ≤
        ∑ p ∈ S, ‖c p‖ * (C p * ‖Lh p ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)‖) := by
    intro m
    have hX := mem_levi.1 m.2
    have hint : ∀ p, Integrable (fun u => localMatrixFourier ψ (T p)
        (((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) + unipMatrix F u)) (unipMeasure β ψ) :=
      fun p => integrable_add_unipMatrix (unipMeasure β ψ) ((hTsb p).localMatrixFourier hψ hψ1) hX
    calc ∫ u, ‖localMatrixFourier ψ Φ (((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) +
          unipMatrix F u)‖ ∂unipMeasure β ψ
        ≤ ∫ u, ∑ p ∈ S, ‖c p‖ * ‖localMatrixFourier ψ (T p)
            (((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) + unipMatrix F u)‖
              ∂unipMeasure β ψ := by
          refine integral_mono (integrable_add_unipMatrix (unipMeasure β ψ)
            (hΦ.localMatrixFourier hψ hψ1) hX).norm
            (integrable_finsetSum _ fun p _ => (hint p).norm.const_mul _) fun u => ?_
          rw [hΦh]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun p _ => norm_mul _ _
      _ = ∑ p ∈ S, ‖c p‖ * (C p * ‖Lh p ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)‖) := by
          rw [integral_finsetSum _ fun p _ => (hint p).norm.const_mul _]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [integral_const_mul, hC p hX]
  have hnorm : ∀ (m : levi F n β) (Ξ : Matrix (Fin n) (Fin n) F → ℂ),
      ‖∫ u, ((‖Ξ (((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) + unipMatrix F u)‖ : ℝ) : ℂ)
        ∂unipMeasure β ψ‖ =
        ∫ u, ‖Ξ (((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) + unipMatrix F u)‖
          ∂unipMeasure β ψ := fun m Ξ => by
    rw [integral_complex_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine ⟨⟨s₁, fun s hs => ?_⟩, ⟨-s₁, fun s hs => ?_⟩, hRsum.congr ⟨s₁, fun s hs => ?_⟩
    ⟨-s₁, fun s hs => ?_⟩⟩
  · refine lintegral_lt_top_of_le_sum (S := S)
      (a := fun p => ‖c p‖ * ‖tensorConst β ψ (fun ij x => ((‖cosetFamily p ij x‖ : ℝ) : ℂ))‖)
      (fun p => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun p hp => hA p s (lt_of_le_of_lt (hsA p hp) hs)) fun m => ?_
    rw [norm_leviIntegrand, hnorm]
    refine (mul_le_mul_of_nonneg_right (hnA m) (norm_nonneg _)).trans (le_of_eq ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [norm_leviIntegrand]
    ring
  · refine lintegral_lt_top_of_le_sum (S := S) (a := fun p => ‖c p‖ * C p)
      (fun p => mul_nonneg (norm_nonneg _) (hC0 p))
      (fun p hp => hB p s (lt_of_lt_of_le hs (hsB p hp))) fun m => ?_
    rw [norm_leviIntegrandB, hnorm]
    refine (mul_le_mul_of_nonneg_right (hnB m) (norm_nonneg _)).trans (le_of_eq ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [norm_leviIntegrandB]
    ring
  · simp_rw [hptA s]
    rw [integral_finsetSum _ fun p hp =>
      (hA p s (lt_of_le_of_lt (hsA p hp) hs)).const_mul (c p * K p)]
    exact Finset.sum_congr rfl fun p _ => integral_const_mul _ _
  · simp_rw [hptB s]
    rw [integral_finsetSum _ fun p hp =>
      (hB p s (lt_of_lt_of_le hs (hsB p hp))).const_mul (c p * K p)]
    exact Finset.sum_congr rfl fun p _ => integral_const_mul _ _
end GroundTheory.Automorphic.GodementJacquet
