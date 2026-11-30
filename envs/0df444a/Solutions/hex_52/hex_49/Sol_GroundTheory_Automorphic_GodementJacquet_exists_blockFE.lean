-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.exists_blockFE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:41:29.707538+00:00
-- url     : https://prove2.me/submissions/aa150dd7-f735-43b2-8073-54096bea1973

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_70.hex_91.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockPoint
import Definitions.hex_44.hex_1c.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlock
import Theorems.hex_d8.hex_3b.Thm_GroundTheory_Automorphic_GodementJacquet_denom_eval_ne_zero_of_div
import Theorems.hex_81.hex_21.Thm_GroundTheory_Automorphic_GodementJacquet_exists_poly_eval_inv
import Theorems.hex_be.hex_ac.Thm_GroundTheory_Automorphic_GodementJacquet_qs_natCast_sub
import Theorems.hex_bd.hex_3e.Thm_GroundTheory_Automorphic_GodementJacquet_norm_mul_qs_pow_lt_one
import Theorems.hex_e4.hex_6d.Thm_GroundTheory_Automorphic_GodementJacquet_lt_norm_mul_qs_pow
import Theorems.hex_29.hex_b1.Thm_P2M_GroundTheory_Automorphic_GodementJacquet_exists_fixed_prod__040964295ab3
import Theorems.hex_24.hex_0d.Thm_GroundTheory_Automorphic_GodementJacquet_blockA_indGL
import Theorems.hex_9f.hex_9f.Thm_GroundTheory_Automorphic_GodementJacquet_blockB_mul_blockA_eq
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_40.hex_72.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_congruenceSubgroup
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_b8.hex_b9.Thm_GroundTheory_Automorphic_GodementJacquet_IsCentralCoeff_exists_eq_div_zeta
import Theorems.hex_d5.hex_dd.Thm_GroundTheory_Automorphic_GodementJacquet_IsCentralCoeff_inv
import Theorems.hex_da.hex_b6.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_norm
import Theorems.hex_d1.hex_b7.Thm_GroundTheory_Automorphic_GodementJacquet_eq_of_eval_eq_of_infinite
import Theorems.hex_41.hex_05.Thm_GroundTheory_Automorphic_GodementJacquet_eval_div_algebraMap
import Theorems.hex_c0.hex_48.Thm_GroundTheory_Automorphic_GodementJacquet_integrable_blockA
import Theorems.hex_02.hex_0a.Thm_GroundTheory_Automorphic_GodementJacquet_integrable_blockB
import Theorems.hex_ee.hex_84.Thm_GroundTheory_Automorphic_GodementJacquet_isCentralCoeff_coeff
import Theorems.hex_62.hex_8a.Thm_GroundTheory_Automorphic_GodementJacquet_isSchwartzBruhat_indGL
import Theorems.hex_a8.hex_4f.Thm_GroundTheory_Automorphic_GodementJacquet_norm_inv_mul_qs_sub_lt_one
import Theorems.hex_ee.hex_08.Thm_GroundTheory_Automorphic_GodementJacquet_norm_qs
import Theorems.hex_11.hex_78.Thm_GroundTheory_Automorphic_GodementJacquet_qs_ne_zero
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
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
import Theorems.hex_df.hex_fe.Thm_GroundTheory_Automorphic_exists_ne_zero_of_isIrreducible
import Theorems.hex_a8.hex_dc.Thm_GroundTheory_Automorphic_fixedContragredientEquiv_apply
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_e7.hex_5a.Thm_GroundTheory_Automorphic_restrictFixed_apply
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
import Theorems.hex_95.hex_79.Thm_GroundTheory_LocalField_one_lt_residueCard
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
open GLnLocal MeasureTheory Polynomial GJMatrix
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {m : ℕ} [NeZero m] [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [TotallyDisconnectedSpace H]
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (GL (Fin m) F × H) W}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (μ : Measure (GL (Fin m) F)) [μ.IsHaarMeasure] (hσ : IsAdmissible σ)
    [σ.IsIrreducible] {ψ : AddChar F Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) {α : ℂ}
    (hα : ∀ v, σ (centralUnif F m, 1) v = α • v)
    (hsupp : ∀ v : W, ∀ ℓ ∈ smoothVectors (Representation.dual σ),
      ∃ C : Set (GL (Fin m) F), IsCompact C ∧
        ∀ g, ℓ (σ (g, 1) v) ≠ 0 → ∃ j : ℤ, centralUnif F m ^ j * g ∈ C) :
    ∃ γ : RatFunc ℂ, ∃ s₁ : ℝ, ∀ Φ : Matrix (Fin m) (Fin m) F → ℂ, IsSchwartzBruhat Φ → ∀ v : W,
      ∀ ℓ ∈ smoothVectors (Representation.dual σ),
        (∀ s : ℂ, s₁ < s.re → Integrable (fun g : GL (Fin m) F =>
          Φ (g : Matrix (Fin m) (Fin m) F) * detPow g s * ℓ (σ (g, 1) v)) μ) ∧
        (∀ s : ℂ, s.re < -s₁ → Integrable (fun g : GL (Fin m) F =>
          GJMatrix.localMatrixFourier ψ Φ (g : Matrix (Fin m) (Fin m) F) * detPow g (m - s) *
            ℓ (σ (g⁻¹, 1) v)) μ) ∧
        RatFE F γ (blockA μ σ Φ v ℓ) (blockB μ σ (GJMatrix.localMatrixFourier ψ Φ) v ℓ) := by
  classical

  obtain ⟨v₀, hv₀ne⟩ := exists_ne_zero_of_isIrreducible (ρ := σ)
  have hα0 : α ≠ 0 := by
    intro h0
    apply hv₀ne
    have h1 := hα v₀
    rw [h0, zero_smul] at h1
    have h2 := congrArg (σ ((centralUnif F m, (1 : H))⁻¹)) h1
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
      map_zero] at h2

  obtain ⟨r₀, K₀', hK₀'c, hK₀'o, hv₀⟩ := exists_fixed_prod₀ hσ.1 v₀
  set 𝕂₀ := (congruenceSubgroup F m r₀).prod K₀'
  have h𝕂₀c : IsCompact (𝕂₀ : Set (GL (Fin m) F × H)) := by
    rw [Subgroup.coe_prod]; exact (isCompact_congruenceSubgroup F m r₀).prod hK₀'c
  have h𝕂₀o : IsOpen (𝕂₀ : Set (GL (Fin m) F × H)) := by
    rw [Subgroup.coe_prod]; exact (isOpen_congruenceSubgroup F m r₀).prod hK₀'o
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ (fixedVectors σ 𝕂₀), φ ⟨v₀, hv₀⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv₀ne (congrArg Subtype.val ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 h))
  set ef := fixedContragredientEquiv hσ.1 h𝕂₀c h𝕂₀o with hef
  set ℓ₀ : Module.Dual ℂ W := (((ef.symm φ : fixedVectors (contragredient σ) 𝕂₀) :
    smoothVectors (Representation.dual σ)) : Module.Dual ℂ W) with hℓ₀def
  have hℓ₀ : ℓ₀ ∈ smoothVectors (Representation.dual σ) :=
    ((ef.symm φ : fixedVectors (contragredient σ) 𝕂₀) : smoothVectors (Representation.dual σ)).2
  have hℓ₀v₀ : ℓ₀ v₀ ≠ 0 := by
    have h := congrArg (fun f : Module.Dual ℂ (fixedVectors σ 𝕂₀) => f ⟨v₀, hv₀⟩)
      (ef.apply_symm_apply φ)
    rw [hef, fixedContragredientEquiv_apply, restrictFixed_apply] at h
    rw [hℓ₀def, hef, h]
    exact hφ
  set K₀ : Set (GL (Fin m) F) := (congruenceSubgroup F m r₀ : Set (GL (Fin m) F))
  have he₀ : IsSchwartzBruhat (indGL K₀) := isSchwartzBruhat_indGL
    (isCompact_congruenceSubgroup F m r₀) (isOpen_congruenceSubgroup F m r₀)
  set A₀ : ℂ := (μ.real K₀ : ℂ) * ℓ₀ v₀ with hA₀def
  have hA₀ : A₀ ≠ 0 := by
    refine mul_ne_zero ?_ hℓ₀v₀
    have : μ.real K₀ ≠ 0 := by
      rw [measureReal_ne_zero_iff ((isCompact_congruenceSubgroup F m r₀).measure_lt_top.ne)]
      exact ((isOpen_congruenceSubgroup F m r₀).measure_pos μ ⟨1, one_mem _⟩).ne'
    exact_mod_cast this
  have hA₀s : ∀ s, blockA μ σ (indGL K₀) v₀ ℓ₀ s = A₀ := fun s => blockA_indGL μ hv₀ ℓ₀ s

  set a : ℝ := Real.logb (LocalField.residueCard F) ‖α‖ / m with ha
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)

  have hdual : ∀ {v : W} {ℓ : Module.Dual ℂ W}, ℓ ∈ smoothVectors (Representation.dual σ) →
      ∀ {Φ : Matrix (Fin m) (Fin m) F → ℂ}, IsSchwartzBruhat Φ →
      ∃ P' Q' : ℂ[X], ∀ s : ℂ,
        ((LocalField.residueCard F : ℝ) ^ m) ^ (-(m : ℤ)) < ‖α * qs F s ^ m‖ →
          Q'.eval (qs F s) ≠ 0 ∧
            blockB μ σ (localMatrixFourier ψ Φ) v ℓ s = P'.eval (qs F s) / Q'.eval (qs F s) := by
    intro v ℓ hℓ Φ hΦ
    obtain ⟨P, N, hP⟩ := (isCentralCoeff_coeff hσ.1 hα0 hα hsupp v hℓ).inv.exists_eq_div_zeta μ
      (hΦ.localMatrixFourier hψ hψ1)
    obtain ⟨P', Q', hPQ⟩ := exists_poly_eval_inv (qs F (m : ℂ)) P (X ^ N * (1 - C α⁻¹ * X ^ m))
    refine ⟨P', Q', fun s hs' => ?_⟩
    have hlt := norm_inv_mul_qs_sub_lt_one hα0 hs'
    have hy : qs F ((m : ℂ) - s) = qs F (m : ℂ) / qs F s := qs_natCast_sub s
    have hQ : (X ^ N * (1 - C α⁻¹ * X ^ m) : ℂ[X]).eval (qs F (m : ℂ) / qs F s) ≠ 0 := by
      rw [← hy]
      simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one, eval_C]
      refine mul_ne_zero (pow_ne_zero _ (qs_ne_zero _)) fun h => ?_
      have : α⁻¹ * qs F ((m : ℂ) - s) ^ m = 1 := by linear_combination -h
      rw [this, norm_one] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨hQ', heq⟩ := hPQ (qs F s) (qs_ne_zero s) hQ
    refine ⟨hQ', ?_⟩
    rw [heq, ← hy]
    have := hP ((m : ℂ) - s) hlt
    simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one, eval_C]
    exact this
  obtain ⟨Pr, Qr, hPQr⟩ := hdual hℓ₀ he₀
  set γ : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) (C A₀⁻¹ * Pr) / algebraMap ℂ[X] (RatFunc ℂ) Qr
  refine ⟨γ, max a (-(a + m)), fun Φ hΦ v ℓ hℓ => ⟨fun s hs => ?_, fun s hs => ?_, ?_⟩⟩
  · exact integrable_blockA hσ.1 hα0 hα hsupp μ hΦ v hℓ
      (norm_mul_qs_pow_lt_one hα0 (lt_of_le_of_lt (le_max_left _ _) hs))
  · exact integrable_blockB hσ.1 hα0 hα hsupp μ (hΦ.localMatrixFourier hψ hψ1) v hℓ
      (lt_norm_mul_qs_pow hα0 (by have := le_max_right a (-(a + m)); linarith))
  ·
    obtain ⟨PA, NA, hPA⟩ := (isCentralCoeff_coeff hσ.1 hα0 hα hsupp v hℓ).exists_eq_div_zeta μ hΦ
    set QA : ℂ[X] := X ^ NA * (1 - C α * X ^ m)
    set RA : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) PA / algebraMap ℂ[X] (RatFunc ℂ) QA
    have hAeval : ∀ s : ℂ, ‖α * qs F s ^ m‖ < 1 →
        QA.eval (qs F s) ≠ 0 ∧ blockA μ σ Φ v ℓ s = RA.eval (RingHom.id ℂ) (qs F s) := by
      intro s hs
      have hQ : QA.eval (qs F s) ≠ 0 := by
        simp only [QA, eval_mul, eval_pow, eval_X, eval_sub, eval_one, eval_C]
        refine mul_ne_zero (pow_ne_zero _ (qs_ne_zero _)) fun h => ?_
        have : α * qs F s ^ m = 1 := by linear_combination -h
        rw [this, norm_one] at hs
        exact lt_irrefl _ hs
      refine ⟨hQ, ?_⟩
      rw [eval_div_algebraMap _ _ hQ, blockA, hPA s hs]
      simp only [QA, eval_mul, eval_pow, eval_X, eval_sub, eval_one, eval_C]
    obtain ⟨PB, QB, hPQB⟩ := hdual hℓ hΦ
    set RB : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) PB / algebraMap ℂ[X] (RatFunc ℂ) QB
    have hBeval : ∀ s : ℂ, ((LocalField.residueCard F : ℝ) ^ m) ^ (-(m : ℤ)) < ‖α * qs F s ^ m‖ →
        blockB μ σ (localMatrixFourier ψ Φ) v ℓ s = RB.eval (RingHom.id ℂ) (qs F s) := by
      intro s hs'
      obtain ⟨hQ, heq⟩ := hPQB s hs'
      rw [heq, eval_div_algebraMap _ _ hQ]

    have hid : RB = γ * RA := by
      set t : ℕ → ℝ := fun k => a + m / (k + 2)
      have ht : ∀ k, a < t k ∧ t k < a + m := fun k => by
        have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        refine ⟨by simp only [t]; have := div_pos hm hk; linarith, ?_⟩
        simp only [t]
        have : m / ((k : ℝ) + 2) < m := by
          rw [div_lt_iff₀ hk]; nlinarith
        linarith
      refine eq_of_eval_eq_of_infinite (S := Set.range fun k : ℕ => qs F ((t k : ℝ) : ℂ)) ?_ ?_
      · refine Set.infinite_range_of_injective fun k l hkl => ?_
        have hn := congrArg norm hkl
        simp only [norm_qs, Complex.ofReal_re] at hn
        have hq : (1 : ℝ) < LocalField.residueCard F := by
          exact_mod_cast LocalField.one_lt_residueCard
        have htt : t k = t l := by
          have hl := congrArg (Real.logb (LocalField.residueCard F)) hn
          rw [Real.logb_rpow (by linarith) hq.ne', Real.logb_rpow (by linarith) hq.ne'] at hl
          linarith
        simp only [t, add_right_inj] at htt
        have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hl : (0 : ℝ) < (l : ℝ) + 2 := by positivity
        rw [div_eq_div_iff hk.ne' hl.ne'] at htt
        have : (k : ℝ) = l := by nlinarith
        exact_mod_cast this
      · rintro x ⟨k, rfl⟩
        set s : ℂ := ((t k : ℝ) : ℂ)
        have hsre : s.re = t k := Complex.ofReal_re _
        have hs : ‖α * qs F s ^ m‖ < 1 := norm_mul_qs_pow_lt_one hα0 (by rw [hsre]; exact (ht k).1)
        have hs' := lt_norm_mul_qs_pow hα0 (s := s) (by rw [hsre]; exact (ht k).2)
        obtain ⟨hQA, hA⟩ := hAeval s hs
        obtain ⟨hQr, hr⟩ := hPQr s hs'
        have hcross := blockB_mul_blockA_eq hσ hα0 hα hsupp μ hψ hψ1 hs hs' hK₀'c hK₀'o hv₀ hℓ₀ hΦ v
          hℓ
        rw [hA₀s] at hcross
        rw [← hBeval s hs', RatFunc.eval_mul (hx := denom_eval_ne_zero_of_div hQr)
          (hy := denom_eval_ne_zero_of_div hQA), eval_div_algebraMap _ _ hQr, ← hA]
        simp only [eval_mul, eval_C]
        rw [mul_div_assoc, ← hr]
        field_simp
        linear_combination hcross
    refine ⟨RA, max a (-(a + m)), fun s hs => ?_, fun s hs => ?_⟩
    · exact (hAeval s (norm_mul_qs_pow_lt_one hα0 (lt_of_le_of_lt (le_max_left _ _) hs))).2
    · rw [← hid]
      exact hBeval s (lt_norm_mul_qs_pow hα0 (by have := le_max_right a (-(a + m)); linarith))
end GroundTheory.Automorphic.GodementJacquet
