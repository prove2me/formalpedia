-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.inducedFE_of_leviFE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:37:18.912068+00:00
-- url     : https://prove2.me/submissions/8cf5e6f8-879d-450d-b877-3a6f62e1efe4

import Mathlib
import Definitions.hex_e1.hex_6e.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedLevi
import Definitions.hex_6a.hex_3d.Def_GroundTheory_AutomorphicForms_GL2_GJFEInduced
import Theorems.hex_ac.hex_1b.Thm_GroundTheory_Automorphic_GodementJacquet_iwasawa_transfer
import Theorems.hex_8f.hex_dd.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_inv_mul_of_mem
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_a1.hex_3c.Thm_GroundTheory_Automorphic_GLnLocal_congruenceSubgroup_antitone
import Theorems.hex_df.hex_64.Thm_GroundTheory_Automorphic_GLnLocal_congruenceSubgroup_le
import Theorems.hex_dc.hex_bc.Thm_GroundTheory_Automorphic_GLnLocal_hasBasis_nhds_one
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_83.hex_53.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_comp_mulRight
import Theorems.hex_4c.hex_cc.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_exists_mul_congruenceSubgroup
import Theorems.hex_db.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_congr
import Theorems.hex_28.hex_0f.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_const_mul
import Theorems.hex_c2.hex_b8.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_mul
import Theorems.hex_72.hex_aa.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_sum
import Theorems.hex_a7.hex_5a.Thm_GroundTheory_Automorphic_GodementJacquet_continuous_detPow
import Theorems.hex_48.hex_ae.Thm_GroundTheory_Automorphic_GodementJacquet_continuous_inducedIntegrand
import Theorems.hex_cc.hex_c7.Thm_GroundTheory_Automorphic_GodementJacquet_continuous_parabolicB
import Theorems.hex_f3.hex_2f.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_mul_of_mem_integralGL
import Theorems.hex_12.hex_09.Thm_GroundTheory_Automorphic_GodementJacquet_integral_inducedIntegrand_mul
import Theorems.hex_6f.hex_37.Thm_GroundTheory_Automorphic_GodementJacquet_integral_parabolicB_inv
import Theorems.hex_dd.hex_6c.Thm_GroundTheory_Automorphic_GodementJacquet_leviIntegrand_shift
import Theorems.hex_9a.hex_ec.Thm_GroundTheory_Automorphic_GodementJacquet_levi_decomp
import Theorems.hex_9a.hex_d0.Thm_GroundTheory_Automorphic_GodementJacquet_lintegral_inducedIntegrand_mul
import Theorems.hex_4b.hex_60.Thm_GroundTheory_Automorphic_GodementJacquet_lintegral_parabolicB_inv
import Theorems.hex_2d.hex_57.Thm_GroundTheory_Automorphic_GodementJacquet_localMatrixFourier_mul_right
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_91.hex_57.Thm_GroundTheory_Automorphic_Measures_inv_eq_self_GL
import Theorems.hex_b1.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_mul
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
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
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution [mG : MeasurableSpace (GL (Fin n) F)] [hGB : BorelSpace (GL (Fin n) F)]
    (μG : Measure (GL (Fin n) F)) [μG.IsHaarMeasure] {ψ : AddChar F Circle} (hψ : Continuous ψ)
    (hψ1 : ψ ≠ 1) {γ : RatFunc ℂ} (hL : LeviFE F σ (inducedChar β) (leviMeasure β ψ) ψ γ) :
    InducedFE F σ μG ψ γ := by
  classical
  obtain rfl : mG = Units.instMeasurableSpace :=
    hGB.measurable_eq.trans (borelSpace_GL (F := F) (n := n)).measurable_eq.symm
  intro Φ hΦ φ hφ ℓ hℓ

  obtain ⟨r₁, hr₁⟩ := hΦ.exists_mul_congruenceSubgroup
  obtain ⟨K', hK'o, hK'⟩ := hφ.2
  obtain ⟨r₂, -, hr₂⟩ := (hasBasis_nhds_one F n).mem_iff.1 (hK'o.mem_nhds K'.one_mem)
  set r := max r₁ r₂ with hrdef
  have hΦr : ∀ X : Matrix (Fin n) (Fin n) F, ∀ k ∈ congruenceSubgroup F n r,
      Φ (X * (k : Matrix (Fin n) (Fin n) F)) = Φ X := fun X k hk =>
    hr₁ X k (congruenceSubgroup_antitone F n (le_max_left _ _) hk)
  have hφr : ∀ g, ∀ k ∈ congruenceSubgroup F n r, φ (g * k) = φ g := fun g k hk =>
    hK' k (hr₂ (congruenceSubgroup_antitone F n (le_max_right _ _) hk)) g
  have hk₀ : ∀ k ∈ congruenceSubgroup F n r, k ∈ integralGL F n := fun k hk =>
    congruenceSubgroup_le F n r hk
  have : CompactSpace (integralGL F n) :=
    isCompact_iff_compactSpace.1 (isCompact_integralGL F n)
  have : Finite (integralGL F n ⧸ (congruenceSubgroup F n r).subgroupOf (integralGL F n)) :=
    Subgroup.quotient_finite_of_isOpen _
      ((isOpen_congruenceSubgroup F n r).preimage continuous_subtype_val)
  let _ := Fintype.ofFinite
    (integralGL F n ⧸ (congruenceSubgroup F n r).subgroupOf (integralGL F n))
  obtain ⟨C, hCf⟩ := iwasawa_transfer (β := β) μG (measureP β ψ) r
  set y : integralGL F n ⧸ (congruenceSubgroup F n r).subgroupOf (integralGL F n) →
    GL (Fin n) F := fun q => ((q.out : integralGL F n) : GL (Fin n) F) with hydef
  have hy : ∀ q, y q ∈ integralGL F n := fun q => (q.out).2

  have hD := fun q => levi_decomp hψ hψ1 hL (hΦ.comp_mulRight (y q)) (φ (y q)) hℓ
  choose sA hsA using fun q => (hD q).1
  choose sB hsB using fun q => (hD q).2.1
  have hRq := fun q => (hD q).2.2
  set s₁ : ℝ := ∑ q, (|sA q| + |sB q|) with hs₁
  have hsA' : ∀ q, sA q ≤ s₁ := fun q =>
    (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
      (Finset.single_le_sum (f := fun q => |sA q| + |sB q|)
        (fun q _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ q)))
  have hsB' : ∀ q, -s₁ ≤ sB q := fun q => by
    have h1 : |sB q| ≤ s₁ := (le_add_of_nonneg_left (abs_nonneg _)).trans
      (Finset.single_le_sum (f := fun q => |sA q| + |sB q|)
        (fun q _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ q))
    linarith [neg_abs_le (sB q)]

  have hcontA : ∀ s : ℂ, Continuous fun g : GL (Fin n) F =>
      Φ (g : Matrix (Fin n) (Fin n) F) * detPow g (s + ((n : ℂ) - 1) / 2) * ℓ (φ g) :=
    fun s => continuous_inducedIntegrand hΦ hφ.2 ℓ _
  have hrA : ∀ s : ℂ, ∀ g, ∀ k ∈ congruenceSubgroup F n r,
      Φ ((g * k : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
          detPow (g * k) (s + ((n : ℂ) - 1) / 2) * ℓ (φ (g * k)) =
        Φ (g : Matrix (Fin n) (Fin n) F) * detPow g (s + ((n : ℂ) - 1) / 2) * ℓ (φ g) := by
    intro s g k hk
    rw [Units.val_mul, hΦr _ k hk, detPow_mul_of_mem_integralGL g (hk₀ k hk), hφr g k hk]
  have hPA : ∀ s : ℂ, s₁ < s.re → ∀ q, Integrable (fun p : blockUpper F n β =>
      Φ (((p : GL (Fin n) F) * y q : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
        detPow ((p : GL (Fin n) F) * y q) (s + ((n : ℂ) - 1) / 2) *
          ℓ (φ ((p : GL (Fin n) F) * y q))) (measureP β ψ) := by
    intro s hs q
    refine ⟨((hcontA s).comp (continuous_subtype_val.mul continuous_const)).aestronglyMeasurable,
      ?_⟩
    show ∫⁻ p, ‖inducedIntegrand Φ φ ℓ (s + ((n : ℂ) - 1) / 2) ((p : GL (Fin n) F) * y q)‖ₑ
      ∂measureP β ψ < ⊤
    rw [lintegral_inducedIntegrand_mul (leviCoordMeasure β ψ) (unipMeasure β ψ) hΦ hφ ℓ _ (hy q)]
    simp_rw [leviIntegrand_shift]
    exact hsA q s (lt_of_le_of_lt (hsA' q) hs)
  have hformA : ∀ s : ℂ, s₁ < s.re →
      Integrable (fun g : GL (Fin n) F =>
        Φ (g : Matrix (Fin n) (Fin n) F) * detPow g (s + ((n : ℂ) - 1) / 2) * ℓ (φ g)) μG ∧
      ∫ g, Φ (g : Matrix (Fin n) (Fin n) F) * detPow g (s + ((n : ℂ) - 1) / 2) * ℓ (φ g) ∂μG =
        C * ∑ q, ∫ m, leviIntegrand σ (inducedChar β)
          (fun X => ∫ u, Φ ((X + unipMatrix F u) * (y q : Matrix (Fin n) (Fin n) F))
            ∂unipMeasure β ψ) (φ (y q)) ℓ s m ∂measureM β ψ := by
    intro s hs
    obtain ⟨hint, heq⟩ := hCf _ (hcontA s) (hrA s) (hPA s hs)
    refine ⟨hint, heq.trans ?_⟩
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    have := integral_inducedIntegrand_mul (leviCoordMeasure β ψ) (unipMeasure β ψ) hφ ℓ
      (s + ((n : ℂ) - 1) / 2) (hy q) (hPA s hs q)
    simp only [inducedIntegrand] at this
    rw [this]
    simp_rw [leviIntegrand_shift]

  set fB : ℂ → GL (Fin n) F → ℂ := fun s g =>
    localMatrixFourier ψ Φ (g : Matrix (Fin n) (Fin n) F) *
      detPow g (1 - s + ((n : ℂ) - 1) / 2) * ℓ (φ g⁻¹) with hfB
  have hΦh : IsSchwartzBruhat (localMatrixFourier ψ Φ) := hΦ.localMatrixFourier hψ hψ1
  have hℓφ : Continuous fun g => ℓ (φ g) := by
    refine IsLocallyConstant.continuous fun S => isOpen_iff_forall_mem_open.2 fun g hg => ?_
    refine ⟨g • (K' : Set (GL (Fin n) F)), ?_, hK'o.smul g, ⟨1, one_mem _, mul_one g⟩⟩
    rintro _ ⟨k, hk, rfl⟩
    simp only [Set.mem_preimage, smul_eq_mul, hK' k hk]
    exact hg
  have hcontB : ∀ s : ℂ, Continuous fun g : GL (Fin n) F => fB s g⁻¹ := fun s =>
    ((hΦh.1.continuous.comp (Units.continuous_val.comp continuous_inv)).mul
      ((continuous_detPow _).comp continuous_inv)).mul (hℓφ.comp (continuous_inv.comp continuous_inv))
  have hΦhr : ∀ Z : Matrix (Fin n) (Fin n) F, ∀ k ∈ congruenceSubgroup F n r,
      localMatrixFourier ψ Φ (((k⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * Z) =
        localMatrixFourier ψ Φ Z := by
    intro Z k hk
    rw [← localMatrixFourier_mul_right ψ Φ (hk₀ k hk) Z]
    congr 1
    funext X
    exact hΦr X k hk
  have hrB : ∀ s : ℂ, ∀ g, ∀ k ∈ congruenceSubgroup F n r, fB s (g * k)⁻¹ = fB s g⁻¹ := by
    intro s g k hk
    simp only [hfB, _root_.mul_inv_rev, inv_inv, Units.val_mul]
    rw [hΦhr _ k hk, detPow_inv_mul_of_mem (hk₀ k hk), hφr g k hk]
  have hΞ : ∀ q, IsSchwartzBruhat
      (localMatrixFourier ψ fun X => Φ (X * (y q : Matrix (Fin n) (Fin n) F))) := fun q =>
    (hΦ.comp_mulRight (y q)).localMatrixFourier hψ hψ1
  have hBeq : ∀ s : ℂ, ∀ q, ∀ p : blockUpper F n β, fB s ((p : GL (Fin n) F) * y q)⁻¹ =
      parabolicB β (localMatrixFourier ψ fun X => Φ (X * (y q : Matrix (Fin n) (Fin n) F)))
        φ ℓ s (y q) p⁻¹ := by
    intro s q p
    simp only [hfB, parabolicB, _root_.mul_inv_rev, inv_inv, Subgroup.coe_inv, Units.val_mul]
    rw [localMatrixFourier_mul_right ψ Φ (hy q), detPow_inv_mul_of_mem (hy q)]
  have hPB : ∀ s : ℂ, s.re < -s₁ → ∀ q, Integrable (fun p : blockUpper F n β =>
      fB s ((p : GL (Fin n) F) * y q)⁻¹) (measureP β ψ) := by
    intro s hs q
    simp_rw [hBeq s q]
    refine ⟨((continuous_parabolicB hφ (hΞ q) ℓ s (y q)).comp
      continuous_inv).aestronglyMeasurable, ?_⟩
    show ∫⁻ p, ‖parabolicB β (localMatrixFourier ψ fun X => Φ (X * (y q : Matrix (Fin n) (Fin n) F)))
      φ ℓ s (y q) p⁻¹‖ₑ ∂measureP β ψ < ⊤
    rw [lintegral_parabolicB_inv ψ hφ (hΞ q) ℓ s (y q)]
    exact hsB q s (lt_of_lt_of_le hs (hsB' q))
  have hinvG : μG.IsInvInvariant := ⟨inv_eq_self_GL F n μG⟩
  have hformB : ∀ s : ℂ, s.re < -s₁ → Integrable (fB s) μG ∧
      ∫ g, fB s g ∂μG = C * ∑ q, ∫ m, leviIntegrandB σ (inducedChar β)
        (fun X => ∫ u, localMatrixFourier ψ (fun X => Φ (X * (y q : Matrix (Fin n) (Fin n) F)))
          (X + unipMatrix F u) ∂unipMeasure β ψ) (φ (y q)) ℓ s m ∂measureM β ψ := by
    intro s hs
    obtain ⟨hint, heq⟩ := hCf (fun g => fB s g⁻¹) (hcontB s) (hrB s) (hPB s hs)
    refine ⟨?_, ?_⟩
    · simpa using hint.comp_inv
    · rw [← integral_inv_eq_self (fB s) μG, heq]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      have hint2 : Integrable (fun p => parabolicB β
          (localMatrixFourier ψ fun X => Φ (X * (y q : Matrix (Fin n) (Fin n) F)))
            φ ℓ s (y q) p⁻¹) (measureP β ψ) := by
        have := hPB s hs q
        simp_rw [hBeq s q] at this
        exact this
      refine (integral_congr_ae (Filter.Eventually.of_forall fun p => hBeq s q p)).trans ?_
      exact integral_parabolicB_inv ψ hφ (hΞ q) ℓ s (y q) hint2
  refine ⟨⟨s₁, fun s hs => (hformA s hs).1⟩, ⟨-s₁, fun s hs => (hformB s hs).1⟩, ?_⟩
  have hR := (RatFE.sum Finset.univ fun q _ => hRq q).const_mul C
  exact hR.congr ⟨s₁, fun s hs => (hformA s hs).2⟩ ⟨-s₁, fun s hs => (hformB s hs).2⟩
end GroundTheory.Automorphic.GodementJacquet
