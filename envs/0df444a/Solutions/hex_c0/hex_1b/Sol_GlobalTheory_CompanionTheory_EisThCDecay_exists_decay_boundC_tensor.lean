-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisThCDecay.exists_decay_boundC_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:40:24.904729+00:00
-- url     : https://prove2.me/submissions/357097a7-6dde-4e90-89bc-4be49898143f

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_a5.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLeNormInfCModuleSectionMul
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_3d.hex_63.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailFurther
import Definitions.hex_d0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecay
import Theorems.hex_28.hex_4d.Thm_GlobalTheory_CompanionTheory_EisThCDecay_mulVec_scalC_mul
import Theorems.hex_f8.hex_6e.Thm_GlobalTheory_CompanionTheory_EisThCDecay_apply_eq_of_mulVec
import Theorems.hex_ef.hex_49.Thm_GlobalTheory_CompanionTheory_EisThCDecay_summable_prod_coord
import Theorems.hex_e2.hex_b7.Thm_GlobalTheory_CompanionTheory_EisThCDecay_decay_real_bound
import Theorems.hex_71.hex_8c.Thm_GlobalTheory_CompanionTheory_EisThCDecay_infC_sum
import Theorems.hex_2d.hex_bd.Thm_GlobalTheory_CompanionTheory_EisRk1_continuous_infC
import Theorems.hex_bb.hex_9e.Thm_GlobalTheory_CompanionTheory_EisRk1_decay_real_bound
import Theorems.hex_ab.hex_2e.Thm_GlobalTheory_CompanionTheory_EisRk1_exists_ideal_of_isCompact
import Theorems.hex_30.hex_7d.Thm_GlobalTheory_CompanionTheory_EisRk1_infC_algebraMap
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_CompanionTheory_EisRk1_infC_mul
import Theorems.hex_42.hex_86.Thm_GlobalTheory_CompanionTheory_EisRk1_norm_infC_moduleSection
import Theorems.hex_82.hex_48.Thm_GlobalTheory_CompanionTheory_EisRk1_norm_le_norm_infC_moduleSection_mul
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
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
import Theorems.hex_14.hex_e4.Thm_GroundTheory_Global_coe_moduleSection
import Theorems.hex_c8.hex_35.Thm_GroundTheory_Global_exists_norm_le_inv_one_add_pow
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_fe.hex_1f.Thm_GroundTheory_Global_isCompact_idealFiniteAdeles
import Theorems.hex_d7.hex_19.Thm_GroundTheory_Global_mixedEmbedding_norm_le_norm_pow
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_dd.hex_3e.Thm_GroundTheory_Global_summable_inv_one_add_norm_pow_idealLattice
import Theorems.hex_6d.hex_49.Thm_GroundTheory_Global_summable_ite_mem_of_summable_idealLattice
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap nonZeroDivisors Pointwise
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
  GlobalTheory.CompanionTheory.EisRk1
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisThCDecay
noncomputable section
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
open scoped Classical
namespace GlobalTheory.CompanionTheory.EisThCDecay
theorem _root_.solution (w : InfinitePlace k) (φ : 𝓢(ι → mixedSpace k, ℂ))
    (I : (FractionalIdeal (𝓞 k)⁰ k)ˣ) (b : ι → 𝔸ᶠ[k]) {C : Set (GL ι 𝔸[k])}
    (hC : IsCompact C) (r : ℕ) :
    ∃ u : (ι → k) → ℝ, Summable u ∧ ∀ h ∈ C, ∀ t : {x : ℝ // 0 < x}, 1 ≤ (t : ℝ) →
      ∀ ξ : ι → k, ξ ≠ 0 →
        ‖schwartzBruhatTensorPi φ (finiteTensor fun i ↦ cosetIndicator I (b i))
          (((scalC (moduleSection w t) * h : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k]) *ᵥ ratV ξ)‖ ≤
            ((t : ℝ) ^ r)⁻¹ * u ξ := by
  classical

  have hinv : Continuous fun h : GL ι 𝔸[k] ↦ ((h⁻¹ : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k]) :=
    Units.continuous_coe_inv
  set Ci : Set (Matrix ι ι 𝔸[k]) :=
    (fun h : GL ι 𝔸[k] ↦ ((h⁻¹ : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k])) '' C
  have hCi : IsCompact Ci := hC.image hinv

  set T : ι → Set 𝔸ᶠ[k] := fun i ↦ b i +ᵥ (idealFiniteAdeles I : Set 𝔸ᶠ[k])
  have hT : ∀ i, IsCompact (T i) := fun i ↦ (isCompact_idealFiniteAdeles I).vadd (b i)
  have hTpi : IsCompact (Set.pi Set.univ T) := isCompact_univ_pi hT
  have hent : ∀ i j, Continuous fun M : Matrix ι ι 𝔸[k] ↦ (M i j).2 := fun i j ↦
    continuous_snd.comp (continuous_id.matrix_elem i j)
  set S : Set 𝔸ᶠ[k] := ⋃ j : ι,
    (fun p : Matrix ι ι 𝔸[k] × (ι → 𝔸ᶠ[k]) ↦ ∑ i, (p.1 j i).2 * p.2 i) '' (Ci ×ˢ Set.pi Set.univ T)
  have hS : IsCompact S := isCompact_iUnion fun j ↦ (hCi.prod hTpi).image
    (continuous_finset_sum _ fun i _ ↦ ((hent j i).comp continuous_fst).mul
      ((continuous_apply i).comp continuous_snd))
  obtain ⟨J, κ₀, hκ₀, hJ, hN⟩ := exists_ideal_of_isCompact hS

  have hcont : Continuous fun M : Matrix ι ι 𝔸[k] ↦ ∑ j, ∑ i, ‖infC (M j i)‖ :=
    continuous_finset_sum _ fun j _ ↦ continuous_finset_sum _ fun i _ ↦
      continuous_norm.comp (continuous_infC.comp (continuous_id.matrix_elem j i))
  obtain ⟨B, hB⟩ := hCi.exists_bound_of_continuousOn hcont.continuousOn
  set B' := max B 1
  have hB'1 : 1 ≤ B' := le_max_right _ _
  have hB'0 : 0 < B' := zero_lt_one.trans_le hB'1
  have hBj : ∀ h ∈ C, ∀ j : ι, ∑ i,
      ‖infC (((h⁻¹ : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k]) j i)‖ ≤ B' := by
    intro h hh j
    have h1 := hB _ ⟨h, hh, rfl⟩
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      norm_nonneg _)] at h1
    exact (Finset.single_le_sum (f := fun j ↦ ∑ i,
      ‖infC (((h⁻¹ : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k]) j i)‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans
      (h1.trans (le_max_left _ _))
  set m := Module.finrank ℤ (idealLattice k J) + 1
  set n := Module.finrank ℚ k
  set N := Fintype.card ι
  obtain ⟨A, hA, hφ⟩ := exists_norm_le_inv_one_add_pow φ (N * m + n * r)
  set κ := κ₀ * (B' ^ n)⁻¹
  have hκ : 0 < κ := mul_pos hκ₀ (inv_pos.2 (pow_pos hB'0 n))
  set u₁ : k → ℝ := fun a ↦
    if a ∈ (J : FractionalIdeal (𝓞 k)⁰ k) then ((1 + ‖mixedEmbedding k a‖) ^ m)⁻¹ else 0
  have hu₁ : Summable u₁ := summable_ite_mem_of_summable_idealLattice J
    (h := fun x ↦ ((1 + ‖x‖) ^ m)⁻¹) (summable_inv_one_add_norm_pow_idealLattice J)
  have hu₁0 : ∀ a, 0 ≤ u₁ a := fun a ↦ by
    simp only [u₁]
    split_ifs
    · positivity
    · exact le_rfl
  have hc0 : 0 ≤ A * B' ^ (N * m) * (κ ^ r)⁻¹ := by positivity
  refine ⟨fun ξ ↦ A * B' ^ (N * m) * (κ ^ r)⁻¹ * ∏ i, u₁ (ξ i),
    (summable_prod_coord hu₁ hu₁0).mul_left _, ?_⟩
  intro h hh t ht ξ hξ0
  have ht0 : (0 : ℝ) < t := t.2
  set s := moduleSection w t
  set v : ι → 𝔸[k] := ratV ξ
  set y := (h : Matrix ι ι 𝔸[k]) *ᵥ v
  set hi := ((h⁻¹ : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k])
  set e := infC ((s : IdeleGroup k) : 𝔸[k])
  rw [mulVec_scalC_mul]
  set z := infPartPi (((s : IdeleGroup k) : 𝔸[k]) • y)
  have hz : ∀ i, z i = e * infC (y i) := fun i ↦ infC_mul _ _
  have hfin : finPartPi (((s : IdeleGroup k) : 𝔸[k]) • y) = finPartPi y := by
    funext i
    have h1 : (((s : IdeleGroup k) : 𝔸[k])).2 = 1 := by
      rw [coe_moduleSection]
    change (((s : IdeleGroup k) : 𝔸[k])).2 * (y i).2 = (y i).2
    rw [h1, one_mul]
  have hP0 : 0 ≤ ∏ i, u₁ (ξ i) := Finset.prod_nonneg fun i _ ↦ hu₁0 _
  have hnn : 0 ≤ ((t : ℝ) ^ r)⁻¹ * (A * B' ^ (N * m) * (κ ^ r)⁻¹ * ∏ i, u₁ (ξ i)) :=
    mul_nonneg (by positivity) (mul_nonneg hc0 hP0)
  rw [schwartzBruhatTensorPi, hfin, finiteTensor]
  by_cases hm : ∀ i, (y i).2 ∈ T i
  · have hrec : ∀ j, algebraMap k 𝔸[k] (ξ j) = ∑ i, hi j i * y i := fun j ↦
      apply_eq_of_mulVec h v j

    have hξJ : ∀ j, ξ j ∈ (J : FractionalIdeal (𝓞 k)⁰ k) := by
      intro j
      refine hJ _ (Set.mem_iUnion.2 ⟨j, (hi, fun i ↦ (y i).2),
        ⟨⟨h, hh, rfl⟩, fun i _ ↦ hm i⟩, ?_⟩)
      have h1 := congrArg Prod.snd (hrec j)
      rw [adeleRing_algebraMap_snd] at h1
      have h2 : (∑ i, hi j i * y i).2 = ∑ i, (hi j i).2 * (y i).2 :=
        map_sum (RingHom.snd (InfiniteAdeleRing k) 𝔸ᶠ[k]) (fun i ↦ hi j i * y i) Finset.univ
      rw [h1]
      exact h2.symm

    have hmul : ∀ j, e * mixedEmbedding k (ξ j) = ∑ i, infC (hi j i) * z i := by
      intro j
      rw [← infC_algebraMap, hrec j, infC_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [infC_mul, hz]
      ring
    have hbd : ∀ j, ‖e * mixedEmbedding k (ξ j)‖ ≤ B' * ‖z‖ := by
      intro j
      have h1 := hBj h hh j
      have h2 : ∀ i, ‖z i‖ ≤ ‖z‖ := fun i ↦ norm_le_pi_norm z i
      calc ‖e * mixedEmbedding k (ξ j)‖
          ≤ ∑ i, ‖infC (hi j i)‖ * ‖z i‖ := by
            rw [hmul j]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_mul_le _ _)
        _ ≤ ∑ i, ‖infC (hi j i)‖ * ‖z‖ := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (h2 i) (norm_nonneg _)
        _ = (∑ i, ‖infC (hi j i)‖) * ‖z‖ := by rw [Finset.sum_mul]
        _ ≤ B' * ‖z‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hemb : ∀ j, (1 + ‖mixedEmbedding k (ξ j)‖) / B' ≤ 1 + ‖z‖ := by
      intro j
      have h1 := (norm_le_norm_infC_moduleSection_mul w ht (mixedEmbedding k (ξ j))).trans (hbd j)
      rw [div_le_iff₀ hB'0]
      nlinarith [norm_nonneg z]

    have hnorm : (t : ℝ) * κ ≤ (1 + ‖z‖) ^ n := by
      obtain ⟨j, hj⟩ : ∃ j, ξ j ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hξ0 (funext hcon)
      have h1 : (t : ℝ) * κ₀ ≤ mixedEmbedding.norm (e * mixedEmbedding k (ξ j)) := by
        rw [map_mul, norm_infC_moduleSection]
        exact mul_le_mul_of_nonneg_left (hN _ (hξJ j) hj) ht0.le
      have h2 := h1.trans (mixedEmbedding_norm_le_norm_pow _)
      have h3 : ‖e * mixedEmbedding k (ξ j)‖ ^ n ≤ (B' * (1 + ‖z‖)) ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) ((hbd j).trans
          (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg z]) hB'0.le)) n
      have h4 := h2.trans h3
      rw [mul_pow] at h4
      have hBn : 0 < B' ^ n := pow_pos hB'0 n
      calc (t : ℝ) * κ = (t : ℝ) * κ₀ * (B' ^ n)⁻¹ := by rw [mul_assoc]
        _ ≤ B' ^ n * (1 + ‖z‖) ^ n * (B' ^ n)⁻¹ :=
            mul_le_mul_of_nonneg_right h4 (inv_nonneg.2 hBn.le)
        _ = (1 + ‖z‖) ^ n := by field_simp
    have hone : ∏ i, cosetIndicator I (b i) (finPartPi y i) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by
        rw [cosetIndicator]
        exact Set.indicator_of_mem (hm i) _
    rw [hone, mul_one]
    have hu : ∏ i, u₁ (ξ i) = ∏ i, ((1 + ‖mixedEmbedding k (ξ i)‖) ^ m)⁻¹ :=
      Finset.prod_congr rfl fun i _ ↦ by
        simp only [u₁]
        rw [if_pos (hξJ i)]
    beta_reduce
    rw [hu]
    exact (hφ z).trans (decay_real_bound hA hB'0 (X := fun j ↦ 1 + ‖mixedEmbedding k (ξ j)‖)
      (fun j ↦ by positivity) ht0 hκ (by positivity) hemb hnorm)
  · push_neg at hm
    obtain ⟨i, hi'⟩ := hm
    have hprod : ∏ i, cosetIndicator I (b i) (finPartPi y i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [cosetIndicator]
        exact Set.indicator_of_notMem hi' _)
    rw [hprod, mul_zero, norm_zero]
    exact hnn
end GlobalTheory.CompanionTheory.EisThCDecay
