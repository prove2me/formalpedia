-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisRk1Bound.exists_summable_bound_tensor_cosetIndicator2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:13:35.637331+00:00
-- url     : https://prove2.me/submissions/b0f8ef1b-4233-4373-bc3c-e05baa0a5cf8

import Mathlib
import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_8f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatUniformSummableMajorant
import Theorems.hex_ae.hex_52.Thm_GlobalTheory_CompanionTheory_EisRk1Bound_vecMul_vecMul_inv
import Theorems.hex_5e.hex_15.Thm_GlobalTheory_CompanionTheory_EisRk1Bound_continuous_infRingHom
import Theorems.hex_71.hex_c2.Thm_GlobalTheory_CompanionTheory_EisRk1Bound_continuous_inv_entry
import Theorems.hex_33.hex_e9.Thm_GlobalTheory_CompanionTheory_EisRk1Bound_norm_vecMul_le
import Theorems.hex_0d.hex_65.Thm_GlobalTheory_CompanionTheory_EisRk1Bound_exists_fractionalIdeal_of_isCompact
import Theorems.hex_37.hex_1d.Thm_GlobalTheory_CompanionTheory_EisRk1Bound_latticeWeight_nonneg
import Theorems.hex_01.hex_b9.Thm_GlobalTheory_CompanionTheory_EisRk1Bound_summable_latticeWeight_mul
import Theorems.hex_a9.hex_6b.Thm_GroundTheory_Automorphic_Adele2_infPart_algebraMap
import Theorems.hex_a0.hex_ca.Thm_GroundTheory_Automorphic_Adele2_infPart_vecMul
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisRk1Bound
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.EisRk1Bound
theorem _root_.solution (φ : 𝓢(Fin 2 → mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (b : Fin 2 → 𝔸ᶠ[K]) {C : Set (GL (Fin 2) 𝔸[K])}
    (hC : IsCompact C) :
    ∃ u : (Fin 2 → K) → ℝ, Summable u ∧ ∀ h ∈ C, ∀ ξ : Fin 2 → K,
      ‖schwartzBruhatTensor2 φ (finiteTensor2 fun i ↦ cosetIndicator I (b i))
        ((fun i ↦ algebraMap K 𝔸[K] (ξ i)) ᵥ* (h : Matrix (Fin 2) (Fin 2) 𝔸[K]))‖ ≤ u ξ := by
  obtain ⟨J, hJ⟩ := exists_fractionalIdeal_of_isCompact I b hC
  set N := Module.finrank ℤ (idealLattice K J) + 1 with hN
  have hcont : Continuous fun h : GL (Fin 2) 𝔸[K] => ∑ i, ∑ j,
      ‖infRingHom (((h⁻¹ : GL (Fin 2) 𝔸[K]) : Matrix (Fin 2) (Fin 2) 𝔸[K]) i j)‖ :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_infRingHom.comp (continuous_inv_entry i j)).norm
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hcont.continuousOn
  set A : ℝ := 2 ^ (2 * N) *
    (Finset.Iic (2 * N, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) φ with hAdef
  have hA : ∀ w, (1 + ‖w‖) ^ (2 * N) * ‖φ w‖ ≤ A := fun w => by
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2 * N, 0)) le_rfl le_rfl φ w
    rwa [norm_iteratedFDeriv_zero] at this
  have hA0 : 0 ≤ A := le_trans (by positivity) (hA 0)
  set M' : ℝ := max 1 M with hM'
  have hM'1 : 1 ≤ M' := le_max_left _ _
  refine ⟨fun ξ => A * M' ^ (2 * N) * (latticeWeight J N (ξ 0) * latticeWeight J N (ξ 1)),
    (summable_latticeWeight_mul J).mul_left _, ?_⟩
  intro h hh ξ
  have hl0 := latticeWeight_nonneg J N (ξ 0)
  have hl1 := latticeWeight_nonneg J N (ξ 1)
  have hu0 : 0 ≤ A * M' ^ (2 * N) * (latticeWeight J N (ξ 0) * latticeWeight J N (ξ 1)) := by
    positivity
  set x := (fun i ↦ algebraMap K 𝔸[K] (ξ i)) ᵥ* (h : Matrix (Fin 2) (Fin 2) 𝔸[K]) with hx
  show ‖φ (infPart x) * finiteTensor2 (fun i ↦ cosetIndicator I (b i)) (finPart x)‖ ≤ _
  by_cases hmem : ∀ i, finPart x i - b i ∈ idealFiniteAdeles I
  · have hJξ := hJ h hh ξ hmem
    have hind : ‖finiteTensor2 (fun i ↦ cosetIndicator I (b i)) (finPart x)‖ ≤ 1 := by
      simp only [finiteTensor2, norm_prod]
      refine Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => ?_)
      simp only [cosetIndicator]
      refine (norm_indicator_le_norm_self _ _).trans ?_
      simp
    have hinv : emb2 K ξ = infPart x ᵥ*
        ((((h⁻¹ : GL (Fin 2) 𝔸[K]) : Matrix (Fin 2) (Fin 2) 𝔸[K])).map infRingHom) := by
      rw [hx, ← infPart_vecMul, vecMul_vecMul_inv, infPart_algebraMap]
    have hE : ‖emb2 K ξ‖ ≤ M * ‖infPart x‖ := by
      rw [hinv]
      refine (norm_vecMul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      simp only [Matrix.map_apply]
      exact (Real.le_norm_self _).trans (hM h hh)
    have hE' : ‖emb2 K ξ‖ ≤ M' * ‖infPart x‖ :=
      hE.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hcomp : ∀ i, 1 + ‖mixedEmbedding K (ξ i)‖ ≤ M' * (1 + ‖infPart x‖) := fun i => by
      have h1 : ‖mixedEmbedding K (ξ i)‖ ≤ ‖emb2 K ξ‖ := norm_le_pi_norm (emb2 K ξ) i
      nlinarith [norm_nonneg (infPart x)]
    have hP : (1 + ‖mixedEmbedding K (ξ 0)‖) ^ N * (1 + ‖mixedEmbedding K (ξ 1)‖) ^ N ≤
        M' ^ (2 * N) * (1 + ‖infPart x‖) ^ (2 * N) := by
      calc (1 + ‖mixedEmbedding K (ξ 0)‖) ^ N * (1 + ‖mixedEmbedding K (ξ 1)‖) ^ N
          ≤ (M' * (1 + ‖infPart x‖)) ^ N * (M' * (1 + ‖infPart x‖)) ^ N := by
            gcongr
            · exact hcomp 0
            · exact hcomp 1
        _ = M' ^ (2 * N) * (1 + ‖infPart x‖) ^ (2 * N) := by
          rw [← pow_add, ← two_mul, mul_pow]
    have hφ := hA (infPart x)
    beta_reduce
    unfold latticeWeight
    rw [if_pos (hJξ 0), if_pos (hJξ 1), norm_mul]
    have hpos0 : 0 < (1 + ‖mixedEmbedding K (ξ 0)‖) ^ N := by positivity
    have hpos1 : 0 < (1 + ‖mixedEmbedding K (ξ 1)‖) ^ N := by positivity
    calc ‖φ (infPart x)‖ * ‖finiteTensor2 (fun i ↦ cosetIndicator I (b i)) (finPart x)‖
        ≤ ‖φ (infPart x)‖ * 1 := mul_le_mul_of_nonneg_left hind (norm_nonneg _)
      _ = ‖φ (infPart x)‖ := mul_one _
      _ ≤ A * M' ^ (2 * N) * (((1 + ‖mixedEmbedding K (ξ 0)‖) ^ N)⁻¹ *
            ((1 + ‖mixedEmbedding K (ξ 1)‖) ^ N)⁻¹) := by
        rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (mul_pos hpos0 hpos1)]
        calc ‖φ (infPart x)‖ * ((1 + ‖mixedEmbedding K (ξ 0)‖) ^ N *
              (1 + ‖mixedEmbedding K (ξ 1)‖) ^ N)
            ≤ ‖φ (infPart x)‖ * (M' ^ (2 * N) * (1 + ‖infPart x‖) ^ (2 * N)) :=
              mul_le_mul_of_nonneg_left hP (norm_nonneg _)
          _ = M' ^ (2 * N) * ((1 + ‖infPart x‖) ^ (2 * N) * ‖φ (infPart x)‖) := by ring
          _ ≤ M' ^ (2 * N) * A := mul_le_mul_of_nonneg_left hφ (by positivity)
          _ = A * M' ^ (2 * N) := mul_comm _ _
  · push Not at hmem
    obtain ⟨i, hi⟩ := hmem
    have h0 : finiteTensor2 (fun i ↦ cosetIndicator I (b i)) (finPart x) = 0 := by
      simp only [finiteTensor2]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp only [cosetIndicator]
      apply Set.indicator_of_notMem
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
      exact hi
    rw [h0, mul_zero, norm_zero]
    exact hu0
end GlobalTheory.CompanionTheory.EisRk1Bound
