-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.IsCentralCoeff.exists_eq_div_zeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:43:35.712997+00:00
-- url     : https://prove2.me/submissions/26a79118-f727-44b2-815d-019fd44aa0fe

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
import Theorems.hex_bf.hex_57.Thm_GroundTheory_Automorphic_GodementJacquet_hasSum_geom_poly
import Theorems.hex_32.hex_45.Thm_GroundTheory_Automorphic_GodementJacquet_IsCentralCoeff_zpow_mul
import Theorems.hex_89.hex_88.Thm_GroundTheory_Automorphic_GodementJacquet_IsCentralCoeff_exists_compact_tile
import Theorems.hex_f5.hex_00.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_exists_ordDet_ge
import Theorems.hex_66.hex_d3.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_exists_bound
import Theorems.hex_85.hex_5b.Thm_GroundTheory_Automorphic_GodementJacquet_IsCentralCoeff_lintegral_tile_lt_top
import Theorems.hex_9f.hex_59.Thm_GroundTheory_Automorphic_GodementJacquet_IsCentralCoeff_integrable_zeta
import Theorems.hex_23.hex_87.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_exists_eq_zero_of_small
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_73.hex_e9.Thm_GroundTheory_Automorphic_GodementJacquet_IsLeviSchwartz_exists_bound
import Theorems.hex_da.hex_b6.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_norm
import Theorems.hex_db.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_congr
import Theorems.hex_28.hex_0f.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_const_mul
import Theorems.hex_c2.hex_b8.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_mul
import Theorems.hex_53.hex_48.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_unique
import Theorems.hex_0f.hex_40.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_centralUnif_zpow_mul
import Theorems.hex_60.hex_62.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_eq_qs_zpow
import Theorems.hex_a7.hex_71.Thm_GroundTheory_Automorphic_GodementJacquet_exists_valBall_of_isCompact
import Theorems.hex_60.hex_22.Thm_GroundTheory_Automorphic_GodementJacquet_hasSum_integral_tile
import Theorems.hex_22.hex_3a.Thm_GroundTheory_Automorphic_GodementJacquet_isClopen_shell
import Theorems.hex_56.hex_31.Thm_GroundTheory_Automorphic_GodementJacquet_measurableSet_tile
import Theorems.hex_82.hex_9d.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_centralUnif_zpow_mul
import Theorems.hex_11.hex_78.Thm_GroundTheory_Automorphic_GodementJacquet_qs_ne_zero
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure Polynomial ValuativeRel
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)] [NeZero m] {α : ℂ}
  {c : GL (Fin m) F → ℂ}
namespace GroundTheory.Automorphic.GodementJacquet
namespace IsCentralCoeff
theorem _root_.solution (hc : IsCentralCoeff m α c)
    (μ : Measure (GL (Fin m) F)) [μ.IsHaarMeasure] {Φ : Matrix (Fin m) (Fin m) F → ℂ}
    (hΦ : IsSchwartzBruhat Φ) :
    ∃ (Pn : ℂ[X]) (N : ℕ), ∀ s : ℂ, ‖α * qs F s ^ m‖ < 1 →
      ∫ g, Φ (g : Matrix (Fin m) (Fin m) F) * detPow g s * c g ∂μ =
        Pn.eval (qs F s) / (qs F s ^ N * (1 - α * qs F s ^ m)) := by
  classical
  obtain ⟨A, hA⟩ := hΦ.exists_ordDet_ge
  obtain ⟨BΦ, hBΦ0, hBΦ⟩ := hΦ.exists_bound
  obtain ⟨K, hK, hKc⟩ := hc.exists_compact_tile
  obtain ⟨B, hB⟩ := exists_valBall_of_isCompact (hK.image Units.continuous_val)
  obtain ⟨J, hJ⟩ := hΦ.exists_eq_zero_of_small B
  have hm : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  set J₁ : ℤ := max J (-(A : ℤ))

  set a : ℤ → ℕ → ℂ := fun j k => ∫ g in tile F m 0,
    (if ordDet g = k then Φ ((centralUnif F m ^ j * g : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) *
      c g else 0) ∂μ with hadef
  set P : ℤ → ℂ[X] := fun j => ∑ k ∈ Finset.range m, C (a j k) * X ^ k with hPdef

  have hzero : ∀ j < -(A : ℤ), ∀ g ∈ tile F m 0,
      Φ ((centralUnif F m ^ j * g : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) = 0 := by
    intro j hj g hg
    by_contra hne
    have h1 := hA _ hne
    rw [ordDet_centralUnif_zpow_mul] at h1
    obtain ⟨-, hg1⟩ := hg
    simp only [zero_mul, zero_add] at hg1
    have : (j + 1) * (m : ℤ) ≤ -(A : ℤ) * m := by nlinarith
    nlinarith
  have h0 : ∀ j < -(A : ℤ), P j = 0 := by
    intro j hj
    refine Finset.sum_eq_zero fun k _ => ?_
    have : a j k = 0 := by
      refine (setIntegral_congr_fun (measurableSet_tile 0) fun g hg => ?_).trans (integral_zero _ _)
      show (if ordDet g = (k : ℤ) then _ else 0) = 0
      rw [hzero j hj g hg]
      simp
    rw [this, map_zero, zero_mul]

  have h1 : ∀ j ≥ J₁, P j = P J₁ := by
    intro j hj
    have hcoef : ∀ k, a j k = a J₁ k := fun k => by
      refine setIntegral_congr_fun (measurableSet_tile 0) fun g hg => ?_
      by_cases hcg : c g = 0
      · simp [hcg]
      have hgK := hKc g hg hcg
      have hent := hB _ ⟨g, hgK, rfl⟩
      rw [hJ j (le_trans (le_max_left _ _) hj) g hent,
        hJ J₁ (le_max_left _ _) g hent]
    simp only [hPdef, hcoef]
  obtain ⟨Pn, N, hsum⟩ := hasSum_geom_poly hc.ne_zero m (le_max_right J (-(A : ℤ))) h0 h1
  refine ⟨Pn, N, fun s hs => ?_⟩
  have hint := hc.integrable_zeta μ hΦ hs
  have h := hasSum_integral_tile μ hint
  refine h.unique ?_
  convert hsum (qs F s) (qs_ne_zero s) hs using 1
  funext j
  set x := qs F s with hx

  have hcint : IntegrableOn (fun g => ‖c g‖) (tile F m 0) μ := by
    refine ⟨hc.continuous.norm.aestronglyMeasurable, ?_⟩
    have h0 := hc.lintegral_tile_lt_top μ 0
    have he : ∀ g : GL (Fin m) F, ‖c g * detPow g 0‖ₑ = ‖‖c g‖‖ₑ := fun g => by
      rw [detPow, Complex.cpow_zero, mul_one, enorm_norm]
    simp only [he] at h0
    exact h0
  have hpiece : ∀ k : ℕ, IntegrableOn (fun g => if ordDet g = (k : ℤ) then
      Φ ((centralUnif F m ^ j * g : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) * c g else 0)
      (tile F m 0) μ := by
    intro k
    refine Integrable.mono' (hcint.const_mul BΦ) ?_ (Filter.Eventually.of_forall fun g => ?_)
    · have hmeas : MeasurableSet {g : GL (Fin m) F | ordDet g = (k : ℤ)} :=
        (isClopen_shell F m k).isOpen.measurableSet
      have hcont : Continuous fun g : GL (Fin m) F =>
          Φ ((centralUnif F m ^ j * g : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) * c g :=
        (hΦ.1.continuous.comp (Units.continuous_val.comp (continuous_const_mul _))).mul
          hc.continuous
      exact (hcont.aestronglyMeasurable.indicator hmeas).congr
        (Filter.Eventually.of_forall fun g => by simp [Set.indicator_apply])
    · split_ifs
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hBΦ _) (norm_nonneg _)
      · rw [norm_zero]; exact mul_nonneg hBΦ0 (norm_nonneg _)
  have hpt : ∀ g ∈ tile F m 0,
      Φ ((centralUnif F m ^ j * g : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) *
        detPow (centralUnif F m ^ j * g) s * c (centralUnif F m ^ j * g) =
      (α * x ^ m) ^ j * ∑ k ∈ Finset.range m, x ^ k * (if ordDet g = (k : ℤ) then
        Φ ((centralUnif F m ^ j * g : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) * c g else 0) := by
    intro g hg
    obtain ⟨hg0, hg1⟩ := hg
    simp only [zero_mul, zero_add] at hg0 hg1
    have hk : (ordDet g).toNat ∈ Finset.range m := Finset.mem_range.2 (by omega)
    rw [Finset.sum_eq_single_of_mem _ hk (fun k _ hk' => by
      rw [if_neg (by omega), mul_zero])]
    rw [if_pos (Int.toNat_of_nonneg hg0).symm, detPow_centralUnif_zpow_mul,
      IsCentralCoeff.zpow_mul hc, detPow_eq_qs_zpow, ← hx, mul_zpow, mul_comm j, _root_.zpow_mul,
      zpow_natCast, ← Int.toNat_of_nonneg hg0, zpow_natCast]
    simp only [Int.toNat_natCast]
    ring
  show ∫ g in tile F m 0, Φ ((centralUnif F m ^ j * g : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) *
      detPow (centralUnif F m ^ j * g) s * c (centralUnif F m ^ j * g) ∂μ = _
  rw [setIntegral_congr_fun (measurableSet_tile 0) hpt, integral_const_mul,
    integral_finsetSum _ (fun k _ => (hpiece k).const_mul _)]
  simp only [integral_const_mul, hPdef, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, hadef]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring
end IsCentralCoeff
end GroundTheory.Automorphic.GodementJacquet
