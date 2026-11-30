-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.integrable_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:06:58.999365+00:00
-- url     : https://prove2.me/submissions/d78a6f66-da1e-441d-bbf3-68ce917f791f

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_27.hex_04.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviConv
import Theorems.hex_8c.hex_eb.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_exists_le_ordDet
import Theorems.hex_0a.hex_eb.Thm_GroundTheory_Automorphic_GodementJacquet_centralUnif_zpow_mul_mem_centralSat
import Theorems.hex_2a.hex_12.Thm_GroundTheory_Automorphic_GodementJacquet_measurableSet_centralSat
import Theorems.hex_0f.hex_a0.Thm_GroundTheory_Automorphic_GodementJacquet_measure_tile_inter_centralSat_lt_top
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_da.hex_b6.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_norm
import Theorems.hex_db.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_congr
import Theorems.hex_c2.hex_b8.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_mul
import Theorems.hex_24.hex_dc.Thm_GroundTheory_Automorphic_GodementJacquet_isLocallyConstant_ordDet_GL
import Theorems.hex_8a.hex_09.Thm_GroundTheory_Automorphic_GodementJacquet_lintegral_eq_tsum_tile
import Theorems.hex_56.hex_31.Thm_GroundTheory_Automorphic_GodementJacquet_measurableSet_tile
import Theorems.hex_82.hex_9d.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_centralUnif_zpow_mul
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
open Matrix GLnLocal MeasureTheory Measure
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {m : ℕ}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution [NeZero m] (μ : Measure (GL (Fin m) F)) [μ.IsHaarMeasure]
    {Ψ : Matrix (Fin m) (Fin m) F → ℂ} (hΨ : IsSchwartzBruhat Ψ) {C : Set (GL (Fin m) F)}
    (hC : IsCompact C) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Integrable (fun g : GL (Fin m) F => (centralSat m C).indicator
      (fun g => ‖Ψ (g : Matrix (Fin m) (Fin m) F)‖ * r ^ ordDet g) g) μ := by
  classical
  set S := centralSat m C with hS
  have hSm : MeasurableSet S := measurableSet_centralSat hC
  set f : GL (Fin m) F → ℝ := fun g => ‖Ψ (g : Matrix (Fin m) (Fin m) F)‖ * r ^ ordDet g with hf
  have hfc : Continuous f := by
    refine (hΨ.1.continuous.comp Units.continuous_val).norm.mul ?_
    exact (continuous_of_discreteTopology (f := fun k : ℤ => r ^ k)).comp
      isLocallyConstant_ordDet_GL.continuous
  have hf0 : ∀ g, 0 ≤ f g := fun g => mul_nonneg (norm_nonneg _) (zpow_nonneg hr0.le _)
  refine And.intro (hfc.measurable.indicator hSm).aestronglyMeasurable ?_
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ X, ‖Ψ X‖ ≤ B := hΨ.1.continuous.bounded_above_of_compact_support hΨ.2
  obtain ⟨A, hA⟩ := hΨ.exists_le_ordDet
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hm : (1 : ℤ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  set T := μ (tile F m 0 ∩ S) with hT
  have hTfin : T < ⊤ := measure_tile_inter_centralSat_lt_top μ hC
  set c : ℤ → ℝ≥0∞ := fun j => if -(A : ℤ) ≤ j then ENNReal.ofReal (B * r ^ (j * m)) else 0
    with hc
  have hterm : ∀ j : ℤ, ∫⁻ g in tile F m 0,
      ‖S.indicator f (centralUnif F m ^ j * g)‖ₑ ∂μ ≤ c j * T := by
    intro j
    rw [hT, ← setLIntegral_const, ← lintegral_indicator ((measurableSet_tile 0).inter hSm),
      ← lintegral_indicator (measurableSet_tile 0)]
    refine lintegral_mono fun g => ?_
    by_cases hg : g ∈ tile F m 0
    · rw [Set.indicator_of_mem hg]
      by_cases hgS : g ∈ S
      · rw [Set.indicator_of_mem ((centralUnif_zpow_mul_mem_centralSat j g).2 hgS),
          Set.indicator_of_mem (Set.mem_inter hg hgS)]
        rw [Real.enorm_eq_ofReal (hf0 _)]
        by_cases hΨ0 : Ψ ((centralUnif F m ^ j * g : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) = 0
        · have h0 : f (centralUnif F m ^ j * g) = 0 := by simp only [hf, hΨ0, norm_zero, zero_mul]
          rw [h0, ENNReal.ofReal_zero]
          exact zero_le
        · have h1 := hA _ hΨ0
          rw [ordDet_centralUnif_zpow_mul] at h1
          obtain ⟨hg0, hg1⟩ := hg
          simp only [zero_mul, zero_add] at hg0 hg1
          have hj : -(A : ℤ) ≤ j := by
            by_contra hcon
            push Not at hcon
            have : j * m ≤ (-(A : ℤ) - 1) * m := by nlinarith
            nlinarith
          simp only [hc, if_pos hj]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hf]
          simp only
          rw [ordDet_centralUnif_zpow_mul, zpow_add₀ hr0.ne']
          have hle : r ^ ordDet g ≤ 1 := zpow_le_one₀ hr0 hr1.le hg0
          have hrj : 0 ≤ r ^ (j * (m : ℤ)) := zpow_nonneg hr0.le _
          calc ‖Ψ ((centralUnif F m ^ j * g : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)‖ *
                (r ^ (j * (m : ℤ)) * r ^ ordDet g) ≤ B * (r ^ (j * (m : ℤ)) * 1) :=
                mul_le_mul (hB _) (mul_le_mul_of_nonneg_left hle hrj) (by positivity) hB0
            _ = B * r ^ (j * (m : ℤ)) := by ring
      · rw [Set.indicator_of_notMem (mt (centralUnif_zpow_mul_mem_centralSat j g).1 hgS)]
        simp
    · rw [Set.indicator_of_notMem hg]
      simp
  have hsum : ∑' j : ℤ, c j < ⊤ := by
    have hinj : Function.Injective fun k : ℕ => (k : ℤ) - A := fun k k' h => by
      simpa using h
    have hsupp : Function.support c ⊆ Set.range fun k : ℕ => (k : ℤ) - A := by
      intro j hj
      have hj' : -(A : ℤ) ≤ j := by
        by_contra hcon
        exact hj (by simp [hc, hcon])
      refine ⟨(j + A).toNat, ?_⟩
      simp only
      rw [Int.toNat_of_nonneg (by linarith)]
      ring
    rw [← hinj.tsum_eq hsupp]
    have hr' : 0 < r ^ (m : ℕ) := pow_pos hr0 _
    have hrm : r ^ (m : ℕ) < 1 := pow_lt_one₀ hr0.le hr1 (NeZero.ne m)
    have heq : ∀ k : ℕ, c ((k : ℤ) - A) =
        ENNReal.ofReal (B * r ^ (-(A : ℤ) * m)) * ENNReal.ofReal (r ^ (m : ℕ)) ^ k := by
      intro k
      have hk : -(A : ℤ) ≤ (k : ℤ) - A := by linarith [Int.natCast_nonneg k]
      simp only [hc, if_pos hk]
      rw [← ENNReal.ofReal_pow hr'.le, ← ENNReal.ofReal_mul (mul_nonneg hB0 (zpow_nonneg hr0.le _))]
      congr 1
      rw [mul_assoc]
      congr 1
      rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ hr0.ne']
      congr 1
      ring
    simp_rw [heq]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.2 ?_)
    rw [tsub_pos_iff_lt, ENNReal.ofReal_lt_one]
    exact hrm
  show ∫⁻ g, ‖S.indicator f g‖ₑ ∂μ < ⊤
  rw [lintegral_eq_tsum_tile μ]
  calc ∑' j : ℤ, ∫⁻ g in tile F m 0, ‖S.indicator f (centralUnif F m ^ j * g)‖ₑ ∂μ
      ≤ ∑' j : ℤ, c j * T := ENNReal.tsum_le_tsum hterm
    _ = (∑' j : ℤ, c j) * T := ENNReal.tsum_mul_right
    _ < ⊤ := ENNReal.mul_lt_top hsum hTfin
end GroundTheory.Automorphic.GodementJacquet
