-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.IsCentralCoeff.lintegral_weight_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:24:12.627953+00:00
-- url     : https://prove2.me/submissions/066bd19e-93f3-4386-85f3-bb116630f680

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
import Theorems.hex_18.hex_16.Thm_P2M_GroundTheory_Automorphic_GodementJacquet_tsum_int_lt_top_of_le_geom__5cab0bcd948d
import Theorems.hex_32.hex_45.Thm_GroundTheory_Automorphic_GodementJacquet_IsCentralCoeff_zpow_mul
import Theorems.hex_85.hex_5b.Thm_GroundTheory_Automorphic_GodementJacquet_IsCentralCoeff_lintegral_tile_lt_top
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_0f.hex_40.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_centralUnif_zpow_mul
import Theorems.hex_8a.hex_09.Thm_GroundTheory_Automorphic_GodementJacquet_lintegral_eq_tsum_tile
import Theorems.hex_56.hex_31.Thm_GroundTheory_Automorphic_GodementJacquet_measurableSet_tile
import Theorems.hex_82.hex_9d.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_centralUnif_zpow_mul
import Theorems.hex_11.hex_78.Thm_GroundTheory_Automorphic_GodementJacquet_qs_ne_zero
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
    (μ : Measure (GL (Fin m) F)) [μ.IsHaarMeasure] {J : GL (Fin m) F → ℝ≥0∞} {B : ℝ≥0∞}
    (hB : B ≠ ∞)
    (hJ : ∀ g, J g ≤ B * ENNReal.ofReal (min 1 (((LocalField.residueCard F : ℝ) ^ m) ^ ordDet g)))
    {s : ℂ} (hs : ‖α * qs F s ^ m‖ < 1)
    (hs' : ((LocalField.residueCard F : ℝ) ^ m) ^ (-(m : ℤ)) < ‖α * qs F s ^ m‖) :
    ∫⁻ g, ‖c g * detPow g s‖ₑ * J g ∂μ < ∞ := by
  set q : ℝ := (LocalField.residueCard F : ℝ) with hqdef
  have hq : 1 < q := by rw [hqdef]; exact_mod_cast LocalField.one_lt_residueCard (K := F)
  have hqm : 1 ≤ q ^ m := one_le_pow₀ hq.le
  have hqm0 : 0 < q ^ m := by positivity
  set ρ : ℝ := ‖α * qs F s ^ m‖ with hρdef
  have hρ0 : 0 < ρ := norm_pos_iff.2 (mul_ne_zero hc.ne_zero (pow_ne_zero _ (qs_ne_zero s)))
  set K₁ := ∫⁻ g in tile F m 0, ‖c g * detPow g s‖ₑ ∂μ
  have hK₁ : K₁ ≠ ∞ := (hc.lintegral_tile_lt_top μ s).ne
  have hm : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hval : ∀ (j : ℤ) (g : GL (Fin m) F),
      c (centralUnif F m ^ j * g) * detPow (centralUnif F m ^ j * g) s =
        (α * qs F s ^ m) ^ j * (c g * detPow g s) := by
    intro j g
    rw [detPow_centralUnif_zpow_mul, IsCentralCoeff.zpow_mul hc, mul_zpow, mul_comm j,
      _root_.zpow_mul, zpow_natCast]
    ring

  have hw : ∀ (j : ℤ) (g : GL (Fin m) F), g ∈ tile F m 0 →
      min 1 ((q ^ m) ^ ordDet (centralUnif F m ^ j * g)) ≤ min 1 ((q ^ m) ^ ((j + 1) * m)) := by
    intro j g hg
    obtain ⟨-, hg1⟩ := hg
    simp only [zero_mul, zero_add] at hg1
    refine min_le_min le_rfl (zpow_le_zpow_right₀ hqm ?_)
    rw [ordDet_centralUnif_zpow_mul]
    nlinarith
  rw [lintegral_eq_tsum_tile μ]
  set M : ℝ≥0∞ := B * K₁ * ENNReal.ofReal (max 1 ρ⁻¹)
  refine tsum_int_lt_top_of_le_geom₂ (M := M) (r₁ := ENNReal.ofReal ρ)
    (r₂ := ENNReal.ofReal ((q ^ m) ^ (-(m : ℤ)) / ρ))
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hB hK₁) ENNReal.ofReal_ne_top)
    (ENNReal.ofReal_lt_one.2 hs) (ENNReal.ofReal_lt_one.2 ((div_lt_one hρ0).2 hs'))
    (fun k => ?_) (fun k => ?_)
  · calc ∫⁻ g in tile F m 0, ‖c (centralUnif F m ^ ((k : ℕ) : ℤ) * g) *
            detPow (centralUnif F m ^ ((k : ℕ) : ℤ) * g) s‖ₑ *
            J (centralUnif F m ^ ((k : ℕ) : ℤ) * g) ∂μ
        ≤ ∫⁻ g in tile F m 0, (B * ENNReal.ofReal ρ ^ k) * ‖c g * detPow g s‖ₑ ∂μ := by
          refine setLIntegral_mono' (measurableSet_tile 0) fun g hg => ?_
          rw [hval, enorm_mul, ← ofReal_norm, norm_zpow, ← hρdef, zpow_natCast,
            ENNReal.ofReal_pow hρ0.le]
          have hJg := hJ (centralUnif F m ^ ((k : ℕ) : ℤ) * g)
          have hmin : ENNReal.ofReal (min 1 ((q ^ m) ^ ordDet (centralUnif F m ^ ((k : ℕ) : ℤ) * g)))
              ≤ 1 := ENNReal.ofReal_le_one.2 (min_le_left _ _)
          calc ENNReal.ofReal ρ ^ k * ‖c g * detPow g s‖ₑ * J (centralUnif F m ^ ((k : ℕ) : ℤ) * g)
              ≤ ENNReal.ofReal ρ ^ k * ‖c g * detPow g s‖ₑ * (B * 1) := by
                gcongr
                exact hJg.trans (by gcongr)
            _ = _ := by ring
      _ = (B * ENNReal.ofReal ρ ^ k) * K₁ := lintegral_const_mul' _ _
            (ENNReal.mul_ne_top hB (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
      _ ≤ M * ENNReal.ofReal ρ ^ k := by
          have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (max 1 ρ⁻¹) := by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
          calc B * ENNReal.ofReal ρ ^ k * K₁ = B * K₁ * 1 * ENNReal.ofReal ρ ^ k := by ring
            _ ≤ B * K₁ * ENNReal.ofReal (max 1 ρ⁻¹) * ENNReal.ofReal ρ ^ k := by gcongr
  · set j : ℤ := -((k : ℤ) + 1) with hj
    have hr : (q ^ m) ^ ((j + 1) * m) = ((q ^ m) ^ (-(m : ℤ))) ^ k := by
      rw [hj, show (-((k : ℤ) + 1) + 1) * (m : ℤ) = -(m : ℤ) * k by ring, _root_.zpow_mul,
        zpow_natCast]
    have hρj : ρ ^ j = ρ⁻¹ * (ρ⁻¹) ^ k := by
      rw [hj, zpow_neg, zpow_add₀ hρ0.ne', zpow_one, zpow_natCast, mul_inv, mul_comm, inv_pow]
    calc ∫⁻ g in tile F m 0, ‖c (centralUnif F m ^ (-((k : ℤ) + 1)) * g) *
            detPow (centralUnif F m ^ (-((k : ℤ) + 1)) * g) s‖ₑ *
            J (centralUnif F m ^ (-((k : ℤ) + 1)) * g) ∂μ
        ≤ ∫⁻ g in tile F m 0, (B * ENNReal.ofReal (ρ⁻¹ * ((q ^ m) ^ (-(m : ℤ)) / ρ) ^ k)) *
            ‖c g * detPow g s‖ₑ ∂μ := by
          refine setLIntegral_mono' (measurableSet_tile 0) fun g hg => ?_
          rw [hval, enorm_mul, ← ofReal_norm, norm_zpow, ← hρdef, ← hj]
          have hJg := hJ (centralUnif F m ^ j * g)
          have hmin := ENNReal.ofReal_le_ofReal ((hw j g hg).trans (min_le_right _ _))
          rw [hr] at hmin
          calc ENNReal.ofReal (ρ ^ j) * ‖c g * detPow g s‖ₑ * J (centralUnif F m ^ j * g)
              ≤ ENNReal.ofReal (ρ ^ j) * ‖c g * detPow g s‖ₑ *
                  (B * ENNReal.ofReal (((q ^ m) ^ (-(m : ℤ))) ^ k)) := by
                gcongr
                exact hJg.trans (by gcongr)
            _ = _ := by
                have h1 : 0 ≤ ρ⁻¹ := inv_nonneg.2 hρ0.le
                have h2 : 0 ≤ ρ⁻¹ ^ k := pow_nonneg h1 k
                have h3 : 0 ≤ ((q ^ m) ^ (-(m : ℤ))) ^ k := pow_nonneg (zpow_nonneg hqm0.le _) k
                rw [hρj, div_eq_mul_inv, mul_pow, ENNReal.ofReal_mul h1, ENNReal.ofReal_mul h1,
                  ENNReal.ofReal_mul h3]
                ring
      _ = (B * ENNReal.ofReal (ρ⁻¹ * ((q ^ m) ^ (-(m : ℤ)) / ρ) ^ k)) * K₁ :=
            lintegral_const_mul' _ _ (ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top)
      _ ≤ M * ENNReal.ofReal ((q ^ m) ^ (-(m : ℤ)) / ρ) ^ k := by
          rw [ENNReal.ofReal_mul (inv_nonneg.2 hρ0.le), ENNReal.ofReal_pow (div_nonneg
            (zpow_nonneg (by positivity) _) hρ0.le)]
          have : ENNReal.ofReal ρ⁻¹ ≤ ENNReal.ofReal (max 1 ρ⁻¹) :=
            ENNReal.ofReal_le_ofReal (le_max_right _ _)
          calc B * (ENNReal.ofReal ρ⁻¹ * ENNReal.ofReal ((q ^ m) ^ (-(m : ℤ)) / ρ) ^ k) * K₁
              = B * K₁ * ENNReal.ofReal ρ⁻¹ * ENNReal.ofReal ((q ^ m) ^ (-(m : ℤ)) / ρ) ^ k := by ring
            _ ≤ B * K₁ * ENNReal.ofReal (max 1 ρ⁻¹) * ENNReal.ofReal ((q ^ m) ^ (-(m : ℤ)) / ρ) ^ k := by
                gcongr
end IsCentralCoeff
end GroundTheory.Automorphic.GodementJacquet
