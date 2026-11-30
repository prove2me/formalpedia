-- Prove2me | solution 1 for LevelTowerAlt.MuLocal.normIndep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:30:34.896265+00:00
-- url     : https://prove2.me/submissions/f7b764b0-050d-4f6a-a744-936ea6780174

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a7.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuLineNormEq
import Definitions.hex_25.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuFrameExists
import Definitions.hex_c8.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PWedgeTransition
import Definitions.hex_9a.hex_8f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_MuFrameNormLine
import Theorems.hex_be.hex_b9.Thm_LevelTowerAlt_MuLocal_quotNormSq_change
import Theorems.hex_3e.hex_e8.Thm_LevelTowerAlt_MuLocal_block_zero
import Theorems.hex_53.hex_26.Thm_LevelTowerAlt_MuLocal_form_quotWedge
import Theorems.hex_be.hex_ee.Thm_LevelTowerAlt_MuLocal_isValueAt_prod
import Theorems.hex_69.hex_3b.Thm_LevelTowerAlt_MuLocal_isValueAt_det
import Theorems.hex_50.hex_90.Thm_LevelTowerAlt_MuLocal_isValueAt_zpow
import Theorems.hex_e0.hex_b0.Thm_LevelTowerAlt_MuLocal_isValueAt_ratio
import Theorems.hex_8b.hex_2a.Thm_LevelTowerAlt_MuLocal_gramAt_change
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_87.hex_66.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_isValueAt_mul_7ea2eb35845c
import Theorems.hex_25.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_isValueAt_ratio_51e478f5f866
import Theorems.hex_49.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_RegularAt_isValueAt_d42d141c0dc7
import Theorems.hex_de.hex_93.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_WedgeTransition_exists_form_quotWedge_eq_one_f5dac1e3ad25
import Theorems.hex_cb.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_WedgeTransition_proof_0877a58c8fcd
import Theorems.hex_38.hex_21.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_isValueAt_zero_c5ff0b0eed99
import Theorems.hex_53.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_valAt_eq_ef931fa7190d
import Theorems.hex_6f.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFHoriz_proof_6881e5826e1b
import Theorems.hex_17.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_GramAtPosDef_proof_bee482b7bbb2
import Theorems.hex_d9.hex_67.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_exists_coeff_5bd353deb38a
import Theorems.hex_d5.hex_50.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isFrameAt_of_isFrameOver_1fe9b1f02d47
import Theorems.hex_96.hex_14.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isValueAt_iff_ed4af8d9ca80
import Theorems.hex_76.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isValueAt_mul_6c092d829e24
import Theorems.hex_5d.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_segreCoord_ne_zero_9705f2e401da
import Theorems.hex_b3.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_mul_d91c22cfe178
import Theorems.hex_8c.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_zero_4d4e53901f14
import Theorems.hex_3f.hex_44.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_valAt_eq_31bc992f98c6
import Theorems.hex_e6.hex_87.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MuFrameExists_proof_2978fc153088
import Theorems.hex_74.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MuLineNormEq_exists_unit_value_bff087daba70
import Theorems.hex_56.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MuLineNormEq_proof_e3c6c5fc6daf
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt LevelTowerAlt.MuLocal
open MvPolynomial GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.WedgeTransition
open scoped ComplexOrder
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  (D : ComponentData II Ψ K J Ω W)
namespace LevelTowerAlt.MuLocal
theorem _root_.solution (H : HodgeData D) : MuFrameNormIndep.Statement D H := by
  classical
  intro z hz d d'
  choose S hS hSe using fun τ => HermMetricEq.exists_coeff (d'.adapted τ).1 hz.1 d'.inDom
    (HermMetricEq.isFrameAt_of_isFrameOver (d.adapted τ).1 hz.1 d.inDom).1
  have hSz : ∀ τ p q, IsValueAt D.y (S τ p q) z (HermMetricEq.valM D.y (S τ) z p q) :=
    fun τ p q => HermMetricEq.isValueAt_iff.2 ((hS τ p q).isValueAt hz.1)
  have hG := fun τ => gramAt_change D τ hz (d'.adapted τ).1 d'.inDom (hSe τ) (hSz τ)
  have h0 : ∀ τ a a', HermMetricEq.valM D.y (S τ) z (tailIdx D.j_le_N a) (Fin.castLE D.j_le_N a') = 0 := by
    intro τ a a'
    have h := hSz τ (tailIdx D.j_le_N a) (Fin.castLE D.j_le_N a')
    rw [block_zero (d'.adapted τ).1.2.2.2.1 (d.adapted τ).2.2 (d'.adapted τ).2.2 (hSe τ) a a'] at h
    exact isValueAt_zero hz.1 h
  have hdet : ∀ τ, (HermMetricEq.valM D.y (S τ) z).det ≠ 0 := by
    intro τ h
    have hP := (GramAtPosDef.proof D τ z d.c d.f (d.b τ) hz (d.adapted τ).1 d.inDom).det_pos
    rw [hG, det_mul, h, mul_zero] at hP
    exact lt_irrefl _ hP
  have hq : ∀ τ, Real.sqrt (quotNormSq D.j_le_N (gramAt (D.h τ) (d.b τ) z)) =
      ‖((HermMetricEq.valM D.y (S τ) z).submatrix (tailIdx D.j_le_N) (tailIdx D.j_le_N)).det‖ *
        Real.sqrt (quotNormSq D.j_le_N (gramAt (D.h τ) (d'.b τ) z)) := fun τ => by
    rw [hG, quotNormSq_change _ _ _ (h0 τ) (hdet τ), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  choose ℓ hℓ using fun τ => exists_form_quotWedge_eq_one (H.F τ) D.j_le_N (d'.adapted τ).1.2.2.2.1
    (d'.adapted τ).2.1 (d'.adapted τ).2.2
  have key := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra Ω Ψ Ω).compLinearMap ℓ))
    (d.eq.symm.trans d'.eq)
  have hw := fun τ => form_quotWedge (hj := D.j_le_N) (d'.adapted τ).2.2 (hSe τ) (ℓ τ)
  simp only [map_smul, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, hw, hℓ, Finset.prod_const_one, smul_eq_mul, _root_.mul_one] at key
  have hy : ∀ k, D.y ⟨k, d.c k⟩ ≠ 0 := fun k =>
    Finset.prod_ne_zero_iff.1 (HermMetricEq.segreCoord_ne_zero hz.1 d.inDom.1) k (Finset.mem_univ _)
  have hy' : ∀ k, D.y ⟨k, d'.c k⟩ ≠ 0 := fun k =>
    Finset.prod_ne_zero_iff.1 (HermMetricEq.segreCoord_ne_zero hz.1 d'.inDom.1) k (Finset.mem_univ _)
  have hm' : chartMono D.y d'.c H.aMu ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hy' k)
  have key2 : d'.u = d.u * (∏ k, (D.y ⟨k, d.c k⟩ / D.y ⟨k, d'.c k⟩) ^ H.aMu k) *
      ∏ τ, ((S τ).submatrix (tailIdx D.j_le_N) (tailIdx D.j_le_N)).det := by
    have : (∏ k, (D.y ⟨k, d.c k⟩ / D.y ⟨k, d'.c k⟩) ^ H.aMu k) =
        chartMono D.y d.c H.aMu / chartMono D.y d'.c H.aMu := by
      simp only [chartMono, div_zpow, Finset.prod_div_distrib]
    rw [this, ← mul_div_assoc, div_mul_eq_mul_div, key, mul_div_cancel_right₀ _ hm']
  obtain ⟨vu, hvu, -⟩ := MuLineNormEq.exists_unit_value hz.1 d.inDom d.unit
  replace hvu := HermMetricEq.isValueAt_iff.2 hvu
  have hv := isValueAt_mul (isValueAt_mul hvu (isValueAt_prod Finset.univ fun k _ =>
    isValueAt_zpow (isValueAt_ratio (i := d.c k) (hy' k) (d'.inDom.1 k)) (div_ne_zero (hy k) (hy' k))
      (div_ne_zero (d.inDom.1 k) (d'.inDom.1 k)) (H.aMu k)))
    (isValueAt_prod Finset.univ fun τ _ => isValueAt_det
      (S := (S τ).submatrix (tailIdx D.j_le_N) (tailIdx D.j_le_N))
      (Sz := (HermMetricEq.valM D.y (S τ) z).submatrix (tailIdx D.j_le_N) (tailIdx D.j_le_N))
      fun p q => hSz τ _ _)
  rw [← key2] at hv
  have hz' : (∏ k, ‖z ⟨k, d'.c k⟩‖ ^ H.aMu k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (norm_ne_zero_iff.2 (d'.inDom.1 k))
  unfold MuFrameAt.norm
  rw [valAt_eq hz.1 hv, valAt_eq hz.1 hvu]
  simp only [hq, norm_mul, norm_prod, norm_zpow, norm_div, div_zpow, Finset.prod_div_distrib,
    Finset.prod_mul_distrib]
  field_simp
end LevelTowerAlt.MuLocal
