-- Prove2me | solution 1 for Formalism.L2.Th1.Top.lubin_tate_transfer_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:51:35.426666+00:00
-- url     : https://prove2.me/submissions/a368feb7-bfbc-4e2d-877e-eb602c785646

import Definitions.hex_a3.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_UniformGaussModelConditionEquivalent
import Definitions.hex_b7.hex_be.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThetaAdditiveHomogeneousHomothety
import Definitions.hex_f1.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OrthogonalShapeOneLetter
import Definitions.hex_d3.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_FourthPowerStandardLattice
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_4a.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThetaKappaShapeOfTransferIntegrality
import Theorems.hex_c5.hex_76.Thm_Formalism_L2_Th1_Top_AlgebraicValuationTrichotomy_subst_rescale
import Theorems.hex_54.hex_0c.Thm_Formalism_L2_Th1_Top_AlgebraicValuationTrichotomy_ne_zero_of_norm
import Theorems.hex_29.hex_b5.Thm_Formalism_L2_Th1_Top_AlgebraicValuationTrichotomy_symm_ne_zero
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_10.hex_9a.Thm_Formalism_InvariantFactorPaths_G7_mvExp_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_fb.hex_98.Thm_Formalism_L2_Th1_C_USideA_subst_rescale
import Theorems.hex_11.hex_f7.Thm_Formalism_L2_Th1_C_USideB_subst_rescale
import Theorems.hex_35.hex_ed.Thm_Formalism_L2_Th1_C_WeierstrassCurveSeries_logPair
import Theorems.hex_2b.hex_e9.Thm_Formalism_L2_Th1_C_mvExp_add
import Theorems.hex_58.hex_6c.Thm_Formalism_L2_Th1_C_mvExp_zero
import Theorems.hex_d5.hex_7a.Thm_Formalism_L2_Th1_D_BrC_logPair
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_3e.hex_5d.Thm_Formalism_L2_Th1_F_homogeneity
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_36.hex_b1.Thm_Formalism_L2_Th1_Top_ConjugatePartitionShape_cc_ph
import Theorems.hex_bc.hex_45.Thm_Formalism_L2_Th1_Top_ConjugatePartitionShape_factors
import Theorems.hex_ce.hex_9a.Thm_Formalism_L2_Th1_Top_ThetaHomothety_taylor0_scale
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (lgF UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual Th alphaQ kernel4
  LocalStandard KappaExists TransInt)
open AlgebraicValuationTrichotomy
namespace Formalism.L2.Th1.Top
theorem _root_.solution : TransIntLT := by
  intro l _ hl L ι g2 g3 ε s2 hN hg2 hg3 hD hε hθ ω₀ hω hω2 s N hN0 hlN hs
  have he0 : ι.symm (ε : ℂ_[l]) ≠ 0 := symm_ne_zero ι hε
  have hιe : ι (ι.symm (ε : ℂ_[l])) = (ε : ℂ_[l]) := ι.apply_symm_apply _
  have hε0 : (ε : ℂ_[l]) ≠ 0 := ne_zero_of_norm hε
  obtain ⟨hlat, -, -, -, -, -, hS, -, -, hG2, hG3⟩ := Formalism.L2.Th1.F.homogeneity L _ he0
  obtain ⟨n2, n3, ns⟩ := hN
  have h2 : (g2 : ℂ_[l]) = ι (Formalism.L2.Th1.F.scalePair L _ he0).g₂ := by
    rw [hG2, map_mul, map_inv₀, map_pow, hιe, n2]
    field_simp
  have h3 : (g3 : ℂ_[l]) = ι (Formalism.L2.Th1.F.scalePair L _ he0).g₃ := by
    rw [hG3, map_mul, map_inv₀, map_pow, hιe, n3]
    field_simp
  have hs2 : (s2 : ℂ_[l]) = ι (Formalism.L2.Th1.F.s2 (Formalism.L2.Th1.F.scalePair L _ he0)) := by
    rw [hS, map_mul, map_inv₀, map_pow, hιe, ns]
    field_simp
  have hω' : ι.symm (ε : ℂ_[l]) * ω₀ ∈ (Formalism.L2.Th1.F.scalePair L _ he0).lattice := by
    rw [hlat, ← mul_assoc, inv_mul_cancel₀ he0, one_mul]
    exact hω
  have hω2' : ι.symm (ε : ℂ_[l]) * ω₀ / 2 ∉ (Formalism.L2.Th1.F.scalePair L _ he0).lattice := by
    rw [hlat, mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ he0, one_mul]
    exact hω2
  have hs' : (N : ℂ) * (ι.symm (ε : ℂ_[l]) * s) ∈ (Formalism.L2.Th1.F.scalePair L _ he0).lattice := by
    rw [hlat]
    convert hs using 1
    field_simp
  obtain ⟨V, hV, hVeq⟩ := ConjugatePartitionShape.factors l hl (Formalism.L2.Th1.F.scalePair L _ he0) ι g2 g3 ε s2 h2 h3 hs2
    hg2 hg3 hD hε hθ _ hω' hω2' N hN0 hlN _ hs'
  have hlp := Formalism.L2.Th1.D.BrC.logPair (K := ℂ_[l]) (show 2 ≤ l by omega)
  have hmap : ∀ T : PowerSeries ℂ, PowerSeries.rescale (ε : ℂ_[l]) (PowerSeries.map (ι : ℂ →+* ℂ_[l]) T) =
      PowerSeries.map (ι : ℂ →+* ℂ_[l]) (PowerSeries.rescale (ι.symm (ε : ℂ_[l])) T) := by
    intro T
    ext n
    simp [PowerSeries.coeff_rescale, hιe]
  have hT : Formalism.L2.Th1.Top.thetaOne l (Formalism.L2.Th1.F.scalePair L _ he0) ι (ε : ℂ_[l])
      (ι.symm (ε : ℂ_[l]) * ω₀) (ι.symm (ε : ℂ_[l]) * s) =
      (PowerSeries.map (ι : ℂ →+* ℂ_[l]) (Formalism.L2.Th1.F.taylor0
        (Formalism.L2.Th1.F.opU L s (Formalism.L2.Th1.F.th0 L (ω₀ / 2))))).subst (lgF ℂ_[l] l) := by
    rw [← ThetaHomothety.taylor0_scale L _ he0 ω₀ s, ← hmap]
    unfold Formalism.L2.Th1.Top.thetaOne
    rw [subst_rescale _ _ hlp.1]
  have hc : PowerSeries.constantCoeff (phL l g2 g3 s2 ε) = 0 := ConjugatePartitionShape.cc_ph l (by omega) g2 g3 s2 ε
  have hc' : MvPowerSeries.constantCoeff (-(phL l g2 g3 s2 ε)) = 0 := by
    rw [map_neg]
    exact neg_eq_zero.mpr hc
  rw [← hT, ← hVeq]
  change Formalism.L2.Th1.E.IntS (Formalism.DworkPowerSeriesWeights.mvExp (phL l g2 g3 s2 ε) * (Formalism.DworkPowerSeriesWeights.mvExp (-(phL l g2 g3 s2 ε)) * V))
  have key : Formalism.DworkPowerSeriesWeights.mvExp (phL l g2 g3 s2 ε) * Formalism.DworkPowerSeriesWeights.mvExp (-(phL l g2 g3 s2 ε)) = 1 := by
    have h1 := Formalism.L2.Th1.C.mvExp_add hc hc'
    rw [add_neg_cancel, Formalism.L2.Th1.C.mvExp_zero] at h1
    exact h1.symm
  rw [← mul_assoc, key, one_mul]
  exact hV
end Formalism.L2.Th1.Top
