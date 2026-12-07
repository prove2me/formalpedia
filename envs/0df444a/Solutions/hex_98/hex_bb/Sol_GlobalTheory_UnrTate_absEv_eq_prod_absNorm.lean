-- Prove2me | solution 1 for GlobalTheory.UnrTate.absEv_eq_prod_absNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:43:34.141619+00:00
-- url     : https://prove2.me/submissions/00f24def-7e33-40a3-873c-cedae6024422

import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntValuationNormEqSumResidueDegreeMul
import Definitions.hex_c4.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsEvEqProdNormZpow
import Theorems.hex_47.hex_94.Thm_GlobalTheory_UnrTate_completion_norms_norm_eq_zpow
import Theorems.hex_a8.hex_d9.Thm_GlobalTheory_UnrTate_completion_norms_toCompl_eq
import Theorems.hex_e1.hex_2d.Thm_GlobalTheory_UnrTate_completion_norms_continuous_norm_completionsOver
import Theorems.hex_2b.hex_a0.Thm_GlobalTheory_UnrTate_completion_norms_mem_aboveF_iff
import Theorems.hex_74.hex_d2.Thm_GlobalTheory_UnrTate_completion_norms_absNorm_eq_pow
import Theorems.hex_94.hex_0f.Thm_GlobalTheory_UnrTate_completion_norms_prod_zpow_eq
import Theorems.hex_7e.hex_0b.Thm_GlobalTheory_UnrTate_completion_norms_lt_of_le_exp_log_sub_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_6e.hex_78.Thm_Formalism_UG_P_levelaf_valued_algebraMap
import Theorems.hex_cd.hex_45.Thm_GlobalTheory_AdicNormZpowEstimates_norm_eq_zpow
import Theorems.hex_38.hex_bc.Thm_GlobalTheory_BaseIdeleTriv_mem_aboveF
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_f7.hex_3d.Thm_GlobalTheory_Doubling_absEv_apply
import Theorems.hex_3c.hex_a1.Thm_GlobalTheory_EtaProduct_mem_aboveF
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b7.hex_2b.Thm_GlobalTheory_LFun_SplitChart_toCompl_eq
import Theorems.hex_41.hex_9e.Thm_GlobalTheory_LFun_mem_aboveF
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_c5.hex_3d.Thm_GlobalTheory_Mem_EtaExt_mem_aboveF
import Theorems.hex_3f.hex_2c.Thm_GlobalTheory_Mem_UnitOpen_isOpen_val_le
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_NbVec_IntE_sub
import Theorems.hex_e5.hex_3b.Thm_GlobalTheory_NormValuation_log_valuation_norm_eq_sum
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_0f.hex_c4.Thm_GlobalTheory_ToricDistribution_mem_aboveF
import Theorems.hex_8e.hex_27.Thm_GlobalTheory_UnrTate_valAt_of_under
import Theorems.hex_ea.hex_82.Thm_GroundTheory_Global_SemiLocal_norm_one_tmul
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open GlobalTheory GlobalTheory.UnrTate
open GroundTheory.Global.SemiLocal completion_norms
namespace GlobalTheory.UnrTate
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : Pl F) (x : (Fv F v ⊗[F] E)ˣ), ((absEv F E v x : ℝ≥0) : ℝ) =
      ∏ w ∈ Formalism.L2.Host.aboveF (L := E) F v, (Ideal.absNorm w.asIdeal : ℝ) ^ (-GlobalTheory.UnrTate.ordAt v w x) := by
  intro F E _ _ _ _ _ v x
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  set z : CompletionsOver E v := tensorEquiv E v x.1 with hz
  have hN : Algebra.norm (Fv F v) x.1 = Algebra.norm (Fv F v) z :=
    (Algebra.norm_eq_of_algEquiv (tensorEquiv E v) x.1).symm
  have hzu : IsUnit z := x.isUnit.map (tensorEquiv E v)
  have hzw : ∀ w, z w ≠ 0 := fun w => (hzu.map (Pi.evalRingHom _ w)).ne_zero
  have hNz : Algebra.norm (Fv F v) z ≠ 0 := (hzu.map (Algebra.norm (Fv F v))).ne_zero
  set c : Fv F v := Algebra.norm (Fv F v) z with hc
  have hc0 : Valued.v c ≠ 0 := (Valuation.ne_zero_iff _).2 hNz
  have hzw0 : ∀ w, Valued.v (z w) ≠ 0 := fun w => (Valuation.ne_zero_iff _).2 (hzw w)
  let U : Set (CompletionsOver E v) :=
    (⋂ w, {y | Valued.v (y w - z w) ≤ WithZero.exp (WithZero.log (Valued.v (z w)) - 1)}) ∩
      {y | Valued.v (Algebra.norm (Fv F v) y - c) ≤ WithZero.exp (WithZero.log (Valued.v c) - 1)}
  have hU : IsOpen U := by
    refine (isOpen_iInter_of_finite fun w => ?_).inter ?_
    · exact IsOpen.preimage (f := fun y : CompletionsOver E v => y w - z w)
        ((continuous_apply w).sub continuous_const)
        (GlobalTheory.Mem.UnitOpen.isOpen_val_le w.1 (WithZero.log (Valued.v (z w)) - 1))
    · exact IsOpen.preimage (f := fun y : CompletionsOver E v => Algebra.norm (Fv F v) y - c)
        ((continuous_norm_completionsOver v).sub continuous_const)
        (GlobalTheory.Mem.UnitOpen.isOpen_val_le v (WithZero.log (Valued.v c) - 1))
  have hzU : z ∈ U := by
    refine ⟨Set.mem_iInter.2 fun w => ?_, ?_⟩
    · show Valued.v (z w - z w) ≤ _
      rw [sub_self, map_zero]; exact zero_le'
    · show Valued.v (c - c) ≤ _
      rw [sub_self, map_zero]; exact zero_le'
  obtain ⟨b, hb1, hb2⟩ := (denseRange_algebraMap_completionsOver E v).exists_mem_open hU ⟨z, hzU⟩
  have hbw : ∀ w : PlacesOver E v, Valued.v (algebraMap E (w.1.adicCompletion E) b) = Valued.v (z w) := fun w =>
    Valuation.map_eq_of_sub_lt _ (lt_of_le_exp_log_sub_one (hzw0 w) (Set.mem_iInter.1 hb1 w))
  have hbN : Valued.v (Algebra.norm (Fv F v) (algebraMap E (CompletionsOver E v) b)) = Valued.v c :=
    Valuation.map_eq_of_sub_lt _ (lt_of_le_exp_log_sub_one hc0 hb2)
  have hNb : Algebra.norm (Fv F v) (algebraMap E (CompletionsOver E v) b) =
      algebraMap F (Fv F v) (Algebra.norm F b) := by
    rw [← tensorEquiv_one_tmul, Algebra.norm_eq_of_algEquiv, norm_one_tmul]
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [hNb, Algebra.norm_zero, map_zero, map_zero] at hbN
    exact hc0 hbN.symm
  have hq : (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors (I := v.asIdeal)).2
      (mem_nonZeroDivisors_of_ne_zero v.ne_bot)

  have hL : ((absEv F E v x : ℝ≥0) : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^
      ∑ w ∈ Formalism.L2.Host.aboveF (L := E) F v,
        (w.asIdeal.inertiaDeg (𝓞 F) : ℤ) * WithZero.log (w.valuation E b) := by
    rw [GlobalTheory.Doubling.absEv_apply, coe_nnnorm, hN, norm_eq_zpow v hNz, ← hbN, hNb,
      Formalism.UG.P.levelaf_valued_algebraMap]
    exact congrArg _ (GlobalTheory.NormValuation.log_valuation_norm_eq_sum F E v (Units.mk0 b hb0) _ (mem_aboveF_iff v))
  rw [hL, ← prod_zpow_eq _ hq]
  refine Finset.prod_congr rfl fun w hw => ?_
  have h := mem_aboveF.1 hw
  haveI : w.asIdeal.LiesOver v.asIdeal := ⟨by rw [← h]; rfl⟩
  have hval : -ordAt v w x = WithZero.log (w.valuation E b) := by
    rw [ordAt, neg_neg, valAt_of_under h, toCompl_eq v ⟨w, inferInstance⟩ h, ← hz, ← hbw ⟨w, inferInstance⟩,
      Formalism.UG.P.levelaf_valued_algebraMap]
  rw [hval, absNorm_eq_pow v w, Nat.cast_pow, ← zpow_natCast, ← zpow_mul]
end GlobalTheory.UnrTate
