-- Prove2me | solution 1 for GlobalTheory.TateUnr.mem_locId_iff_count_le_ordV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:43:08.454605+00:00
-- url     : https://prove2.me/submissions/8e580b56-f83e-494a-a3c7-83e3a18238e4

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_3e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedCompW
import Definitions.hex_e3.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdealCountLeOrder
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_54.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdealMemIffOrder
import Theorems.hex_3d.hex_d8.Thm_GlobalTheory_TateUnr_mem_intLoc_of_toCompl
import Theorems.hex_2e.hex_28.Thm_GlobalTheory_TateUnr_one_tmul_mul_mem_locId
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_38.hex_bc.Thm_GlobalTheory_BaseIdeleTriv_mem_aboveF
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_Eis_CosetConv_add
import Theorems.hex_c4.hex_0e.Thm_GlobalTheory_Eis_EisCoeffAt_add
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_Eis_EisValueAt_add
import Theorems.hex_b0.hex_79.Thm_GlobalTheory_Eis_IsEisFamily_add
import Theorems.hex_3c.hex_a1.Thm_GlobalTheory_EtaProduct_mem_aboveF
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_df.hex_c2.Thm_GlobalTheory_IwahoriInj_Deep_neg
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_9f.hex_fd.Thm_GlobalTheory_LFun_complMap_mem
import Theorems.hex_41.hex_9e.Thm_GlobalTheory_LFun_mem_aboveF
import Theorems.hex_c5.hex_3d.Thm_GlobalTheory_Mem_EtaExt_mem_aboveF
import Theorems.hex_62.hex_12.Thm_GlobalTheory_NbVec_IntE_add
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_62.hex_3e.Thm_GlobalTheory_TateUnr_compW_apply
import Theorems.hex_cd.hex_69.Thm_GlobalTheory_TateUnr_valued_compW
import Theorems.hex_0f.hex_c4.Thm_GlobalTheory_ToricDistribution_mem_aboveF
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_b6.hex_ef.Thm_GlobalTheory_UnitarySwap_SelfDual_add
import Theorems.hex_40.hex_c7.Thm_GlobalTheory_UnrTate_valuation_le_of_mem
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler GlobalTheory.LocIdeal
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open GlobalTheory.TateUnr
noncomputable section
open GlobalTheory GlobalTheory.TateUnr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.TateUnr
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (v : Pl F) (𝔞 : FractionalIdeal (𝓞 E)⁰ E), 𝔞 ≠ 0 → ∀ l : idelesAt E (evFin F v),
    (compFin F E v (l.1 : AE F E) ∈ locId v 𝔞 ↔
      ∀ w : aboveF (L := E) F v, FractionalIdeal.count E w.1 𝔞 ≤ ordV v l w) := by
  intro F E _ _ _ _ _ v 𝔞 h𝔞 l
  have hval : ∀ (w : HeightOneSpectrum (𝓞 E)) (hw : w.under (𝓞 F) = v),
      Valued.v (toCompl hw (compFin F E v (l.1 : AE F E))) = WithZero.exp (-ordW hw l) := fun w hw => by
    rw [← compW_apply]; exact valued_compW hw l
  constructor
  · intro hY w
    have hw := mem_aboveF.1 w.2
    have h0 : ∀ y ∈ locId v 𝔞, Valued.v (toCompl hw y) ≤ WithZero.exp (-FractionalIdeal.count E w.1 𝔞) := by
      intro y hY
      induction hY using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨c, hc, x, hx, rfl⟩ := hy
        have h2 : Valued.v (algebraMap E (w.1.adicCompletion E) x) = w.1.valuation E x :=
          HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w.1 x
        rw [toCompl_tmul, map_mul, h2]
        have h3 : Valued.v (complMap hw c) ≤ 1 :=
          (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (complMap_mem hw hc)
        exact (mul_le_mul' h3 (GlobalTheory.UnrTate.valuation_le_of_mem w.1 hx)).trans_eq (one_mul _)
      | zero => rw [map_zero, map_zero]; exact zero_le'
      | add y z _ _ hy hz => rw [map_add]; exact Valuation.map_add_le _ hy hz
      | neg y _ hy => rw [map_neg, Valuation.map_neg]; exact hy
    have h1 := h0 _ hY
    rw [hval, WithZero.exp_le_exp] at h1
    change FractionalIdeal.count E w.1 𝔞 ≤ ordW hw l
    linarith
  · intro h
    have key : ∀ z ∈ 𝔞 * 𝔞⁻¹, (1 : Fv F v) ⊗ₜ[F] z * compFin F E v (l.1 : AE F E) ∈ locId v 𝔞 := by
      intro z hz
      refine FractionalIdeal.mul_induction_on hz (fun i hi j hj => ?_) (fun x y hx hy => ?_)
      · rw [← mul_one (1 : Fv F v), ← Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
        refine one_tmul_mul_mem_locId hi (mem_intLoc_of_toCompl fun w hw => ?_)
        have h2 : Valued.v (algebraMap E (w.adicCompletion E) j) = w.valuation E j :=
          HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w j
        rw [map_mul, map_mul, hval, toCompl_tmul, map_one, one_mul, h2]
        have hc := h ⟨w, mem_aboveF.2 hw⟩
        change FractionalIdeal.count E w 𝔞 ≤ ordW hw l at hc
        calc w.valuation E j * WithZero.exp (-ordW hw l)
            ≤ WithZero.exp (-FractionalIdeal.count E w 𝔞⁻¹) * WithZero.exp (-FractionalIdeal.count E w 𝔞) :=
              mul_le_mul' (GlobalTheory.UnrTate.valuation_le_of_mem w hj) (WithZero.exp_le_exp.2 (by linarith))
          _ = 1 := by
              rw [FractionalIdeal.count_inv, neg_neg, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
      · rw [TensorProduct.tmul_add, add_mul]; exact add_mem hx hy
    have h1 : (1 : E) ∈ 𝔞 * 𝔞⁻¹ := by
      rw [mul_inv_cancel₀ h𝔞]; exact FractionalIdeal.one_mem_one _
    have := key 1 h1
    rwa [← Algebra.TensorProduct.one_def, one_mul] at this
end GlobalTheory.TateUnr
