-- Prove2me | solution 1 for N25.cuspArithmeticCensus
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:58:00.4812+00:00
-- url     : https://prove2.me/submissions/a676096f-0464-4e1a-8627-71e10f27cd90

import Mathlib
import Definitions.hex_11.hex_d6.Def_N25_SelectedCusps
import Theorems.hex_f3.hex_b7.Thm_N25_cusp_middle_closed_degree_lower_bound
import Definitions.hex_e1.hex_84.Def_N25_Endgame
import Definitions.hex_d5.hex_fc.Def_AlgebraicCurve_PlaceEvaluation
import Definitions.hex_24.hex_b0.Def_ModularCurve_ComplexPlaceDictionaryOf
import Definitions.hex_8d.hex_52.Def_ModularCurve_X0ModL
import Definitions.hex_c1.hex_33.Def_N25
import Definitions.hex_21.hex_e2.Def_ModularCurve_JqCoeff
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_07.hex_39.Def_AlgebraicCurve_RatFuncPlaces
import Theorems.hex_09.hex_6b.Thm_ModularCurve_isCurveOver_and_essFiniteType_laurentBaseChange_xHFunctionField
import Theorems.hex_2a.hex_4e.Thm_ModularCurve_JOneES_exists_transcendental_finiteDimensional_laurentBaseChange
import Theorems.hex_35.hex_92.Thm_AlgebraicCurve_Place_exists_comap_algebraMap_eq_of_constantFieldExtension
import Theorems.hex_ba.hex_43.Thm_ModularCurve_jqModC_mem_intFormRatiosC
import Theorems.hex_08.hex_a0.Thm_ModularCurve_transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC
import Theorems.hex_d1.hex_03.Thm_ModularCurve_finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_gammaH_eq_index
import Theorems.hex_10.hex_14.Thm_ModularCurve_natCard_fibres_jqModC_eq_natCard_doubleCoset_of_finrank_eq_index
import Theorems.hex_a9.hex_3a.Thm_AlgebraicCurve_finrank_le_and_natCard_places_le_of_constantFieldExtension_adjoin
import Theorems.hex_b7.hex_6d.Thm_ModularCurve_exists_ringHom_place_order_eq_mul_ord_of_qExpansion_slash
import Theorems.hex_27.hex_02.Thm_ModularCurve_ord_eq_neg_width_of_order_eq_mul_ord_of_qExpansion_slash
import Theorems.hex_7e.hex_38.Thm_ModularCurve_modularFunctionFieldFullC_le_qExpFunctionFieldC_gamma0
import Definitions.hex_e1.hex_cf.Def_ModularForm_HeckeOperator
import Definitions.hex_23.hex_b2.Def_ModularCurve_X0
import Theorems.hex_cd.hex_5f.Thm_ModularCurve_hasSum_jNum_qParam
import Definitions.hex_83.hex_3e.Def_N25_UnitAnalytic
import Theorems.hex_6b.hex_7b.Thm_ModularCurve_jqModC_eq_qExpansion_E4_cube_div_discriminant
import Theorems.hex_97.hex_7c.Thm_ModularForm_exists_degeneracy_Gamma0
import Theorems.hex_e8.hex_40.Thm_ModularCurve_laurent_qParam_coeff_unique
import Theorems.hex_18.hex_9c.Thm_ModularCurve_realizeOf_eq_div
import Definitions.hex_ec.hex_76.Def_AlgebraicCurve_ConstantFieldPullback
import Definitions.hex_74.hex_45.Def_ModularCurve_GeometricBaseChange
import Theorems.hex_9f.hex_bf.Thm_ModularCurve_ord_qInftyPlaceBar
import Theorems.hex_f0.hex_dd.Thm_AlgebraicCurve_Place_ord_eq_zero_of_isAlgebraic
import Theorems.hex_cb.hex_00.Thm_AlgebraicCurve_Place_ramificationIndex_forgetConstants_eq_one_of_isConstantFieldExtension
import Theorems.hex_e1.hex_e4.Thm_ModularCurve_JOneES_exists_transcendental_finiteDimensional_qExpFunctionFieldC
import Theorems.hex_e7.hex_ba.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField
import Theorems.hex_18.hex_a2.Thm_AlgebraicCurve_Place_not_mem_iff_ord_neg
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Theorems.hex_cf.hex_65.Thm_N25_fricke_closed_cusp_degree_lower_bound
import Definitions.hex_97.hex_84.Def_N25_LocalKummerCharacter
import Theorems.hex_3f.hex_ed.Thm_ModularCurve_diamondAutHBar_mul_and_diamondAutHBar_one
import Theorems.hex_59.hex_bd.Thm_ValuationSubring_exists_mem_inertiaSubgroupIn_cyclotomicCharacter_eq
import Theorems.hex_b1.hex_46.Thm_ValuationSubring_exists_mem_inertiaSubgroupIn_padicIntegers_localGaloisToGlobal_eq
import Theorems.hex_98.hex_11.Thm_ExtCitation_cycloChar_primeLocalToGlobal_eq_one_of_mem_inertia
import Theorems.hex_31.hex_3b.Thm_ExtCitation_exists_isFrobeniusAt_apply_primeLocalToGlobal
import Theorems.hex_6c.hex_3e.Thm_ValuationSubring_cycloChar_eq_unitOfCoprime_of_isFrobeniusAt
import Theorems.hex_a5.hex_a0.Thm_ExtCitation_liesOverPrime_primeLocalPlace
import Theorems.hex_08.hex_38.Thm_ModularCurve_diamondAutHBar_eq_refl_of_mem_or_neg_mem
import Theorems.hex_fe.hex_66.Thm_ModularCurve_exists_monoidHom_gamma0_algEquiv_qExpFunctionFieldC_gammaH_of_charZero
import Theorems.hex_2f.hex_1b.Thm_ModularCurve_diamondAutHBar_apply_coeffEmb_eq_coeffEmb_ringAut_apply
import Theorems.hex_3b.hex_f7.Thm_ModularCurve_order_jqModC
import Theorems.hex_cf.hex_8e.Thm_AlgebraicCurve_exists_finset_sum_neg_ord_eq_finrank_of_isAlgClosed
import Theorems.hex_6d.hex_a4.Thm_ModularCurve_heckeDiamondInputsHAll
import Theorems.hex_0d.hex_c5.Thm_ModularCurve_exists_algEquiv_xHFunctionFieldBar_slash_fricke_and_galois_smul
import Theorems.hex_1f.hex_4c.Thm_ModularCurve_coe_apply_eq_qExpand_jqModC_of_forall_coeffMap_mul_qExpansion_slash_fricke_eq
import Definitions.hex_c3.hex_f0.Def_ModularCurve_ArithmeticGalois
import Definitions.hex_49.hex_37.Def_AlgebraicCurve_BaseChangeGalois
import Theorems.hex_da.hex_7d.Thm_AlgebraicCurve_essFiniteType_of_transcendental_of_finiteDimensional
import Theorems.hex_70.hex_42.Thm_AlgebraicCurve_Place_sum_deg_fiberConstants_eq_deg_of_isCurveOver
import Theorems.hex_35.hex_08.Thm_N25_cuspArithmeticCensus_of_degree_bounds
import Definitions.hex_16.hex_da.Def_FieldTheory_RatAlgClosureGalois
import Theorems.hex_0f.hex_6e.Thm_AlgebraicCurve_Place_exists_forgetConstants_restrict_eq_of_isConstantFieldExtension

set_option autoImplicit false

open ModularCurve AlgebraicCurve N25.Endgame

open scoped MatrixGroups

namespace N25

/-- The closed cusp degrees are five ones, four and five; there are fourteen geometric cusps. -/
theorem _root_.solution :
    ∃ P4 P5 : QPlace, P4.deg = 4 ∧ P5.deg = 5 ∧
      P4.ord j25 = -5 ∧ P5.ord j25 = -25 ∧
      (∀ P : QPlace, ModularCurve.IsCusp j25 P ↔
        (∃ i : Fin 5, P = pQ25 i) ∨ P = P4 ∨ P = P5) ∧
      Nat.card {G : GPlace // G.ord (emb25 j25) < 0} = 14 := by
  let ι : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let W : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![(0 : ℝ), -1; 25, 0] (by norm_num [Matrix.det_fin_two])
  obtain ⟨P4, hc4, ho4, hl4⟩ := cusp_middle_closed_degree_lower_bound ι.toRingHom
  obtain ⟨P5, hc5, ho5, hl5⟩ := fricke_closed_cusp_degree_lower_bound ι.toRingHom W rfl
  obtain ⟨hg, _, hd4, hd5, hclass⟩ :=
    cuspArithmeticCensus_of_degree_bounds P4 P5 hc4 hc5 ho4 ho5 hl4 hl5
  refine ⟨P4, P5, hd4, hd5, ho4, ho5, hclass, ?_⟩
  let e : {G : GPlace // IsCusp (emb25 j25) G} ≃
      {G : GPlace // G.ord (emb25 j25) < 0} :=
    Equiv.subtypeEquivRight (fun G => G.not_mem_iff_ord_neg _)
  exact (Nat.card_congr e).symm.trans hg

end N25
