-- Prove2me | solution 1 for N25.canonicalXH_noncusp25
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T19:19:48.3045+00:00
-- url     : https://prove2.me/submissions/ed0c663a-2343-4a67-a413-2ddd89c2b1c8

import Mathlib
import Theorems.hex_33.hex_9c.Thm_N25_canonicalXHAlgEquiv25_coordinates
import Theorems.hex_80.hex_1c.Thm_N25_canonicalXHPlaceEquiv25_degree
import Theorems.hex_c6.hex_77.Thm_N25_canonicalXHPlaceEquiv25_order
import Definitions.hex_f6.hex_2d.Def_N25_CanonicalModularDictionary
import Theorems.hex_95.hex_7a.Thm_N25_canonicalNoncuspPlace25_unit_orders
import Definitions.hex_85.hex_d6.Def_N25_CanonicalFunctionCoordinates
import Definitions.hex_4c.hex_40.Def_N25_CanonicalNoncuspPlace
import Theorems.hex_a6.hex_5a.Thm_N25_canonicalNoncuspPlace25_degree
import Definitions.hex_37.hex_99.Def_N25_UnitPlanePointPlace
import Theorems.hex_a4.hex_94.Thm_N25_cuspArithmeticCensus
import Definitions.hex_11.hex_d6.Def_N25_SelectedCusps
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
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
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
import Definitions.hex_16.hex_da.Def_FieldTheory_RatAlgClosureGalois
import Theorems.hex_0f.hex_6e.Thm_AlgebraicCurve_Place_exists_forgetConstants_restrict_eq_of_isConstantFieldExtension
import Theorems.hex_28.hex_b4.Thm_N25_U25_orders_rational
import Definitions.hex_b9.hex_a1.Def_N25_Units
import Definitions.hex_5f.hex_b5.Def_N25_UnitOrders
import Definitions.hex_9f.hex_2a.Def_N25_UnitSeries
import Definitions.hex_df.hex_67.Def_ModularCurve_LaurentCoeff
import Theorems.hex_8a.hex_b9.Thm_ModularCurve_exists_tendsto_realizeOf_mul_exp_of_not_mem_toValuationSubring
import Definitions.hex_33.hex_e4.Def_ModularCurve_SiegelFunction
import Theorems.hex_08.hex_8c.Thm_ModularCurve_qExpansion_discriminant_eq_map_X_mul_dedekindEtaUnit
import Theorems.hex_8e.hex_86.Thm_ModularCurve_exists_complexPlaceDictionaryOf
import Theorems.hex_fe.hex_bd.Thm_ModularCurve_ComplexPlaceDictionaryOf_exists_pt_eq_of_mem

/-! Rational noncuspidal canonical points remain noncuspidal on the modular curve. -/
namespace N25

open MazurProof.RationalPointsN25CanonicalPoints

open N25.Endgame

/-- A degree-one modular cusp has nonzero order on the first specified unit. -/
private theorem rational_cusp_first_unit_order_ne_zero
    (P : QPlace) (hP : P.deg = 1) (hcusp : ModularCurve.IsCusp j25 P) :
    P.ord (U25 0) ≠ 0 := by
  obtain ⟨P4, P5, hd4, hd5, _, _, hclass, _⟩ := N25.cuspArithmeticCensus
  have hs : ∃ i : Fin 5, P = pQ25 i := by
    rcases (hclass P).mp hcusp with hs | h4 | h5
    · exact hs
    · subst P
      omega
    · subst P
      omega
  obtain ⟨i, rfl⟩ := hs
  rw [(U25_orders_rational 0).1 i]
  fin_cases i <;> norm_num [unitOrders25]

/-- Zero unit order at a noncuspidal canonical point excludes every rational modular cusp. -/
theorem _root_.solution
    (x y z w : ℚ)
    (hnz : NonzeroQuadruple x y z w)
    (hq : canonicalQuadric x y z w = 0)
    (hc : canonicalCubic x y z w = 0)
    (hnc : ¬ IsCanonicalCusp25 x y z w) :
    ¬ ModularCurve.IsCusp N25.Endgame.j25
      (canonicalXHPlaceEquiv25
        (canonicalNoncuspPlace25 x y z w hnz hq hc hnc)) := by
  intro hcusp
  let P := canonicalNoncuspPlace25 x y z w hnz hq hc hnc
  have hdegree : (canonicalXHPlaceEquiv25 P).deg = 1 := by
    rw [canonicalXHPlaceEquiv25_degree]
    exact canonicalNoncuspPlace25_degree x y z w hnz hq hc hnc
  have hzero : (canonicalXHPlaceEquiv25 P).ord (U25 0) = 0 := by
    rw [← canonicalXHAlgEquiv25_coordinates.1, canonicalXHPlaceEquiv25_order]
    exact (canonicalNoncuspPlace25_unit_orders x y z w hnz hq hc hnc).1
  exact rational_cusp_first_unit_order_ne_zero _ hdegree hcusp hzero

end N25
