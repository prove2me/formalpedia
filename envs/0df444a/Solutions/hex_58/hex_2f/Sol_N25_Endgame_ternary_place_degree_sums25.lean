-- Prove2me | solution 1 for N25.Endgame.ternary_place_degree_sums25
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T19:23:20.833198+00:00
-- url     : https://prove2.me/submissions/58ca3d82-092d-4793-b8b5-b6555a21483e

import Mathlib
import Theorems.hex_e0.hex_31.Thm_N25_Endgame_ternary_place_counts25
import Definitions.hex_19.hex_e6.Def_N25_FiniteBaseFunctionFields
import Definitions.hex_67.hex_f0.Def_N25_CanonicalModularDictionaryGoodCharacteristic
import Definitions.hex_ad.hex_73.Def_AlgebraicCurve_PlaceFieldEquiv
import Definitions.hex_70.hex_66.Def_N25_CanonicalPointPlaces
import Definitions.hex_20.hex_8f.Def_N25_CanonicalNormalizedPoints
import Definitions.hex_06.hex_2a.Def_N25_NormalizedPointPivot
import Definitions.hex_0d.hex_28.Def_N25_ExplicitBinaryFieldSemantics
import Definitions.hex_4d.hex_07.Def_N25_ExplicitSmallThreeSemantic
import Definitions.hex_0b.hex_1f.Def_N25_ExplicitF16Field
import Definitions.hex_a1.hex_da.Def_N25_NormalizedPointPredicates
import Definitions.hex_e8.hex_ff.Def_N25_CanonicalThreeNormalization
import Definitions.hex_40.hex_77.Def_N25_ExplicitSmallThreeFields
import Definitions.hex_0f.hex_10.Def_N25_ExplicitKummerThreeProjective
import Definitions.hex_d3.hex_c8.Def_N25_ExplicitWeilThreeLinear
import Definitions.hex_0c.hex_68.Def_N25_ExplicitKummerThreeF81
import Theorems.hex_71.hex_b8.Thm_N25_Endgame_frobenius_fixedPlaces_card_eq_finiteField25
import Definitions.hex_e1.hex_84.Def_N25_Endgame
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_2e.hex_46.Def_N25_UnitLaurentField
import Definitions.hex_85.hex_90.Def_N25_CoefficientMap
import Theorems.hex_61.hex_46.Thm_ModularCurve_qExpFunctionFieldC_eq_adjoin_image_coeffMap_qExpFunctionFieldC
import Theorems.hex_ea.hex_2c.Thm_ModularCurve_transcendental_jqModC
import Definitions.hex_8d.hex_52.Def_ModularCurve_X0ModL
import Theorems.hex_17.hex_78.Thm_ModularCurve_exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed
import Theorems.hex_79.hex_b9.Thm_ModularCurve_finiteDimensional_and_finrank_adjoin_le_of_eq_coeffMap
import Theorems.hex_e7.hex_ba.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField
import Theorems.hex_da.hex_7d.Thm_AlgebraicCurve_essFiniteType_of_transcendental_of_finiteDimensional
import Theorems.hex_af.hex_36.Thm_AlgebraicCurve_finite_fixedPoints_restrictAlong_iterate_and_natCard_eq_sum_divisors
import Definitions.hex_e2.hex_72.Def_N25_GenusFourNumerator
import Theorems.hex_51.hex_f0.Thm_AlgebraicCurve_constantsAreBase_of_deg_eq_one
import Theorems.hex_db.hex_ab.Thm_ModularCurve_deg_qInftyPlaceBar
import Theorems.hex_3b.hex_f7.Thm_ModularCurve_order_jqModC
import Theorems.hex_00.hex_c1.Thm_AlgebraicCurve_genusFF_eq_of_constantFieldExtension_of_finite_of_isAlgClosed
import Theorems.hex_2b.hex_88.Thm_ModularCurve_genusFF_xHFunctionFieldC_eq_genusFF_xHFunctionFieldBar_of_not_dvd
import Definitions.hex_c1.hex_33.Def_N25
import Definitions.hex_21.hex_e2.Def_ModularCurve_JqCoeff
import Theorems.hex_ba.hex_43.Thm_ModularCurve_jqModC_mem_intFormRatiosC
import Theorems.hex_d1.hex_03.Thm_ModularCurve_finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_gammaH_eq_index
import Theorems.hex_10.hex_14.Thm_ModularCurve_natCard_fibres_jqModC_eq_natCard_doubleCoset_of_finrank_eq_index
import Theorems.hex_f1.hex_65.Thm_ModularCurve_two_mul_genusFF_add_card_fibres_eq_finrank_add_two_of_gamma1_le
import Theorems.hex_f0.hex_7b.Thm_AlgebraicCurve_card_effectiveDivisors_mul_eq_sum
import Theorems.hex_e7.hex_c0.Thm_AlgebraicCurve_exists_LPolynomial_of_finite
import Theorems.hex_e9.hex_b9.Thm_MazurProof_RationalPointsN25QuotientWeilThree_ternary_extension_cardinalities
import Definitions.hex_69.hex_b7.Def_N25_ExplicitWeil
import Definitions.hex_5b.hex_9a.Def_N25_ExplicitWeilThreeDefs
import Theorems.hex_92.hex_b4.Thm_N25_Endgame_frobenius_fixedPlaces_card_eq_degree_sum25
import Theorems.hex_e0.hex_51.Thm_KeystoneLadder_SameP1Vec_trans

/-! The full zeta identity of the specified ternary modular function field. -/
noncomputable section

namespace N25.Endgame

open MazurProof.RationalPointsN25QuotientWeilThree

/-- The four weighted place counts on the literal prime-field form. -/
theorem _root_.solution :
    ∀ n : Fin 4,
      (∑ d ∈ Nat.divisors (n.val + 1), d *
        Nat.card {v : AlgebraicCurve.Place (ZMod 3) F₃25 | v.deg = d}) =
          (![5, 5, 20, 89] : Fin 4 → ℕ) n := by
  let K := AlgebraicClosure (ZMod 3)
  have h₁ := (frobenius_fixedPlaces_card_eq_degree_sum25 3 K 1 (by norm_num)).symm.trans
    ((frobenius_fixedPlaces_card_eq_finiteField25 3 (ZMod 3) K 1 (by norm_num)
      (by simp [Nat.card_eq_fintype_card])).trans ternary_place_counts25.1)
  have h₂ := (frobenius_fixedPlaces_card_eq_degree_sum25 3 K 2 (by norm_num)).symm.trans
    ((frobenius_fixedPlaces_card_eq_finiteField25 3 F9 K 2 (by norm_num)
      (by simpa [Nat.card_eq_fintype_card] using ternary_extension_cardinalities.2.1)).trans
        ternary_place_counts25.2.1)
  have h₃ := (frobenius_fixedPlaces_card_eq_degree_sum25 3 K 3 (by norm_num)).symm.trans
    ((frobenius_fixedPlaces_card_eq_finiteField25 3 F27 K 3 (by norm_num)
      (by simpa [Nat.card_eq_fintype_card] using ternary_extension_cardinalities.2.2.1)).trans
        ternary_place_counts25.2.2.1)
  have h₄ := (frobenius_fixedPlaces_card_eq_degree_sum25 3 K 4 (by norm_num)).symm.trans
    ((frobenius_fixedPlaces_card_eq_finiteField25 3 F81 K 4 (by norm_num)
      (by simpa [Nat.card_eq_fintype_card] using ternary_extension_cardinalities.2.2.2)).trans
        ternary_place_counts25.2.2.2)
  intro n
  fin_cases n
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

end N25.Endgame
