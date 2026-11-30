-- Prove2me | solution 1 for N25.Endgame.rational_reduction_fixed
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:59:05.992742+00:00
-- url     : https://prove2.me/submissions/b67898b7-8f63-43fe-ab52-ca8a6dbdd9b6

import Mathlib
import Theorems.hex_24.hex_23.Thm_N25_Endgame_rational_reduction_fixed_good
import Definitions.hex_b3.hex_34.Def_N25_PointDifference
import Definitions.hex_d8.hex_2d.Def_N25_CuspReduction
import Definitions.hex_11.hex_d6.Def_N25_SelectedCusps
import Definitions.hex_b9.hex_a1.Def_N25_Units
import Definitions.hex_5f.hex_b5.Def_N25_UnitOrders
import Definitions.hex_9f.hex_2a.Def_N25_UnitSeries
import Definitions.hex_e1.hex_84.Def_N25_Endgame
import Theorems.hex_dc.hex_48.Thm_ValuationSubring_exists_isFrobeniusAt_of_liesOverPrime
import Theorems.hex_b7.hex_6d.Thm_ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt
import Theorems.hex_ea.hex_2c.Thm_ModularCurve_transcendental_jqModC
import Definitions.hex_8d.hex_52.Def_ModularCurve_X0ModL
import Theorems.hex_17.hex_78.Thm_ModularCurve_exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed
import Theorems.hex_79.hex_b9.Thm_ModularCurve_finiteDimensional_and_finrank_adjoin_le_of_eq_coeffMap
import Theorems.hex_e1.hex_ff.Thm_ModularCurve_qExpFrobeniusInputsModL_and_finrankAlong_of_transcendental
import Theorems.hex_e7.hex_ba.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField
import Theorems.hex_da.hex_7d.Thm_AlgebraicCurve_essFiniteType_of_transcendental_of_finiteDimensional
import Theorems.hex_51.hex_f0.Thm_AlgebraicCurve_constantsAreBase_of_deg_eq_one
import Theorems.hex_db.hex_ab.Thm_ModularCurve_deg_qInftyPlaceBar
import Theorems.hex_3b.hex_f7.Thm_ModularCurve_order_jqModC
import Definitions.hex_c1.hex_33.Def_N25
import Definitions.hex_21.hex_e2.Def_ModularCurve_JqCoeff
import Theorems.hex_ba.hex_43.Thm_ModularCurve_jqModC_mem_intFormRatiosC
import Theorems.hex_d1.hex_03.Thm_ModularCurve_finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_gammaH_eq_index
import Theorems.hex_10.hex_14.Thm_ModularCurve_natCard_fibres_jqModC_eq_natCard_doubleCoset_of_finrank_eq_index
import Theorems.hex_f1.hex_65.Thm_ModularCurve_two_mul_genusFF_add_card_fibres_eq_finrank_add_two_of_gamma1_le
import Theorems.hex_bd.hex_d3.Thm_ModularCurve_genusFF_gammaH_residueField_eq_of_not_dvd
import Theorems.hex_7d.hex_93.Thm_AlgebraicCurve_genus_eq_zero_of_isPrincipal_single_sub_single
import Theorems.hex_84.hex_37.Thm_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver
import Theorems.hex_2e.hex_b1.Thm_AlgebraicCurve_dCoordGenerates_of_isCurveOver
import Theorems.hex_e4.hex_50.Thm_AlgebraicCurve_functionFieldRiemannRoch_of_isAlgClosed_of_transcendental
import Theorems.hex_35.hex_ea.Thm_AlgebraicCurve_genus_eq_genusFF
import Theorems.hex_78.hex_65.Thm_AlgebraicCurve_stichtenothGenusExists_of_isCurveOver
import Theorems.hex_d4.hex_f0.Thm_AlgebraicCurve_weilDualityAdelic_of_functionFieldRiemannRoch_of_stichtenothGenusExists

set_option autoImplicit false

namespace N25.Endgame

/-- Every rational geometric place reduces to a Frobenius-fixed place at two. -/
theorem _root_.solution
    (D₂ : N25.Endgame.RedDatum25 2)
    (P : N25.Endgame.GPlace)
    (hP : N25.Endgame.IsRationalGeomPlace P) :
    N25.Endgame.frobPlace25 D₂ (N25.Endgame.redPlace25 D₂ P) =
      N25.Endgame.redPlace25 D₂ P :=
  rational_reduction_fixed_good 2 (Or.inl rfl) D₂ P hP

end N25.Endgame
