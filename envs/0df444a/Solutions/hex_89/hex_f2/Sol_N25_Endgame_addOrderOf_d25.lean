-- Prove2me | solution 1 for N25.Endgame.addOrderOf_d25
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T19:04:10.356259+00:00
-- url     : https://prove2.me/submissions/ea344e16-3438-46ad-ae94-fe31f9c52288

import Mathlib
import Definitions.hex_33.hex_08.Def_N25_CuspidalSubgroup
import Theorems.hex_a9.hex_69.Thm_N25_Endgame_coe_d25
import Theorems.hex_7a.hex_36.Thm_N25_Endgame_pG25_degree
import Definitions.hex_11.hex_d6.Def_N25_SelectedCusps
import Theorems.hex_dd.hex_7b.Thm_N25_Endgame_cusp_difference_killed25
import Definitions.hex_b3.hex_34.Def_N25_PointDifference
import Definitions.hex_b9.hex_a1.Def_N25_Units
import Definitions.hex_5f.hex_b5.Def_N25_UnitOrders
import Theorems.hex_3d.hex_9e.Thm_N25_Endgame_cuspChoice25_spec
import Definitions.hex_e1.hex_84.Def_N25_Endgame
import Definitions.hex_49.hex_37.Def_AlgebraicCurve_BaseChangeGalois
import Definitions.hex_9f.hex_2a.Def_N25_UnitSeries
import Definitions.hex_df.hex_67.Def_ModularCurve_LaurentCoeff
import Theorems.hex_9f.hex_bf.Thm_ModularCurve_ord_qInftyPlaceBar
import Definitions.hex_21.hex_e2.Def_ModularCurve_JqCoeff
import Definitions.hex_c1.hex_33.Def_N25
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Theorems.hex_09.hex_6b.Thm_ModularCurve_isCurveOver_and_essFiniteType_laurentBaseChange_xHFunctionField
import Theorems.hex_2a.hex_4e.Thm_ModularCurve_JOneES_exists_transcendental_finiteDimensional_laurentBaseChange
import Theorems.hex_35.hex_92.Thm_AlgebraicCurve_Place_exists_comap_algebraMap_eq_of_constantFieldExtension
import Definitions.hex_24.hex_b0.Def_ModularCurve_ComplexPlaceDictionaryOf
import Theorems.hex_ba.hex_43.Thm_ModularCurve_jqModC_mem_intFormRatiosC
import Theorems.hex_b7.hex_6d.Thm_ModularCurve_exists_ringHom_place_order_eq_mul_ord_of_qExpansion_slash
import Theorems.hex_27.hex_02.Thm_ModularCurve_ord_eq_neg_width_of_order_eq_mul_ord_of_qExpansion_slash
import Theorems.hex_d1.hex_03.Thm_ModularCurve_finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_gammaH_eq_index
import Theorems.hex_8a.hex_b9.Thm_ModularCurve_exists_tendsto_realizeOf_mul_exp_of_not_mem_toValuationSubring
import Definitions.hex_83.hex_3e.Def_N25_UnitAnalytic
import Definitions.hex_33.hex_e4.Def_ModularCurve_SiegelFunction
import Theorems.hex_08.hex_8c.Thm_ModularCurve_qExpansion_discriminant_eq_map_X_mul_dedekindEtaUnit
import Theorems.hex_18.hex_9c.Thm_ModularCurve_realizeOf_eq_div
import Theorems.hex_8e.hex_86.Thm_ModularCurve_exists_complexPlaceDictionaryOf
import Theorems.hex_fe.hex_bd.Thm_ModularCurve_ComplexPlaceDictionaryOf_exists_pt_eq_of_mem
import Theorems.hex_b0.hex_8a.Thm_N25_Endgame_pointDiff_eq_zero_iff_generic25
import Theorems.hex_10.hex_14.Thm_ModularCurve_natCard_fibres_jqModC_eq_natCard_doubleCoset_of_finrank_eq_index
import Theorems.hex_f1.hex_65.Thm_ModularCurve_two_mul_genusFF_add_card_fibres_eq_finrank_add_two_of_gamma1_le
import Theorems.hex_7d.hex_93.Thm_AlgebraicCurve_genus_eq_zero_of_isPrincipal_single_sub_single
import Theorems.hex_84.hex_37.Thm_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver
import Theorems.hex_2e.hex_b1.Thm_AlgebraicCurve_dCoordGenerates_of_isCurveOver
import Theorems.hex_e4.hex_50.Thm_AlgebraicCurve_functionFieldRiemannRoch_of_isAlgClosed_of_transcendental
import Theorems.hex_d7.hex_f1.Thm_AlgebraicCurve_constantsAreBase_of_isAlgClosed_of_transcendental
import Theorems.hex_35.hex_ea.Thm_AlgebraicCurve_genus_eq_genusFF
import Theorems.hex_78.hex_65.Thm_AlgebraicCurve_stichtenothGenusExists_of_isCurveOver
import Theorems.hex_d4.hex_f0.Thm_AlgebraicCurve_weilDualityAdelic_of_functionFieldRiemannRoch_of_stichtenothGenusExists
import Theorems.hex_e0.hex_51.Thm_KeystoneLadder_SameP1Vec_trans

set_option autoImplicit false

namespace N25.Endgame

theorem _root_.solution : addOrderOf d25 = 71 := by
  let : Fact (Nat.Prime 71) := ⟨by decide⟩
  have hk : (71 : ℕ) • d25 = 0 := by
    apply Subtype.ext
    rw [AddSubgroup.coe_nsmul, coe_d25]
    exact cusp_difference_killed25 0 1
  have hn : d25 ≠ 0 := by
    intro h
    have hv := congrArg (fun x : ↥N25.M => (x : N25.J)) h
    rw [coe_d25] at hv
    change pointDiff (pG25 0) (pG25 1)
      ((pG25_degree 0).trans (pG25_degree 1).symm) = 0 at hv
    have hp := (pointDiff_eq_zero_iff_generic25 (pG25 0) (pG25 1)
      (pG25_degree 0) (pG25_degree 1)).mp hv
    have hi := cuspChoice25_spec.2.2.1 hp
    exact (by decide : (0 : Fin 5) ≠ 1) hi
  exact addOrderOf_eq_prime hk hn

end N25.Endgame
