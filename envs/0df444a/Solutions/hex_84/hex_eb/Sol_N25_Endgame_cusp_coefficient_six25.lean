-- Prove2me | solution 1 for N25.Endgame.cusp_coefficient_six25
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T19:06:00.818606+00:00
-- url     : https://prove2.me/submissions/b26f79c9-b393-4ff9-8f78-ef66be8898ff

import Mathlib
import Definitions.hex_b3.hex_34.Def_N25_PointDifference
import Definitions.hex_5f.hex_b5.Def_N25_UnitOrders
import Theorems.hex_7a.hex_36.Thm_N25_Endgame_pG25_degree
import Definitions.hex_11.hex_d6.Def_N25_SelectedCusps
import Theorems.hex_3d.hex_9e.Thm_N25_Endgame_cuspChoice25_spec
import Theorems.hex_cf.hex_e2.Thm_N25_unitOrders25_principal_combination
import Definitions.hex_b9.hex_a1.Def_N25_Units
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
import Theorems.hex_e0.hex_51.Thm_KeystoneLadder_SameP1Vec_trans

set_option autoImplicit false

open AlgebraicCurve N25

namespace N25.Endgame

theorem _root_.solution :
    pointDiff (pG25 0) (pG25 2) ((pG25_degree 0).trans (pG25_degree 2).symm) =
      (6 : ℤ) • pointDiff (pG25 0) (pG25 1)
        ((pG25_degree 0).trans (pG25_degree 1).symm) := by
  classical
  let D : Divisor.degZero (K := Qbar) (F := FG) :=
    ⟨Finsupp.single (pG25 0) 1-Finsupp.single (pG25 2) 1, by
      change Divisor.degree (Finsupp.single (pG25 0) 1-Finsupp.single (pG25 2) 1) = 0
      simp [pG25_degree]⟩
  let E : Divisor.degZero (K := Qbar) (F := FG) :=
    ⟨Finsupp.single (pG25 0) 1-Finsupp.single (pG25 1) 1, by
      change Divisor.degree (Finsupp.single (pG25 0) 1-Finsupp.single (pG25 1) 1) = 0
      simp [pG25_degree]⟩
  let c : Fin 5 → ℤ := ![-1,0,-1,-2,0]
  have hc : ∀ k : Fin 5, (∑ r : Fin 5, c r*unitOrders25 r k) =
      ((if k=0 then 1 else 0)-(if k=2 then 1 else 0))-
        6*((if k=0 then 1 else 0)-(if k=1 then 1 else 0)) := by decide
  have hp := unitOrders25_principal_combination c
  have hinj : Function.Injective pG25 := cuspChoice25_spec.2.2.1
  have heq : (∑ r : Fin 5, c r • ∑ k : Fin 5,
      Finsupp.single (pG25 k) (unitOrders25 r k)) =
      ((D-(6:ℤ) • E : Divisor.degZero (K := Qbar) (F := FG)) : Divisor Qbar FG) := by
    ext P
    by_cases hP : ∃ k : Fin 5, P = pG25 k
    · obtain ⟨k, rfl⟩ := hP
      simpa [D, E, Finset.sum_apply, Finsupp.single_apply, hinj.eq_iff, eq_comm]
        using hc k
    · have hn (k : Fin 5) : pG25 k ≠ P := by
        intro h
        exact hP ⟨k,h.symm⟩
      simp [D, E, Finset.sum_apply, hn]
  rw [heq] at hp
  let q : Divisor.degZero (K := Qbar) (F := FG) →+ Pic0 Qbar FG :=
    QuotientAddGroup.mk' _
  change q D = (6:ℤ) • q E
  apply sub_eq_zero.mp
  rw [← map_zsmul, ← map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact hp

end N25.Endgame
