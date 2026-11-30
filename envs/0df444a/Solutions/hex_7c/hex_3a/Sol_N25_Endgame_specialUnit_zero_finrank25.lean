-- Prove2me | solution 1 for N25.Endgame.specialUnit_zero_finrank25
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T19:04:12.003025+00:00
-- url     : https://prove2.me/submissions/2c54e79c-f1bf-4db2-be14-b46b0f9834a2

import Mathlib
import Theorems.hex_ca.hex_14.Thm_N25_Endgame_SpecialUnitPoleDegrees_finrank_eq_sum_poles
import Theorems.hex_2c.hex_f0.Thm_N25_Endgame_SpecialUnitPoleDegrees_specialUnit_zero_transcendental25
import Theorems.hex_53.hex_e2.Thm_N25_Endgame_SpecialUnitPoleDegrees_special_simple_finiteDimensional25
import Theorems.hex_23.hex_5a.Thm_N25_Endgame_SpecialUnitPoleDegrees_special_zero_LSpace_finiteDimensional25
import Definitions.hex_b9.hex_a1.Def_N25_Units
import Definitions.hex_11.hex_d6.Def_N25_SelectedCusps
import Definitions.hex_5f.hex_b5.Def_N25_UnitOrders
import Theorems.hex_f0.hex_1b.Thm_N25_Endgame_xH25C_isCurveOver
import Definitions.hex_e1.hex_84.Def_N25_Endgame
import Theorems.hex_ea.hex_2c.Thm_ModularCurve_transcendental_jqModC
import Definitions.hex_8d.hex_52.Def_ModularCurve_X0ModL
import Theorems.hex_17.hex_78.Thm_ModularCurve_exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed
import Theorems.hex_79.hex_b9.Thm_ModularCurve_finiteDimensional_and_finrank_adjoin_le_of_eq_coeffMap
import Theorems.hex_e7.hex_ba.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField
import Theorems.hex_da.hex_7d.Thm_AlgebraicCurve_essFiniteType_of_transcendental_of_finiteDimensional
import Theorems.hex_f0.hex_c1.Thm_N25_Endgame_U25_orders_special_good
import Theorems.hex_51.hex_f0.Thm_AlgebraicCurve_constantsAreBase_of_deg_eq_one
import Theorems.hex_db.hex_ab.Thm_ModularCurve_deg_qInftyPlaceBar
import Theorems.hex_3b.hex_f7.Thm_ModularCurve_order_jqModC
import Theorems.hex_5d.hex_81.Thm_AlgebraicCurve_Place_transcendental_of_ord_ne_zero
import Theorems.hex_57.hex_d2.Thm_AlgebraicCurve_Divisor_degree_eq_finrank_adjoin_of_eq_max_neg_ord
import Theorems.hex_dd.hex_a9.Thm_AlgebraicCurve_IsCurveOver_finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType
import Theorems.hex_09.hex_e0.Thm_ValuationSubring_isAlgClosed_residueField

set_option autoImplicit false

noncomputable section

open AlgebraicCurve N25.Endgame

namespace N25.Endgame

open N25 SpecialUnitPoleDegrees

variable {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) (R : RedDatum25 p)

include hp

/-- The complete divisor of the first reduced unit gives exact pole degree four. -/
theorem _root_.solution :
    Module.finrank
      (IntermediateField.adjoin (κ R.A) ({U25C (κ R.A) 0} : Set (FSpecial R.A)))
      (FSpecial R.A) = 4 := by
  let : IsAlgClosed (κ R.A) := ValuationSubring.isAlgClosed_residueField R.A
  let : IsCurveOver (κ R.A) (FSpecial R.A) := xH25C_isCurveOver (κ R.A)
  let : FiniteDimensional (κ R.A) (LSpace (0 : Divisor (κ R.A) (FSpecial R.A))) :=
    special_zero_LSpace_finiteDimensional25 R
  have ht := specialUnit_zero_transcendental25 hp R
  let : FiniteDimensional
      (IntermediateField.adjoin (κ R.A) ({U25C (κ R.A) 0} : Set (FSpecial R.A)))
      (FSpecial R.A) := special_simple_finiteDimensional25 R _ ht
  have h := finrank_eq_sum_poles hp R (U25C (κ R.A) 0) ht (unitOrders25 0)
    (U25_orders_special_good p hp R 0).1 (U25_orders_special_good p hp R 0).2
  have hsum : (∑ i : Fin 5, max 0 (-unitOrders25 0 i)) = (4 : ℤ) := by
    norm_num [Fin.sum_univ_succ, unitOrders25]
  rw [hsum] at h
  exact Int.ofNat_inj.mp h

end N25.Endgame
