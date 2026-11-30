-- Prove2me | solution 1 for N25.Endgame.unitLaurentField25C_eq_modularField_of_extension
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:59:01.576699+00:00
-- url     : https://prove2.me/submissions/f32e3287-eb45-46c2-9bd9-fbd84e7f94f4

import Mathlib
import Theorems.hex_7e.hex_b2.Thm_N25_unitLaurentField25C_le_modularField
import Theorems.hex_c1.hex_0c.Thm_N25_unitLaurentField25C_adjoin_coeffMap
import Definitions.hex_2e.hex_46.Def_N25_UnitLaurentField
import Definitions.hex_85.hex_90.Def_N25_CoefficientMap
import Theorems.hex_61.hex_46.Thm_ModularCurve_qExpFunctionFieldC_eq_adjoin_image_coeffMap_qExpFunctionFieldC
import Definitions.hex_b9.hex_a1.Def_N25_Units
import Definitions.hex_11.hex_d6.Def_N25_SelectedCusps
import Definitions.hex_5f.hex_b5.Def_N25_UnitOrders
import Definitions.hex_e1.hex_84.Def_N25_Endgame
import Theorems.hex_ea.hex_2c.Thm_ModularCurve_transcendental_jqModC
import Definitions.hex_8d.hex_52.Def_ModularCurve_X0ModL
import Theorems.hex_17.hex_78.Thm_ModularCurve_exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed
import Theorems.hex_79.hex_b9.Thm_ModularCurve_finiteDimensional_and_finrank_adjoin_le_of_eq_coeffMap
import Theorems.hex_e7.hex_ba.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField
import Theorems.hex_da.hex_7d.Thm_AlgebraicCurve_essFiniteType_of_transcendental_of_finiteDimensional
import Theorems.hex_51.hex_f0.Thm_AlgebraicCurve_constantsAreBase_of_deg_eq_one
import Theorems.hex_db.hex_ab.Thm_ModularCurve_deg_qInftyPlaceBar
import Theorems.hex_3b.hex_f7.Thm_ModularCurve_order_jqModC
import Theorems.hex_5d.hex_81.Thm_AlgebraicCurve_Place_transcendental_of_ord_ne_zero
import Theorems.hex_57.hex_d2.Thm_AlgebraicCurve_Divisor_degree_eq_finrank_adjoin_of_eq_max_neg_ord
import Theorems.hex_dd.hex_a9.Thm_AlgebraicCurve_IsCurveOver_finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType
import Theorems.hex_bb.hex_f5.Thm_ValuationSubring_exists_isFrobeniusAt_rat
import Theorems.hex_05.hex_11.Thm_ValuationSubring_charP_residueField_of_liesOverPrime
import Theorems.hex_8d.hex_42.Thm_ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
import Definitions.hex_9f.hex_2a.Def_N25_UnitSeries
import Theorems.hex_3d.hex_22.Thm_ModularCurve_relfinrank_adjoin_image_coeffMap_eq_relfinrank_of_le
import Theorems.hex_e5.hex_5d.Thm_N25_Endgame_unitLaurentField25C_relfinrank_pos

/-! Descent to the prime field and coefficient extension of generation by the modular units. -/
noncomputable section

namespace N25.Endgame

open N25 AlgebraicCurve

/-- Equality after coefficient extension descends because relative degree is preserved. -/
theorem _root_.solution
    (k K : Type*) [Field k] [PerfectField k] [Field K] [Algebra k K]
    (h : unitLaurentField25C K = ModularCurve.qExpFunctionFieldC K Γ25) :
    unitLaurentField25C k = ModularCurve.qExpFunctionFieldC k Γ25 := by
  have hdegree := ModularCurve.relfinrank_adjoin_image_coeffMap_eq_relfinrank_of_le
    k K (unitLaurentField25C k) (ModularCurve.qExpFunctionFieldC k Γ25)
    (unitLaurentField25C_le_modularField k) (unitLaurentField25C_relfinrank_pos k)
  rw [unitLaurentField25C_adjoin_coeffMap,
    ← ModularCurve.qExpFunctionFieldC_eq_adjoin_image_coeffMap_qExpFunctionFieldC k K,
    h] at hdegree
  have hone : IntermediateField.relfinrank (unitLaurentField25C k)
      (ModularCurve.qExpFunctionFieldC k Γ25) = 1 := by
    simpa using hdegree.symm
  exact le_antisymm (unitLaurentField25C_le_modularField k)
    (IntermediateField.relfinrank_eq_one_iff.mp hone)

end N25.Endgame
