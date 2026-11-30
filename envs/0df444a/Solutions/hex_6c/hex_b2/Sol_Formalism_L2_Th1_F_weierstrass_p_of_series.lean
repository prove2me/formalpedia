-- Prove2me | solution 1 for Formalism.L2.Th1.F.weierstrass_p_of_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T22:34:59.507806+00:00
-- url     : https://prove2.me/submissions/03576591-4099-45ca-b414-701d5691ce41

import Definitions.hex_e4.hex_77.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinS2LimitFormula
import Definitions.hex_62.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_Taylor
import Definitions.hex_6b.hex_18.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_TaylorWp
import Definitions.hex_79.hex_0c.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_WeierstrassNumeratorDenominator
import Theorems.hex_8f.hex_0d.Thm_Formalism_L2_Th1_F_POf_cW_one
import Theorems.hex_41.hex_5d.Thm_Formalism_L2_Th1_F_POf_coeff_pOf
import Theorems.hex_d1.hex_40.Thm_Formalism_L2_Th1_F_POf_defect_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.Th1.CM (cW wpNum wpDen)
open PowerSeries
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
open POf
namespace Formalism.L2.Th1.F
theorem _root_.solution : POfIsWp := by
  intro K _ _ g2 g3
  refine ⟨?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_pOf]; simp [cW_one]
  · intro n hn
    rw [coeff_pOf, if_neg (Nat.not_even_iff_odd.mpr hn)]
  · have h := defect_eq_zero g2 g3
    unfold defect at h
    unfold Formalism.L2.Th1.B.dz
    linear_combination h
end Formalism.L2.Th1.F
