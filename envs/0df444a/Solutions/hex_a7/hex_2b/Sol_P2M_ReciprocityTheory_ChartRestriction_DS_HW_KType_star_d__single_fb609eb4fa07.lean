-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_DS_HW_KType_star_d__single_fb609eb4fa07
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:58:12.016057+00:00
-- url     : https://prove2.me/submissions/609ffa71-e21f-4726-9b8b-1ef19d2175aa

import Definitions.hex_19.hex_13.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_OpEqExp
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_68.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_HasDerivAtRealOfComplex
import Theorems.hex_48.hex_89.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_HW_KType_star_d__89a207fa12af
import Theorems.hex_07.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_single_eq_kp
import Theorems.hex_d1.hex_be.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_HW_single_eq_kp__f6287b255e07
import Theorems.hex_ff.hex_d1.Thm_ReciprocityTheory_ChartRestriction_DS_HW_inK_hermitian_unit
import Theorems.hex_e7.hex_29.Thm_ReciprocityTheory_ChartRestriction_DS_HW_inK_skew_hermitian_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.HW
namespace KType
theorem _root_.solution {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ)
    {a b : Fin n} (hab : ε a = ε b) :
    star (T.dτ (Matrix.single a b 1)) = T.dτ (Matrix.single b a 1) := by
  rw [single_eq_kp a b, single_eq_kp' a b, map_add, map_smul, map_add, map_smul, map_neg, star_add,
    star_smul, KType.star_dτ T (inK_hermitian_unit hab), KType.star_dτ T (inK_skew_hermitian_unit hab)]
  simp [Complex.conj_I]
end KType
end ReciprocityTheory.ChartRestriction.DS.HW
