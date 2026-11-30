-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.DegI.minpq_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:21:19.828843+00:00
-- url     : https://prove2.me/submissions/7fab1646-3f0c-4ab1-b9ba-2fee9196a280

import Definitions.hex_9e.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MemLpFrobCoef
import Definitions.hex_d2.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_DegIUp
import Theorems.hex_ad.hex_ec.Thm_Formalism_MainNotions_epsilon_signature_eq
import Theorems.hex_90.hex_ec.Thm_Formalism_MainNotions_negative_count_of_sign_pattern
import Theorems.hex_6a.hex_ed.Thm_Formalism_MainNotions_positive_count_of_sign_pattern


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.DegI
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.MainNotions.BridgeLemma₂ Formalism.MainNotions.PlaceDegreeData MeasureTheory
open scoped InnerProductSpace ENNReal
namespace Formalism.MainNotions.S.Pv.DegI
theorem _root_.solution (D : D7) : 1 ≤ min (pOf (epsSH D.R)) (qOf (epsSH D.R)) := by
  have hk1 : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have hq : min (PlaceDegreeData.pOf (epsSH D.R)) (PlaceDegreeData.qOf (epsSH D.R)) = D.R.rS + 1 := by
    rw [← epsilon_signature_eq D, negative_count_of_sign_pattern _ _ hk1]
    exact min_eq_right (positive_count_of_sign_pattern _ _ hk1)
  rw [hq]; omega
end Formalism.MainNotions.S.Pv.DegI
