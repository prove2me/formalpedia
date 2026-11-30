-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SmulConstantLinearity.dLR_smul_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:50:15.763117+00:00
-- url     : https://prove2.me/submissions/15b7dbe3-4aec-4b41-8081-23fdda0fe073

import Definitions.hex_c4.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StCut1p
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_69.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_DerivSmulConstAll
import Theorems.hex_84.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmulConstantLinearity_ldV_smul_const
import Theorems.hex_62.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmulConstantLinearity_rw_smul_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Mult1.SmulConstantLinearity
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SmulConstantLinearity
theorem _root_.solution (u v : List (Mat k r)) (φ : Mat k r → ℂ) (T : E) :
    dLR u v (fun g => φ g • T) = fun g => dLR u v φ g • T := by
  induction u with
  | nil => exact rw_smul_const v φ T
  | cons X u ih =>
    show LdV X (dLR u v (fun g => φ g • T)) = fun g => LdV X (dLR u v φ) g • T
    rw [ih, ldV_smul_const]
end ReciprocityTheory.ChartRestriction.DS.Mult1.SmulConstantLinearity
