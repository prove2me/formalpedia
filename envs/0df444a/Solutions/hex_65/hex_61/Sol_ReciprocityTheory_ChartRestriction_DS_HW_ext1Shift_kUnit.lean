-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.ext1Shift_kUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:32:59.402168+00:00
-- url     : https://prove2.me/submissions/1427771c-8f71-4a8f-acd1-8565129d326b

import Definitions.hex_22.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_HighestWeightDifferencesNat
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_29.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_KTypeIntDomStatement
import Definitions.hex_c0.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_TensorActionLieRelations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {F : Fin n → Fin n → Module.End ℂ V} (hF : Formalism.REAL.KUnit ε F) (t : Fin n → ℝ) :
    Formalism.REAL.KUnit ε (endomorphismFamilyShift F t) := by
  intro a b hab x y
  by_cases h : a = b
  · subst h
    simp [endomorphismFamilyShift, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hF a a hab x y]
  · simp [endomorphismFamilyShift, h, Ne.symm h, inner_add_left, inner_add_right, hF a b hab x y]
end ReciprocityTheory.ChartRestriction.DS.HW
