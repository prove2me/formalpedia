-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.ext1Shift_kHighest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:32:58.577483+00:00
-- url     : https://prove2.me/submissions/635b7fd0-eaa9-4875-8aae-7e149f5e1fa0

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
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution {F : Fin n → Fin n → Module.End ℂ V} {t μ : Fin n → ℝ} {p : V}
    (hp : Formalism.REAL.KHighest ε F μ p) : Formalism.REAL.KHighest ε (endomorphismFamilyShift F t) (μ + t) p := by
  refine ⟨fun a => ?_, fun a b hab he => ?_⟩
  · simp [endomorphismFamilyShift, hp.1 a, add_smul]
  · simp [endomorphismFamilyShift, ne_of_lt hab, hp.2 a b hab he]
end ReciprocityTheory.ChartRestriction.DS.HW
