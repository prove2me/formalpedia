-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.ext1Shift_kRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:49:06.196394+00:00
-- url     : https://prove2.me/submissions/1071bef3-bc16-4267-8c0e-cfa419bda553

import Definitions.hex_22.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_HighestWeightDifferencesNat
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_29.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_KTypeIntDomStatement
import Definitions.hex_c0.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_TensorActionLieRelations
import Theorems.hex_ec.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_HW_commutator_shift_scalar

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
theorem _root_.solution {F : Fin n → Fin n → Module.End ℂ V} (hF : Formalism.REAL.KRel ε F) {t : Fin n → ℝ}
    (ht : ∀ a b, ε a = ε b → t a = t b) : Formalism.REAL.KRel ε (endomorphismFamilyShift F t) := by
  intro a b c d hab hcd
  have h := hF a b c d hab hcd
  simp only [endomorphismFamilyShift]
  rw [commutator_shift_scalar, h]
  by_cases hbc : b = c
  · subst hbc
    by_cases hda : d = a
    · subst hda
      simp [ht _ _ hab]
    · simp [hda, Ne.symm hda]
  · by_cases hda : d = a
    · simp [hbc, Ne.symm hbc, hda]
    · simp [hbc, hda]
end ReciprocityTheory.ChartRestriction.DS.HW
