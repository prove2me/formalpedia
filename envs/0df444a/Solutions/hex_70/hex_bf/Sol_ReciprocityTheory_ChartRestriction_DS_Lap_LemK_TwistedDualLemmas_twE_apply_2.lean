-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas.twE_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:09:11.327489+00:00
-- url     : https://prove2.me/submissions/be3de4a5-89c0-4a97-953e-5356d899dda5

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_d4.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CompRevRev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.LemK
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M]
theorem solution (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (a b : Fin n) (v : M) :
    twE ε E a b v = (-(sg ε (Fin.rev a) * sg ε (Fin.rev b))) • E (Fin.rev b) (Fin.rev a) v := by 
  rfl
