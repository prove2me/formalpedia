-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction.cminor_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:40:42.059487+00:00
-- url     : https://prove2.me/submissions/f8709d00-b5de-4a5c-ba50-ff79b24d0aa7

import Definitions.hex_4b.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_HaarRightStatement
import Definitions.hex_be.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_HasDerivAtExp
import Definitions.hex_31.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TMapSpec
import Definitions.hex_17.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_IntOfBound
import Definitions.hex_33.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalPA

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction
variable {M : Type*} [AddCommGroup M] [Module ℂ M]
namespace ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction
theorem _root_.solution {n p p' : ℕ} (E : Fin n → Fin n → Module.End ℂ M) (h : p = p')
    (R C : Fin p' → Fin n) (x : ℂ) :
    Capelli.cminor E (R ∘ Fin.cast h) (C ∘ Fin.cast h) x = Capelli.cminor E R C x := by
  subst h
  rfl
end ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction
