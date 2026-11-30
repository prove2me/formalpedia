-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.UpperTriangularMatrices.volume_triCo_isAddHaar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:50:16.137136+00:00
-- url     : https://prove2.me/submissions/5312400d-f504-4124-8d22-887a6b4bd75b

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_28.hex_05.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriHaarA
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.UpperTriangularMatrices
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.UpperTriangularMatrices
theorem _root_.solution : (volume : Measure (TriCo N)).IsAddHaarMeasure := by
  have : (volume : Measure ({ab : Fin N × Fin N // ab.1 < ab.2} → ℂ)).IsAddHaarMeasure :=
    MeasureTheory.Measure.pi.isAddHaarMeasure _
  exact Measure.prod.instIsAddHaarMeasure _ _
end ReciprocityTheory.ChartRestriction.DS.UpperTriangularMatrices
