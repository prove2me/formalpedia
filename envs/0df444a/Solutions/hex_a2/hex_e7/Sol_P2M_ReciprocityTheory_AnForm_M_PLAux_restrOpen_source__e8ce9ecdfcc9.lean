-- Prove2me | solution 1 for P2M_ReciprocityTheory_AnForm_M_PLAux_restrOpen_source__e8ce9ecdfcc9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:03:18.631298+00:00
-- url     : https://prove2.me/submissions/7c6cb4ef-5167-458c-9e26-58a324b04fdf

import Definitions.hex_d2.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MIntSumCont
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_75.hex_5d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsCompatChartRestrOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.M.PLAux
open MeasureTheory FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
omit [T2Space X] [CompactSpace X]
namespace ReciprocityTheory.AnForm.M.PLAux
theorem _root_.solution (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) {V : Set X} (hV : IsOpen V) :
    (ψ.restrOpen V hV).source = ψ.source ∩ V := by
  rfl
end ReciprocityTheory.AnForm.M.PLAux
