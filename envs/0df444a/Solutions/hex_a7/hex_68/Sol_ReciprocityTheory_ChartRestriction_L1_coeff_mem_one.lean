-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.coeff_mem_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:02:16.131347+00:00
-- url     : https://prove2.me/submissions/30256ca1-cc33-49a2-935b-1bd96afcb2b3

import Mathlib
import Definitions.hex_c4.hex_1b.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedProjA
import Definitions.hex_65.hex_03.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedProj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Formalism.L2.Th1.CM Formalism.L2.Th1.F Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
variable {E : Type} [Field E]
variable (k : Subfield E)
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution : ∀ n, PowerSeries.coeff n (1 : PowerSeries E) ∈ k := by
  intro n
  rw [PowerSeries.coeff_one]
  split_ifs
  · exact one_mem k
  · exact zero_mem k
end ReciprocityTheory.ChartRestriction.L1
