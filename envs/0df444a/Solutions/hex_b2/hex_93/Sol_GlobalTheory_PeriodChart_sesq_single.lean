-- Prove2me | solution 1 for GlobalTheory.PeriodChart.sesq_single
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T11:41:51.738295+00:00
-- url     : https://prove2.me/submissions/ba8ad4d1-7929-4653-b191-cde9596dfb1c

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_5b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsContraction
import Theorems.hex_8f.hex_38.Thm_GlobalTheory_PeriodChart_sesq_apply
import Theorems.hex_29.hex_8a.Thm_GlobalTheory_PeriodChart_star_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Module
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PeriodChart
variable {g : ℕ}
namespace GlobalTheory.PeriodChart
theorem _root_.solution (G : Matrix (Fin g) (Fin g) ℂ) (i j : Fin g) :
    sesq G (Pi.single i 1) (Pi.single j 1) = G i j := by
  rw [sesq_apply, hermForm, star_single]
  simp [mulVec, dotProduct, Pi.single_apply]
end GlobalTheory.PeriodChart
