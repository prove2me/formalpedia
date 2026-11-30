-- Prove2me | solution 1 for PositivityTheory.RgHe.Dec.half_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:08:56.68855+00:00
-- url     : https://prove2.me/submissions/3bb15447-dee7-462f-b98e-fc2f135329a9

import Definitions.hex_62.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDecAlt
import Definitions.hex_88.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_OccurrenceOfWalk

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
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Dec
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition
variable {n : ℕ}
namespace PositivityTheory.RgHe.Dec
theorem _root_.solution {x : ℝ} (h : ∃ z : ℤ, x = z + 1 / 2) (hx : 0 < x) : 1 / 2 ≤ x := by
  obtain ⟨z, rfl⟩ := h
  have h1 : ((-1 : ℤ) : ℝ) < z := by
    push_cast
    linarith
  have hz : (-1 : ℤ) < z := by exact_mod_cast h1
  have hz0 : (0 : ℤ) ≤ z := by omega
  have h2 : (0 : ℝ) ≤ z := by exact_mod_cast hz0
  linarith
end PositivityTheory.RgHe.Dec
