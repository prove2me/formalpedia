-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.numeric_product_inequality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:36:46.293641+00:00
-- url     : https://prove2.me/submissions/a376840e-56fc-4da7-9920-bbd101583db5

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_f3.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_NumericProductInequality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (A B u : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hu1 : u ≤ 1) (hu : 1 - B ≤ u) :
    1 - A - B ≤ (1 - A) * u := by
  rcases le_or_gt A 1 with h | h
  · have h1 : (1 - A) * (1 - B) ≤ (1 - A) * u := mul_le_mul_of_nonneg_left hu (by linarith)
    have h2 := mul_nonneg hA hB
    linarith
  · have h1 : (A - 1) * u ≤ (A - 1) * 1 := mul_le_mul_of_nonneg_left hu1 (by linarith)
    linarith
end Formalism.MainNotions.Pf14
