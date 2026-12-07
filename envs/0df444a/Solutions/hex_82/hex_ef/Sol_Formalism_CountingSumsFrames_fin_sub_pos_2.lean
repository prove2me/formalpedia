-- Prove2me | solution 2 for Formalism.CountingSumsFrames.fin_sub_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:15:35.716737+00:00
-- url     : https://prove2.me/submissions/e8e9a825-2090-42fe-9c29-6c9c32c0e271

import Definitions.hex_a1.hex_e9.Def_Formalism_PolynomialDimension_DigitClassSize
import Definitions.hex_b4.hex_f6.Def_Formalism_PolynomialDimension_MultinomialDepth_WeylDimPosOfAntitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Finset
open Formalism Formalism.CountingSumsFrames
theorem solution (m : ℕ) (j : Fin m) : 0 < (m : ℝ) - ((j : ℕ) : ℝ) := by 
  first | positivity | (intros; positivity) | simp | simp_all | omega | linarith
