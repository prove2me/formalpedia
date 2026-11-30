-- Prove2me | solution 1 for Nikodym.LowerBound.pointIdeal_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:12:31.457948+00:00
-- url     : https://prove2.me/submissions/a1224a05-0dff-4c8d-a5e2-f92d9e91d74c

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (x : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution :
    pointIdeal x = Ideal.span (Set.range fun i ↦ (X i - C (x i) : MvPolynomial (Fin d) K)) := by
  rw [pointIdeal_eq_map, idealOfVars, Ideal.map_span, ← Set.range_comp]
  congr 2
  funext i
  simp
end Nikodym.LowerBound
