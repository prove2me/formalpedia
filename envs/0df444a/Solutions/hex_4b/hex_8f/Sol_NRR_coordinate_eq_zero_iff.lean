-- Prove2me | solution 1 for NRR.coordinate_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:07:04.201206+00:00
-- url     : https://prove2.me/submissions/126dbf8e-6268-4ba1-93d6-d6d48ee50a6a

import Definitions.hex_34.hex_d1.Def_NRR_PrimeModel_ZeroSumAlgebra
import Definitions.hex_13.hex_aa.Def_NRR_PrimeModel_CoordinateDecomposition

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
variable {n : ℕ}
namespace NRR
theorem _root_.solution (hn : 0 < n) (v : Fin n → ℝ) :
    v = 0 ↔ coordinateDeviation hn v = 0 ∧ coordinateMean hn v = 0 := by
  constructor
  · rintro rfl
    exact ⟨map_zero (coordinateDeviation hn), map_zero (coordinateMean hn)⟩
  · rintro ⟨hdev, hmean⟩
    apply (coordinateDecomposition hn).injective
    change (coordinateDeviation hn v, coordinateMean hn v) =
      (coordinateDeviation hn 0, coordinateMean hn 0)
    rw [hdev, hmean, map_zero, map_zero]
end NRR
