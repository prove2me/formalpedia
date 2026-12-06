-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P85.unitScalar_eighthRoot
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:53:20.833426+00:00
-- url     : https://prove2.me/submissions/84432b98-6d27-4e10-abaa-f9211a4714d4

import Theorems.hex_36.hex_99.Thm_QAlgorithms_Papers_Independent_Support21_P13_unit_modulus_classification
import Definitions.hex_d2.hex_ff.Def_QAlgorithms_Papers_Independent_Intakethird100_P85

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P85

open scoped Classical BigOperators

open QAlgorithms

open QAlgorithms.Papers.Independent.Gap48.P10
  (InZomega InDomega Residue bits residue residueMultiply Reducible)

open QAlgorithms.Papers.Independent.Support21.P13
  (synthesisRing integralRing coordinateValue HTLetter htWordMatrix EntriesInRing cliffordTLibrary)

local notation "omega" => QAlgorithms.gateT true true

local notation "sqrtTwo" => ((Real.sqrt 2 : ℝ) : ℂ)

/-- Remark 7, PDF p.6: unit-modulus ring scalars are exactly eighth-root powers. -/
theorem _root_.solution (z : ℂ) (ring : z ∈ synthesisRing) (unitModulus : ‖z‖ = 1) :
    ∃ m : Fin 8, z = omega ^ m.val := by
  exact (_root_.QAlgorithms.Papers.Independent.Support21.P13.unit_modulus_classification z ring).mp unitModulus

end QAlgorithms.Papers.Independent.Intakethird100.P85

end
