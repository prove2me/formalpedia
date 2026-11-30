-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.balanced_generator
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:51:25.84328+00:00
-- url     : https://prove2.me/submissions/ed075967-6b15-4041-8b56-e8a02942a216

import Definitions.hex_91.hex_43.Def_RamanujanLiftTower136_Tower_Computation
import Theorems.hex_69.hex_68.Thm_RamanujanLiftTower136_Tower_balanced_generator_arithmetic
import Theorems.hex_9b.hex_81.Thm_RamanujanLiftTower136_Tower_balanced_generator_algorithm

open RamanujanLiftTower136.Tower in
theorem solution :
  balancedAlgorithm ∧ ∀ p : ℕ, admissible p →
    totallyPositive (primeGenerator p) ∧
    principalIdeal (primeGenerator p) = idealAsModule (P p) ∧
    (∀ y ∈ ({tauPlus (primeGenerator p), tauMinus (primeGenerator p)} : Set ℝ),
      (4 + Real.sqrt 17)⁻¹ * Real.sqrt p ≤ y ∧ y ≤ (4 + Real.sqrt 17) * Real.sqrt p) ∧
    generatorTest p (smallerRoot p) (balancedCoordinates p (smallerRoot p)) :=
  ⟨balanced_generator_algorithm, balanced_generator_arithmetic⟩
