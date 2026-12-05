-- Prove2me | solution 1 for P07EffectiveEightRankFortySix
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T16:31:30.332583+00:00
-- url     : https://prove2.me/submissions/963e4779-4064-4b7b-bb6c-c93e702018fb

import Theorems.hex_b9.hex_2e.Thm_P07RankFortySixWitnessLowerBound
import Theorems.hex_7e.hex_cd.Thm_P07RankFortySixWitnessUpperBound
import Theorems.hex_b1.hex_50.Thm_P07RankFortySixWitnessCoefficients
set_option autoImplicit false

theorem solution :
    (∀ i j : Fin 256, P07MaxWitness.M i j =
      (if Nat.land j.val 15 = 0 ∧ Nat.lor j.val 15 = i.val then 1 else 0) +
      (if Nat.land j.val 108 = 0 ∧ Nat.lor j.val 108 = i.val then 1 else 0) +
      (if Nat.land j.val 114 = 0 ∧ Nat.lor j.val 114 = i.val then 1 else 0) +
      (if Nat.land j.val 149 = 0 ∧ Nat.lor j.val 149 = i.val then 1 else 0) +
      (if Nat.land j.val 154 = 0 ∧ Nat.lor j.val 154 = i.val then 1 else 0) +
      (if Nat.land j.val 198 = 0 ∧ Nat.lor j.val 198 = i.val then 1 else 0) +
      (if Nat.land j.val 212 = 0 ∧ Nat.lor j.val 212 = i.val then 1 else 0) +
      (if Nat.land j.val 225 = 0 ∧ Nat.lor j.val 225 = i.val then 1 else 0) +
      (if Nat.land j.val 240 = 0 ∧ Nat.lor j.val 240 = i.val then 1 else 0)) ∧
  P07MaxWitness.M.rank = 46 ∧
  Module.finrank (ZMod 2) (LinearMap.range P07Witnesses46.witness46ContractionLinear) = 8 := by
  exact ⟨P07RankFortySixWitnessCoefficients.1,
    le_antisymm P07RankFortySixWitnessUpperBound P07RankFortySixWitnessLowerBound,
    P07RankFortySixWitnessCoefficients.2⟩

#print axioms solution
