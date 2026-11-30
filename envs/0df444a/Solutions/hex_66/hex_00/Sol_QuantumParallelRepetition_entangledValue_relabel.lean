-- Prove2me | solution 1 for QuantumParallelRepetition.entangledValue_relabel
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-08-12T02:09:07.94809+00:00
-- url     : https://prove2.me/submissions/f230546d-365f-4857-ad2d-0b0047a1cf3b

import Definitions.hex_29.hex_66.Def_quantum_parallel_repetition_game
import Definitions.hex_59.hex_13.Def_qpr_alphabet_relabelling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Theorems.hex_86.hex_7f.Thm_QuantumParallelRepetition_Strategy_winProbability_relabel

open scoped BigOperators
open QuantumParallelRepetition

variable {X Y A B X' Y' A' B' : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B']

theorem solution
    {G : Game X Y A B} {H : Game X' Y' A' B'}
    (eX : X ≃ X') (eY : Y ≃ Y') (eA : A ≃ A') (eB : B ≃ B')
    (hw : ∀ x y, H.questionWeight (eX x) (eY y) = G.questionWeight x y)
    (hp : ∀ x y a b, H.predicate (eX x) (eY y) (eA a) (eB b) = G.predicate x y a b) :
    entangledValue H = entangledValue G := by
  have hrange : Set.range (Strategy.winProbability (G := H))
      = Set.range (Strategy.winProbability (G := G)) := by
    apply Set.eq_of_subset_of_subset
    · rintro _ ⟨S', rfl⟩
      exact ⟨S'.relabel (H := G) eX.symm eY.symm eA.symm eB.symm,
        S'.winProbability_relabel eX.symm eY.symm eA.symm eB.symm
          (fun x' y' => by simpa using (hw (eX.symm x') (eY.symm y')).symm)
          (fun x' y' a' b' => by
            simpa using (hp (eX.symm x') (eY.symm y') (eA.symm a') (eB.symm b')).symm)⟩
    · rintro _ ⟨S, rfl⟩
      exact ⟨S.relabel (H := H) eX eY eA eB, S.winProbability_relabel eX eY eA eB hw hp⟩
  unfold entangledValue
  rw [hrange]
