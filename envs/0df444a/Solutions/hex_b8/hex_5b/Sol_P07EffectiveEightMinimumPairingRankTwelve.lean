-- Prove2me | solution 1 for P07EffectiveEightMinimumPairingRankTwelve
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T18:06:27.811065+00:00
-- url     : https://prove2.me/submissions/392d40c9-d4ee-465d-859d-1e05c9654808

import Theorems.hex_a1.hex_ef.Thm_P07EffectiveEightPairingRankAtLeastTwelve
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace P07PairingSharp
open P07FourForm

abbrev F2 := ZMod 2
abbrev Support := Finset (Fin 8)

def witness (s : Support) : F2 :=
  if s = {0,1,2,3} ∨ s = {0,1,2,4} ∨ s = {3,5,6,7} then 1 else 0

def pivots : Fin 12 → Pair :=
  ![⟨{0,1},by decide⟩, ⟨{0,2},by decide⟩, ⟨{0,3},by decide⟩,
    ⟨{1,2},by decide⟩, ⟨{1,3},by decide⟩, ⟨{2,3},by decide⟩,
    ⟨{3,5},by decide⟩, ⟨{3,6},by decide⟩, ⟨{3,7},by decide⟩,
    ⟨{5,6},by decide⟩, ⟨{5,7},by decide⟩, ⟨{6,7},by decide⟩]

def coordinates : Fin 8 → Cubic :=
  ![⟨{1,2,3}, by decide⟩, ⟨{0,2,3}, by decide⟩,
    ⟨{0,1,3}, by decide⟩, ⟨{5,6,7}, by decide⟩,
    ⟨{0,1,2}, by decide⟩, ⟨{3,6,7}, by decide⟩,
    ⟨{3,5,7}, by decide⟩, ⟨{3,5,6}, by decide⟩]

def coefficientMatrix : Matrix (Fin 8) (Fin 8) F2 :=
  fun i j => if j ∈ (coordinates i).1 then 0 else witness (insert j (coordinates i).1)

theorem witness_effective :
    Module.finrank F2 (LinearMap.range (contractionLinear witness)) = 8 := by
  classical
  have hmatrix : coefficientMatrix * coefficientMatrix = 1 := by decide
  have hinj : Function.Injective (contractionLinear witness) := by
    intro x y h
    have heq : Matrix.mulVec coefficientMatrix x = Matrix.mulVec coefficientMatrix y := by
      funext i
      have hc (v : Fin 8 → F2) : (Matrix.mulVec coefficientMatrix v) i =
          contractionLinear witness v (coordinates i) := by
        simp [Matrix.mulVec, dotProduct, coefficientMatrix, contractionLinear, ite_mul]
      rw [hc, hc, h]
    have hs := congrArg (fun v => Matrix.mulVec coefficientMatrix v) heq
    simpa only [Matrix.mulVec_mulVec, hmatrix, Matrix.one_mulVec] using hs
  rw [LinearMap.finrank_range_of_inj hinj]
  simp

theorem witness_rank_le_twelve : (pairing witness).rank ≤ 12 := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcols : ∀ j : Pair, (pairing witness).col j = 0 ∨
      ∃ i : Fin 12, (pairing witness).col j = (pairing witness).col (pivots i) := by decide
  let gen : Fin 12 → (Pair → F2) := fun i => (pairing witness).col (pivots i)
  let S := Submodule.span F2 (Set.range gen)
  have hspan (j : Pair) : (pairing witness).col j ∈ S := by
    rcases hcols j with hzero | ⟨i, hi⟩
    · rw [hzero]; exact Submodule.zero_mem S
    · rw [hi]; exact Submodule.subset_span ⟨i, rfl⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  calc
    _ ≤ Module.finrank F2 S := by
      refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
      rintro _ ⟨j, rfl⟩
      exact hspan j
    _ ≤ Fintype.card (Fin 12) := by
      simpa only [S, Set.finrank] using (finrank_range_le_card (R := F2) gen)
    _ = 12 := by simp

end P07PairingSharp

theorem solution :
    (∀ g : Finset (Fin 8) → ZMod 2,
      Module.finrank (ZMod 2) (LinearMap.range (P07FourForm.contractionLinear g)) = 8 →
      12 ≤ (P07FourForm.pairing g).rank) ∧
    (∃ g : Finset (Fin 8) → ZMod 2,
      Module.finrank (ZMod 2) (LinearMap.range (P07FourForm.contractionLinear g)) = 8 ∧
      (P07FourForm.pairing g).rank = 12) := by
  refine ⟨P07EffectiveEightPairingRankAtLeastTwelve, ?_⟩
  refine ⟨P07PairingSharp.witness, P07PairingSharp.witness_effective, ?_⟩
  exact le_antisymm P07PairingSharp.witness_rank_le_twelve
    (P07EffectiveEightPairingRankAtLeastTwelve P07PairingSharp.witness P07PairingSharp.witness_effective)

#print axioms solution
