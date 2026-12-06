-- Prove2me | solution 1 for P07FinsetEffectiveEightRankFortyFour
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T19:30:23.818874+00:00
-- url     : https://prove2.me/submissions/7d21e2a3-e54c-4a38-8cb1-86d47bb12a66

import Theorems.hex_eb.hex_14.Thm_P07EffectiveEightQuarticMultiplicationRankFormula
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace P07FinsetWitness44
open P07FourForm
abbrev F2 := ZMod 2
abbrev Support := Finset (Fin 8)

def witness (s : Support) : F2 :=
  if s = {0,2,3,5} ∨ s = {1,2,3,6} ∨ s = {0,1,4,6} ∨ s = {2,4,5,6} ∨ s = {1,3,4,7} ∨ s = {0,4,5,7} ∨ s = {1,5,6,7} then 1 else 0

def pivots : Fin 26 → Pair := ![⟨{4,6}, by decide⟩, ⟨{3,5}, by decide⟩, ⟨{2,5}, by decide⟩, ⟨{1,4}, by decide⟩, ⟨{4,5}, by decide⟩, ⟨{3,6}, by decide⟩, ⟨{0,6}, by decide⟩, ⟨{6,7}, by decide⟩, ⟨{5,6}, by decide⟩, ⟨{3,4}, by decide⟩, ⟨{0,3}, by decide⟩, ⟨{1,3}, by decide⟩, ⟨{1,7}, by decide⟩, ⟨{0,2}, by decide⟩, ⟨{1,2}, by decide⟩, ⟨{0,1}, by decide⟩, ⟨{0,5}, by decide⟩, ⟨{1,6}, by decide⟩, ⟨{5,7}, by decide⟩, ⟨{2,4}, by decide⟩, ⟨{0,4}, by decide⟩, ⟨{2,3}, by decide⟩, ⟨{4,7}, by decide⟩, ⟨{2,6}, by decide⟩, ⟨{0,7}, by decide⟩, ⟨{1,5}, by decide⟩]
def rows : Fin 26 → Pair := ![⟨{0,1}, by decide⟩, ⟨{0,2}, by decide⟩, ⟨{0,3}, by decide⟩, ⟨{0,6}, by decide⟩, ⟨{0,7}, by decide⟩, ⟨{1,2}, by decide⟩, ⟨{1,4}, by decide⟩, ⟨{1,5}, by decide⟩, ⟨{2,4}, by decide⟩, ⟨{1,7}, by decide⟩, ⟨{2,5}, by decide⟩, ⟨{2,6}, by decide⟩, ⟨{3,4}, by decide⟩, ⟨{3,5}, by decide⟩, ⟨{3,6}, by decide⟩, ⟨{4,6}, by decide⟩, ⟨{4,7}, by decide⟩, ⟨{2,3}, by decide⟩, ⟨{0,4}, by decide⟩, ⟨{5,6}, by decide⟩, ⟨{5,7}, by decide⟩, ⟨{1,6}, by decide⟩, ⟨{0,5}, by decide⟩, ⟨{1,3}, by decide⟩, ⟨{4,5}, by decide⟩, ⟨{6,7}, by decide⟩]
def coordinates : Fin 8 → Cubic := ![⟨{1,4,6}, by decide⟩, ⟨{0,4,6}, by decide⟩, ⟨{0,3,5}, by decide⟩, ⟨{0,2,5}, by decide⟩, ⟨{0,1,6}, by decide⟩, ⟨{0,2,3}, by decide⟩, ⟨{0,1,4}, by decide⟩, ⟨{0,4,5}, by decide⟩]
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

theorem witness_pairing_rank : (pairing witness).rank = 26 := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N := (pairing witness).submatrix rows pivots
  have htri : N.IsLowerTriangular := by decide
  have hdiag : ∀ i, N.diag i ≠ 0 := by decide
  have hdet : N.det ≠ 0 := by
    simpa [Matrix.det_of_isLowerTriangular N htri, Finset.prod_ne_zero_iff] using hdiag
  have hrank : N.rank = 26 := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hlo : 26 ≤ (pairing witness).rank := by
    have h := Matrix.rank_submatrix_le (pairing witness) rows pivots
    change N.rank ≤ (pairing witness).rank at h
    rwa [hrank] at h
  have hzero : (pairing witness).col (⟨{2,7}, by decide⟩ : Pair) = 0 := by decide
  have hduplicate : (pairing witness).col (⟨{3,7}, by decide⟩ : Pair) =
      (pairing witness).col (pivots 6) := by decide
  have hcover : ∀ j : Pair, j = (⟨{2,7}, by decide⟩ : Pair) ∨
      j = (⟨{3,7}, by decide⟩ : Pair) ∨ ∃ i : Fin 26, pivots i = j := by decide
  let gen : Fin 26 → (Pair → F2) := fun i => (pairing witness).col (pivots i)
  let S := Submodule.span F2 (Set.range gen)
  have hspan (j : Pair) : (pairing witness).col j ∈ S := by
    rcases hcover j with rfl | rfl | ⟨i, hi⟩
    · rw [hzero]; exact Submodule.zero_mem S
    · rw [hduplicate]; exact Submodule.subset_span ⟨6, rfl⟩
    · rw [← hi]; exact Submodule.subset_span ⟨i, rfl⟩
  have hhi : (pairing witness).rank ≤ 26 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    calc
      _ ≤ Module.finrank F2 S := by
        refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
        rintro _ ⟨j, rfl⟩
        exact hspan j
      _ ≤ 26 := by
        simpa only [S, Set.finrank, Fintype.card_fin] using
          (finrank_range_le_card (R := F2) gen)
  exact le_antisymm hhi hlo

end P07FinsetWitness44

theorem solution : ∃ f : Finset (Fin 8) → ZMod 2,
    Module.finrank (ZMod 2)
      (LinearMap.range (P07FourForm.contractionLinear (fun s => f (Finset.univ \ s)))) = 8 ∧
    (P07GlobalUpper.multiplication f).rank = 44 := by
  let g := P07FinsetWitness44.witness
  let f : Finset (Fin 8) → ZMod 2 := fun s => g (Finset.univ \ s)
  have hdual : (fun s => f (Finset.univ \ s)) = g := by
    funext s
    simp [f]
  have heff : Module.finrank (ZMod 2)
      (LinearMap.range (P07FourForm.contractionLinear (fun s => f (Finset.univ \ s)))) = 8 := by
    rw [hdual]
    exact P07FinsetWitness44.witness_effective
  refine ⟨f, heff, ?_⟩
  rw [P07EffectiveEightQuarticMultiplicationRankFormula f heff, hdual]
  rw [P07FinsetWitness44.witness_pairing_rank]

#print axioms solution
