-- Prove2me | solution 1 for CityPuzzle.qprg_puzzle
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:01:32.424091+00:00
-- url     : https://prove2.me/submissions/3f8802ce-3393-475c-bf7c-9c1470796626

import Mathlib
import Definitions.hex_a8.hex_ab.Def_CityPuzzle

open scoped BigOperators

set_option linter.unusedVariables false

namespace CityPuzzleSol2
open CityPuzzle

set_option linter.unusedSectionVars false

variable {K Y : Type} [Fintype K] [Fintype Y]

lemma out_le (G : QPRG K Y) (hG : ∀ k, IsDist (G.out k)) (k : K) (y : Y) : G.out k y ≤ 1 := by
  rw [← (hG k).2]
  exact Finset.single_le_sum (fun i _ => (hG k).1 i) (Finset.mem_univ y)

lemma valid [Nonempty K] (G : QPRG K Y) (hG : ∀ k, IsDist (G.out k)) :
    (puzzleOfPRG G).IsValid := by
  refine ⟨⟨fun p => mul_nonneg (by positivity) ((hG _).1 _), ?_⟩,
    fun k s => ⟨(hG _).1 _, out_le G hG _ _⟩⟩
  simp only [puzzleOfPRG, Fintype.sum_prod_type, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [(hG _).2, Finset.card_univ]

lemma corr [Nonempty K] (G : QPRG K Y) (hG : ∀ k, IsDist (G.out k)) (ε : ℝ) (hε1 : ε ≤ 1)
    (hpd : ∀ k, ∃ y, 1 - ε ≤ G.out k y) : (1 - ε) ^ 2 ≤ (puzzleOfPRG G).correctness := by
  have hk : ∀ k, (1 - ε) ^ 2 ≤ ∑ y, G.out k y * G.out k y := by
    intro k
    obtain ⟨y, hy⟩ := hpd k
    calc (1 - ε) ^ 2 ≤ G.out k y * G.out k y := by nlinarith
      _ ≤ _ := Finset.single_le_sum (f := fun y => G.out k y * G.out k y)
          (fun i _ => mul_self_nonneg _) (Finset.mem_univ y)
  simp only [Puzzle.correctness, puzzleOfPRG, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  have hc : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  calc (1 - ε) ^ 2 = ∑ _k : K, ((Fintype.card K : ℝ))⁻¹ * (1 - ε) ^ 2 := by
        simp [Finset.card_univ]
    _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hk k) (by positivity)

lemma dist_prob (G : QPRG K Y) (hG : ∀ k, IsDist (G.out k)) (A : Y → K → ℝ) (hA : IsKernel A) :
    IsProbFn (prgDist G A) := by
  intro y
  refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg ((hA y).1 k) ((hG k).1 y), ?_⟩
  calc prgDist G A y ≤ ∑ k', A y k' * 1 := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (out_le G hG k y) ((hA y).1 k)
    _ = 1 := by simp [(hA y).2]

lemma adv [Nonempty K] (G : QPRG K Y) (hG : ∀ k, IsDist (G.out k)) (A : Y → K → ℝ)
    (hA : IsKernel A) : puzAdv (puzzleOfPRG G) A ≤
        prgAdv G (prgDist G A) + (Fintype.card K : ℝ) / Fintype.card Y := by
  have hreal : puzAdv (puzzleOfPRG G) A = avg (fun k => ∑ y, G.out k y * prgDist G A y) := by
    simp only [puzAdv, puzzleOfPRG, avg, prgDist, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hideal : avg (prgDist G A) ≤ (Fintype.card K : ℝ) / Fintype.card Y := by
    unfold avg prgDist
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ y, ∑ k', A y k' * G.out k' y ≤ ∑ y, ∑ k', G.out k' y :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun k _ => by
            have h1 : A y k ≤ 1 := by
              rw [← (hA y).2]
              exact Finset.single_le_sum (fun i _ => (hA y).1 i) (Finset.mem_univ k)
            nlinarith [(hG k).1 y]
      _ = Fintype.card K := by rw [Finset.sum_comm]; simp [(hG _).2, Finset.card_univ]
  rw [hreal]
  unfold prgAdv
  have := le_abs_self (avg (fun k => ∑ y, G.out k y * prgDist G A y) - avg (prgDist G A))
  linarith

end CityPuzzleSol2

open CityPuzzle in
theorem solution {K Y : Type} [Fintype K] [Fintype Y] [Nonempty K] (G : QPRG K Y)
    (hG : ∀ k, IsDist (G.out k)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hpd : ∀ k, ∃ y, 1 - ε ≤ G.out k y) (A : Y → K → ℝ) (hA : IsKernel A) :
    (puzzleOfPRG G).IsValid ∧ (1 - ε) ^ 2 ≤ (puzzleOfPRG G).correctness ∧
      IsProbFn (prgDist G A) ∧
      puzAdv (puzzleOfPRG G) A ≤
        prgAdv G (prgDist G A) + (Fintype.card K : ℝ) / Fintype.card Y :=
  ⟨CityPuzzleSol2.valid G hG, CityPuzzleSol2.corr G hG ε hε1 hpd,
    CityPuzzleSol2.dist_prob G hG A hA, CityPuzzleSol2.adv G hG A hA⟩

#print axioms solution
