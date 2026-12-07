-- Prove2me | solution 1 for CityPuzzle.ots_puzzle
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:01:30.588998+00:00
-- url     : https://prove2.me/submissions/54bfad87-dc90-4a30-9f34-c5aee55e0e9e

import Mathlib
import Definitions.hex_a8.hex_ab.Def_CityPuzzle

open scoped BigOperators

namespace CityPuzzleSol
open CityPuzzle

set_option linter.unusedSectionVars false

variable {VK SK M Sig : Type} [Fintype VK] [Fintype SK] [Fintype M] [Fintype Sig]

lemma samp_sum (O : OTS VK SK M Sig) (hO : O.IsValid) (vk : VK) (m : M) :
    ∑ σ, ∑ sk, O.gen (vk, sk) * O.sign sk m σ = ∑ sk, O.gen (vk, sk) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun sk _ => ?_
  rw [← Finset.mul_sum, (hO.2.1 sk m).2, mul_one]

lemma valid (O : OTS VK SK M Sig) (hO : O.IsValid) [Nonempty M] : (puzzleOfOTS O).IsValid := by
  refine ⟨⟨fun p => ?_, ?_⟩, fun k s => hO.2.2 _ _ _⟩
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun sk _ =>
      mul_nonneg (hO.1.1 _) ((hO.2.1 _ _).1 _))
  · simp only [puzzleOfOTS, Fintype.sum_prod_type, ← Finset.mul_sum]
    simp_rw [samp_sum O hO]
    rw [Finset.sum_comm]
    have h := hO.1.2
    rw [Fintype.sum_prod_type] at h
    simp [h]

lemma corr (O : OTS VK SK M Sig) : (puzzleOfOTS O).correctness = O.correctness := by
  simp only [Puzzle.correctness, OTS.correctness, avg, puzzleOfOTS, Fintype.sum_prod_type,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun vk _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun sk _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

lemma fvalid [DecidableEq VK] [DecidableEq M] [Nonempty M] (other : M → M)
    (A : VK × M → Sig → ℝ) (hA : IsKernel A) : (forgerOfInv other A).IsValid := by
  refine ⟨fun vk => ⟨fun mm => ?_, ?_⟩, fun mem σ => ⟨fun ms => ?_, ?_⟩⟩
  · simp only [forgerOfInv]; split_ifs <;> positivity
  · change (∑ a : (VK × M) × M,
        (if a.1.1 = vk ∧ a.2 = other a.1.2 then ((Fintype.card M : ℝ))⁻¹ else 0)) = 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [ite_and]
    rw [Finset.sum_eq_single vk (fun b _ hb => by simp [hb]) (by simp)]
    simp [Finset.sum_ite_eq', Finset.card_univ]
  · simp only [forgerOfInv]; split_ifs
    · exact (hA _).1 _
    · exact le_rfl
  · simp [forgerOfInv, Fintype.sum_prod_type, (hA mem).2]

lemma inner_sum [DecidableEq M] (m m' : M) (h : m' ≠ m) (g : M → ℝ) :
    ∑ x, (if x = m' then 0 else if x = m then g x else 0) = g m := by
  rw [Finset.sum_eq_single m]
  · simp [h.symm]
  · intro b _ hb; simp [hb]
  · simp

lemma adv [DecidableEq VK] [DecidableEq M] (O : OTS VK SK M Sig) (hO : O.IsValid)
    (other : M → M) (hother : ∀ m, other m ≠ m) (A : VK × M → Sig → ℝ) :
    puzAdv (puzzleOfOTS O) A = forgeAdv O (forgerOfInv other A) := by
  unfold forgeAdv
  change _ = ∑ p, O.gen p * ∑ mm : (VK × M) × M,
    (if mm.1.1 = p.1 ∧ mm.2 = other mm.1.2 then ((Fintype.card M : ℝ))⁻¹ else 0) *
    ∑ σ, O.sign p.2 mm.2 σ * ∑ ms : M × Sig, (if ms.1 = mm.1.2 then A mm.1 ms.2 else 0) *
      (if ms.1 = mm.2 then 0 else O.vrfy p.1 ms.1 ms.2)
  simp only [Fintype.sum_prod_type, ite_and]
  simp
  simp only [inner_sum _ _ (hother _)]
  simp only [← Finset.sum_mul, (hO.2.1 _ _).2, one_mul]
  unfold puzAdv
  simp only [puzzleOfOTS, Fintype.sum_prod_type]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  simp only [samp_sum O hO]
  refine Finset.sum_congr rfl fun vk _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun i _ => by ring

theorem solution_ots {VK SK M Sig : Type} [Fintype VK] [Fintype SK] [Fintype M] [Fintype Sig]
    [DecidableEq VK] [DecidableEq M] [Nonempty M] (O : OTS VK SK M Sig) (hO : O.IsValid)
    (other : M → M) (hother : ∀ m, other m ≠ m) (A : VK × M → Sig → ℝ) (hA : IsKernel A) :
    (puzzleOfOTS O).IsValid ∧ (puzzleOfOTS O).correctness = O.correctness ∧
      (forgerOfInv other A).IsValid ∧
      puzAdv (puzzleOfOTS O) A = forgeAdv O (forgerOfInv other A) :=
  ⟨valid O hO, corr O, fvalid other A hA, adv O hO other hother A⟩

end CityPuzzleSol

open CityPuzzle in
theorem solution {VK SK M Sig : Type} [Fintype VK] [Fintype SK] [Fintype M] [Fintype Sig]
    [DecidableEq VK] [DecidableEq M] [Nonempty M] (O : OTS VK SK M Sig) (hO : O.IsValid)
    (other : M → M) (hother : ∀ m, other m ≠ m) (A : VK × M → Sig → ℝ) (hA : IsKernel A) :
    (puzzleOfOTS O).IsValid ∧ (puzzleOfOTS O).correctness = O.correctness ∧
      (forgerOfInv other A).IsValid ∧
      puzAdv (puzzleOfOTS O) A = forgeAdv O (forgerOfInv other A) :=
  CityPuzzleSol.solution_ots O hO other hother A hA

#print axioms solution
