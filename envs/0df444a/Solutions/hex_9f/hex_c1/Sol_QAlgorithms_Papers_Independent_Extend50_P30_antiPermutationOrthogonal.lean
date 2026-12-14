-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P30.antiPermutationOrthogonal
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:06.324367+00:00
-- url     : https://prove2.me/submissions/b847f490-b482-4ddb-af85-64639a938d69

import Definitions.hex_39.hex_87.Def_QAlgorithms_Papers_Independent_Extend50_P30

open QAlgorithms.Papers.Independent.Extend50.P30

theorem solution (t : ℕ) (ht : t % 4 = 2) (p : Equiv.Perm (Fin t)) :
    IsStochasticOrthogonal (antiPermutation p) := by
  have action (x : Fin t → ZMod 2) (i : Fin t) :
      (antiPermutation p).mulVec x (p i) = (↑(∑ j, (x j).val) : ZMod 2) - x i := by
    simp [Matrix.mulVec, dotProduct, antiPermutation, sub_mul, ite_mul,
      Finset.sum_sub_distrib, Nat.cast_sum]
  have negBit : ∀ b : ZMod 2, 0 - b = b := by decide
  constructor
  · intro x
    have sqBit : ∀ b : ZMod 2, (b.val : ZMod 4) ^ 2 = (b.val : ZMod 4) := by decide
    unfold residueQuadratic
    rw [show phaseModulus 2 = 4 by norm_num [phaseModulus]]
    simp only [sqBit, ← Nat.cast_sum]
    rw [← Equiv.sum_comp p (fun i => ((antiPermutation p).mulVec x i).val)]
    simp only [action]
    by_cases h : (↑(∑ j, (x j).val) : ZMod 2) = 0
    · simp only [h, negBit]
    · have ho := ZMod.natCast_ne_zero_iff_odd.mp h
      rw [ho.natCast_zmod_two]
      have compBit : ∀ b : ZMod 2, (1 - b).val + b.val = 1 := by decide
      have hw : (∑ i, (1 - x i).val) + (∑ i, (x i).val) = t := by
        rw [← Finset.sum_add_distrib]
        simp [compBit]
      rw [ZMod.natCast_eq_natCast_iff']
      rw [Nat.odd_iff] at ho
      omega
  · funext j
    obtain ⟨i, rfl⟩ := p.surjective j
    have he : (t : ZMod 2) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      omega
    rw [action]
    simp [he, negBit]
