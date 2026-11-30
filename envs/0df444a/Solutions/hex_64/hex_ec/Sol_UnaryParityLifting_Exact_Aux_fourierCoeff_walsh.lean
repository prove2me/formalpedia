-- Prove2me | solution 1 for UnaryParityLifting.Exact.Aux.fourierCoeff_walsh
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:11:28.012158+00:00
-- url     : https://prove2.me/submissions/90de831f-5552-4a4d-a08b-2b3ec57dcd17

import Mathlib
import Definitions.hex_d3.hex_82.Def_FourierEntropyApprox_fourierCoeff

open FourierEntropyApprox

namespace FOUaux

theorem coeff_eq {n : ℕ} (f : Cube n → ℝ) (S : Finset (Fin n)) :
    FourierEntropyApprox.fourierCoeff f S = ((2:ℝ)^n)⁻¹ * ∑ x, f x * walsh S x := by
  unfold FourierEntropyApprox.fourierCoeff avg
  simp

theorem spin_not (b : Bool) : spin (!b) = - spin b := by
  cases b <;> simp [spin]

theorem spin_mul_self (b : Bool) : spin b * spin b = 1 := by
  cases b <;> simp [spin]

theorem abs_walsh {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : |walsh S x| = 1 := by
  unfold walsh
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  cases x i <;> simp [spin]

def fflip {n : ℕ} (i : Fin n) (z : Cube n) : Cube n := Function.update z i (!z i)

theorem flip_invol {n : ℕ} (i : Fin n) : Function.Involutive (fflip i) := by
  intro z
  funext j
  by_cases h : j = i
  · subst h; simp [fflip]
  · simp [fflip, Function.update_of_ne h]

theorem walsh_flip_mem {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (z : Cube n) :
    walsh S (fflip i z) = - walsh S z := by
  unfold walsh
  rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
  have : ∏ j ∈ S.erase i, spin (fflip i z j) = ∏ j ∈ S.erase i, spin (z j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [fflip, Function.update_of_ne hji]
  rw [this]
  simp [fflip, spin_not]

theorem walsh_flip_not_mem {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) (z : Cube n) :
    walsh S (fflip i z) = walsh S z := by
  unfold walsh
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [fflip, Function.update_of_ne hji]

theorem sum_eq_zero_of_flip {n : ℕ} (i : Fin n) (F : Cube n → ℝ)
    (hF : ∀ z, F (fflip i z) = - F z) : ∑ z, F z = 0 := by
  have h := Equiv.sum_comp (flip_invol i).toPerm F
  simp only [Function.Involutive.coe_toPerm, hF, Finset.sum_neg_distrib] at h
  linarith

theorem sum_walsh_mul_walsh {n : ℕ} (x z : Cube n) :
    ∑ S : Finset (Fin n), walsh S x * walsh S z = if x = z then (2:ℝ)^n else 0 := by
  have h1 : ∀ S : Finset (Fin n), walsh S x * walsh S z = ∏ i ∈ S, (spin (x i) * spin (z i)) := by
    intro S; unfold walsh; rw [Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  split_ifs with hxz
  · subst hxz
    simp [spin_mul_self]
    norm_num
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ z i := by
      by_contra h; push Not at h; exact hxz (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    revert hi; cases x i <;> cases z i <;> simp [spin]

end FOUaux


open FOUaux in
theorem solution {n : ℕ} (S T : Finset (Fin n)) :
    FourierEntropyApprox.fourierCoeff (fun z => FourierEntropyApprox.walsh S z) T =
      if S = T then 1 else 0 := by
  rw [coeff_eq]
  split_ifs with hST
  · subst hST
    simp_rw [← sq]
    have : ∀ x : Cube n, walsh S x ^ 2 = 1 := by
      intro x; rw [← sq_abs, abs_walsh]; simp
    simp_rw [this]
    simp
  · obtain ⟨i, hi⟩ : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∈ T ∧ i ∉ S) := by
      by_contra h
      push Not at h
      apply hST
      ext i
      constructor
      · intro hS; by_contra hT; exact hT ((h i).1 hS)
      · intro hT; by_contra hS; exact hS ((h i).2 hT)
    rw [sum_eq_zero_of_flip i (fun x => walsh S x * walsh T x)]
    · simp
    · intro z
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [walsh_flip_mem S i h1, walsh_flip_not_mem T i h2]; ring
      · simp only [walsh_flip_mem T i h1, walsh_flip_not_mem S i h2]; ring
