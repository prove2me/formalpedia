-- Prove2me | solution 1 for AuctionsExperiments.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:05:04.547172+00:00
-- url     : https://prove2.me/submissions/f6e1190d-d11e-4738-a934-207b75c93587

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open AuctionsExperiments

theorem rankPhi_pos_aux (n : ℕ) (i : Fin n) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < rankPhi n i x := by
  unfold rankPhi
  have h1 : (0:ℝ) < 1 - x := by linarith [hx.2]
  have hx0 : (0:ℝ) < x := hx.1
  positivity

theorem rankPhi_tp2_aux (n : ℕ) (i j : Fin n) (hij : i < j) (x y : ℝ) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 1) :
    rankPhi n i x * rankPhi n j y ≤ rankPhi n i y * rankPhi n j x := by
  unfold rankPhi
  obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
  have hai : n - 1 - i.val = (n - 1 - j.val) + d := by have := j.isLt; omega
  set ci : ℝ := (n.factorial : ℝ) / ((n - 1 - i.val).factorial * i.val.factorial)
  set cj : ℝ := (n.factorial : ℝ) / ((n - 1 - j.val).factorial * j.val.factorial)
  have hci : 0 ≤ ci := by positivity
  have hcj : 0 ≤ cj := by positivity
  set a := n - 1 - j.val
  rw [hai, hd]
  have hx1 : 0 ≤ 1 - x := by linarith
  have hy1 : 0 ≤ 1 - y := by linarith
  have hy0 : 0 ≤ y := le_trans hx hxy
  have key : (x * (1 - y)) ^ d ≤ (y * (1 - x)) ^ d := by
    apply pow_le_pow_left₀ (mul_nonneg hx hy1)
    nlinarith
  have K : 0 ≤ ci * cj * x ^ a * y ^ a * (1 - x) ^ i.val * (1 - y) ^ i.val := by positivity
  have := mul_le_mul_of_nonneg_left key K
  calc ci * x ^ (a + d) * (1 - x) ^ i.val * (cj * y ^ a * (1 - y) ^ (i.val + d))
      = ci * cj * x ^ a * y ^ a * (1 - x) ^ i.val * (1 - y) ^ i.val * (x * (1 - y)) ^ d := by
        rw [mul_pow]; ring
    _ ≤ ci * cj * x ^ a * y ^ a * (1 - x) ^ i.val * (1 - y) ^ i.val * (y * (1 - x)) ^ d := this
    _ = ci * y ^ (a + d) * (1 - y) ^ i.val * (cj * x ^ a * (1 - x) ^ (i.val + d)) := by
        rw [mul_pow]; ring

theorem solution (n : ℕ) (α α' : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i) (hα' : ∀ i, 0 ≤ α' i)
    (hα0 : α ≠ 0) (hα'0 : α' ≠ 0) (hcross : ∀ i j : Fin n, i < j → α' i * α j ≤ α' j * α i) :
    AntitoneOn (fun x => (∑ i, α' i * rankProb n i x) / (∑ i, α i * rankProb n i x))
      (Ioo 0 1) := by
  have hS : ∀ x ∈ Ioo (0:ℝ) 1, ∀ (β : Fin n → ℝ),
      (∑ i, β i * rankProb n i x) = (∑ i, β i * rankPhi n i x) / ∑ j, rankPhi n j x := by
    intro x _ β
    unfold rankProb
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  obtain ⟨i0, hi0⟩ : ∃ i, α i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hα0 (funext h)
  have hD : ∀ x ∈ Ioo (0:ℝ) 1, 0 < ∑ i, α i * rankPhi n i x := by
    intro x hx
    have hpos : 0 < α i0 * rankPhi n i0 x :=
      mul_pos (lt_of_le_of_ne (hα i0) (Ne.symm hi0)) (rankPhi_pos_aux n i0 x hx)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum
      (f := fun i => α i * rankPhi n i x)
      (fun i _ => mul_nonneg (hα i) (rankPhi_pos_aux n i x hx).le) (Finset.mem_univ i0))
  have hSp : ∀ x ∈ Ioo (0:ℝ) 1, 0 < ∑ j, rankPhi n j x := by
    intro x hx
    exact lt_of_lt_of_le (rankPhi_pos_aux n i0 x hx) (Finset.single_le_sum
      (f := fun j => rankPhi n j x) (fun j _ => (rankPhi_pos_aux n j x hx).le)
      (Finset.mem_univ i0))
  intro x hx y hy hxy
  simp only
  rw [hS x hx, hS x hx, hS y hy, hS y hy,
    div_div_div_cancel_right₀ (hSp y hy).ne', div_div_div_cancel_right₀ (hSp x hx).ne']
  rw [div_le_div_iff₀ (hD y hy) (hD x hx)]
  -- N(y) D(x) ≤ N(x) D(y)
  set ψx := fun i => rankPhi n i x
  set ψy := fun i => rankPhi n i y
  have hg : ∀ i j : Fin n, 0 ≤ (α' i * α j - α' j * α i) *
      (ψx i * ψy j - ψy i * ψx j) := by
    have hlt : ∀ i j : Fin n, i < j → 0 ≤ (α' i * α j - α' j * α i) *
        (ψx i * ψy j - ψy i * ψx j) := by
      intro i j hij
      apply mul_nonneg_of_nonpos_of_nonpos
      · linarith [hcross i j hij]
      · have := rankPhi_tp2_aux n i j hij x y hx.1.le hxy hy.2.le
        simp only [ψx, ψy]; linarith
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · exact hlt i j h
    · subst h; simp
    · have := hlt j i h
      nlinarith [this]
  have hsum : 0 ≤ ∑ i, ∑ j, (α' i * α j - α' j * α i) * (ψx i * ψy j - ψy i * ψx j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hg i j
  have hexp : ∑ i, ∑ j, (α' i * α j - α' j * α i) * (ψx i * ψy j - ψy i * ψx j) =
      2 * ((∑ i, α' i * ψx i) * (∑ j, α j * ψy j) - (∑ i, α' i * ψy i) * (∑ j, α j * ψx j)) := by
    have e1 : ∀ i j : Fin n, (α' i * α j - α' j * α i) * (ψx i * ψy j - ψy i * ψx j) =
        (α' i * ψx i * (α j * ψy j) - α' i * ψy i * (α j * ψx j)) +
        (α' j * ψx j * (α i * ψy i) - α' j * ψy j * (α i * ψx i)) := by
      intro i j; ring
    simp_rw [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => α' j * ψx j * (α i * ψy i)),
      Finset.sum_comm (f := fun i j => α' j * ψy j * (α i * ψx i))]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  simp only [ψx, ψy] at hexp hsum
  nlinarith [hexp, hsum]
