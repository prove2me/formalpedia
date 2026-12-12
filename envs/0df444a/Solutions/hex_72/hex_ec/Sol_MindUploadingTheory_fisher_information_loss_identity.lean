-- Prove2me | solution 1 for MindUploadingTheory.fisher_information_loss_identity
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:27:40.055421+00:00
-- url     : https://prove2.me/submissions/d84c6cd1-068e-4f0e-b0fc-afb0a7a34f79

import Mathlib.Tactic.Ring
import Definitions.hex_30.hex_fd.Def_MUT_FisherGeometry
open scoped BigOperators

open MindUploadingTheory LeanPool.CencovPetz

theorem solution {X Y : Type} [Fintype X] [Fintype Y]
    (p : Simplex X) (q : Simplex Y)
    (v : tangentSpace X) (w : tangentSpace Y) (K : X → Y → ℝ)
    (hK : ∀ x, IsFiniteLaw (K x))
    (hq : ∀ y, q.p y = finiteChannelOutput p.p K y)
    (hw : ∀ y, ((w : Y → ℝ) y) = finiteChannelOutput (fun x => ((v : X → ℝ) x)) K y) :
    fisherBilin p v v - fisherBilin q w w =
      ∑ x, ∑ y, p.p x * K x y * (((v : X → ℝ) x) / p.p x - ((w : Y → ℝ) y) / q.p y)^2
    ∧ (fisherBilin q w w = fisherBilin p v v ↔
      ∀ x y, 0 < K x y → ((v : X → ℝ) x) / p.p x = ((w : Y → ℝ) y) / q.p y) := by
  let V := (v : X → ℝ)
  let W := (w : Y → ℝ)
  let s := fun x => V x / p.p x
  let t := fun y => W y / q.p y
  let C := fun x y => p.p x * K x y * (s x - t y)^2
  let A := fun x y => V x * V x / p.p x * K x y
  let B := fun x y => V x * K x y * (2 * t y) - p.p x * K x y * (t y)^2
  have hs (x) : p.p x * s x = V x := mul_div_cancel₀ _ (p.pos x).ne'
  have ht (y) : q.p y * t y = W y := mul_div_cancel₀ _ (q.pos y).ne'
  have hsplit (x y) : C x y = A x y - B x y := by
    have hx : V x * V x / p.p x = p.p x * (s x)^2 := by
      rw [mul_div_assoc]
      change V x * s x = p.p x * (s x)^2
      rw [sq, ← mul_assoc, hs]
    dsimp only [C, A, B]
    rw [hx, ← hs x]
    ring
  have hA : (∑ x, ∑ y, A x y) = fisherBilin p v v := by
    change _ = ∑ x, V x * V x / p.p x
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [A]
    rw [← Finset.mul_sum, (hK x).2, mul_one]
  have hB : (∑ x, ∑ y, B x y) = fisherBilin q w w := by
    rw [Finset.sum_comm]
    change _ = ∑ y, W y * W y / q.p y
    refine Finset.sum_congr rfl fun y _ => ?_
    have hwy : ∑ x, V x * K x y = W y := (hw y).symm
    have hqy : ∑ x, p.p x * K x y = q.p y := (hq y).symm
    dsimp only [B]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hwy, hqy,
      mul_div_assoc]
    change W y * (2 * t y) - q.p y * (t y)^2 = W y * t y
    rw [← ht y]
    ring
  have he : fisherBilin p v v - fisherBilin q w w = ∑ x, ∑ y, C x y := by
    simp only [hsplit, Finset.sum_sub_distrib, hA, hB]
  refine ⟨he, ?_⟩
  have hC (x y) : 0 ≤ C x y :=
    mul_nonneg (mul_nonneg (p.pos x).le ((hK x).1 y)) (sq_nonneg _)
  constructor
  · intro heq x y hxy
    have hz : ∑ x, ∑ y, C x y = 0 := he.symm.trans (sub_eq_zero.mpr heq.symm)
    have hx := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ => Finset.sum_nonneg (fun y _ => hC x y))).mp hz x (Finset.mem_univ _)
    have hxy0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y _ => hC x y)).mp hx y (Finset.mem_univ _)
    have hsqt : (s x - t y)^2 = 0 :=
      (mul_eq_zero.mp hxy0).resolve_left (mul_pos (p.pos x) hxy).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsqt)
  · intro h
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [he]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    rcases ((hK x).1 y).eq_or_lt with hk | hk
    · simp [C, hk.symm]
    · have hst : s x = t y := h x y hk
      simp [C, hst]
