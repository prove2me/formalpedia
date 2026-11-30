-- Prove2me | solution 1 for ThreeSumFuture.sparse_translation_pair_counts
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T06:48:49.094521+00:00
-- url     : https://prove2.me/submissions/3ef019db-4d25-42cb-bd49-947b9b096010

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem solution (X Y : Finset ℤ) (d : ℤ) (hd : 0 < d) :
    let shift (A : Finset ℤ) := A.image (fun x => x+d)
    let enter (A : Finset ℤ) := A \ shift A
    let leave (A : Finset ℤ) := shift A \ A
    let difference (A : Finset ℤ) (f : ℤ → ℤ) :=
      (∑ x ∈ enter A, f x) - ∑ x ∈ leave A, f x
    let ramp (t : ℤ) := if d ∣ t then max 0 (t/d+1) else 0
    (∀ A : Finset ℤ, (enter A).card = (leave A).card) ∧
    ∀ z : ℤ, difference X (fun a => difference Y (fun b => ramp (z-a-b))) =
      ∑ x ∈ X, ∑ y ∈ Y, (if x+y=z then 1 else 0 : ℤ) := by
  classical
  intro shift enter leave difference ramp
  have boundary (A : Finset ℤ) (f : ℤ → ℤ) :
      difference A f = ∑ x ∈ A, (f x - f (x+d)) := by
    have h1 := Finset.sum_inter_add_sum_sdiff A (shift A) f
    have h2 := Finset.sum_inter_add_sum_sdiff (shift A) A f
    rw [Finset.inter_comm (shift A) A] at h2
    have ht : (∑ a ∈ shift A, f a) = ∑ x ∈ A, f (x+d) := by
      dsimp [shift]
      exact Finset.sum_image (fun x _ y _ h => add_right_cancel h)
    change (∑ x ∈ A \ shift A, f x) - (∑ x ∈ shift A \ A, f x) = _
    rw [Finset.sum_sub_distrib, ← ht]
    omega
  constructor
  · intro A
    have hh := boundary A (fun _ => 1)
    change (∑ _ ∈ enter A, (1:ℤ)) - (∑ _ ∈ leave A, (1:ℤ)) = _ at hh
    simp at hh
    omega
  · intro z
    have ramp_mul (k : ℤ) : ramp (d*k) = max 0 (k+1) := by
      simp [ramp, hd.ne']
    have impulse (t : ℤ) :
        (ramp t - ramp (t-d)) - (ramp (t-d) - ramp (t-2*d)) =
          (if t=0 then 1 else 0 : ℤ) := by
      by_cases hh : d ∣ t
      · obtain ⟨k,rfl⟩ := hh
        rw [show d*k-d=d*(k-1) by ring, show d*k-2*d=d*(k-2) by ring]
        simp only [ramp_mul, mul_eq_zero, hd.ne', false_or]
        split <;> omega
      · have hfirst : ¬ d ∣ t-d := by
          intro hc
          exact hh (by simpa using Int.dvd_add hc (dvd_refl d))
        have hsecond : ¬ d ∣ t-2*d := by
          intro hc
          exact hh (by simpa using Int.dvd_add hc (dvd_mul_left d 2))
        have hn : t ≠ 0 := fun h => hh (h ▸ dvd_zero d)
        simp [ramp,hh,hfirst,hsecond,hn]
    rw [boundary]
    apply Finset.sum_congr rfl
    intro x _
    rw [boundary, boundary, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    have h := impulse (z-x-y)
    rw [show z-x-(y+d) = z-x-y-d by ring, show z-(x+d)-y = z-x-y-d by ring,
      show z-(x+d)-(y+d) = z-x-y-2*d by ring]
    simpa only [show (z-x-y=0) ↔ (x+y=z) by omega] using h
