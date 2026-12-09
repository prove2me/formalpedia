-- Prove2me | solution 1 for Noba2021.Bridges.gridRecoverFromIncrements
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:33:45.650894+00:00
-- url     : https://prove2.me/submissions/3ed973f6-e6e3-429f-bca6-7c7fa12ebb63

import Mathlib
open MeasureTheory Set
set_option autoImplicit false

theorem solution (n : ℕ) :
    ∃ G : (Fin n → ℝ) → Fin (n+1) → ℝ, Measurable G ∧
      ∀ p : Fin (n+1) → ℝ, p 0=0 → G (fun k => p k.succ-p k.castSucc)=p := by
  let H (p : Fin n → ℝ) (k : ℕ) : ℝ := if h : k < n then p ⟨k,h⟩ else 0
  let G (p : Fin n → ℝ) (i : Fin (n+1)) := ∑ k ∈ Finset.range i.val, H p k
  have hm (k : ℕ) : Measurable (fun p => H p k) := by
    by_cases h : k < n
    · simpa only [H,dif_pos h] using (measurable_pi_apply (⟨k,h⟩:Fin n) :
        Measurable (fun p : Fin n → ℝ => p ⟨k,h⟩))
    · simpa only [H,dif_neg h] using (measurable_const (a:=(0:ℝ)))
  refine ⟨G,measurable_pi_lambda _ (fun i => Finset.measurable_sum _ fun k _ => hm k),?_⟩
  intro p hp
  let Q : Fin n → ℝ := fun k => p k.succ-p k.castSucc
  have he (j : ℕ) : ∀ h : j < n+1, (∑ k ∈ Finset.range j, H Q k)=p ⟨j,h⟩ := by
    induction j with
    | zero =>
      intro h
      have H : (⟨0,h⟩:Fin (n+1)) = 0 := Fin.ext rfl
      rw [H,Finset.range_zero,Finset.sum_empty,hp]
    | succ j ih =>
      intro h
      rw [Finset.sum_range_succ,ih (by omega)]
      have hj : j < n := by omega
      change p ⟨j,by omega⟩+(if hk : j<n then Q ⟨j,hk⟩ else 0)=p ⟨j+1,h⟩
      rw [dif_pos hj]
      change p ⟨j,by omega⟩+(p ⟨j+1,h⟩-p ⟨j,by omega⟩)=p ⟨j+1,h⟩
      ring
  exact funext (fun i => he i.val i.isLt)
