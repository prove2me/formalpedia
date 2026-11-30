-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.divergentStrictContactsCover
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:43:12.027418+00:00
-- url     : https://prove2.me/submissions/ff8672e6-c7c5-4c59-9abe-6f517c90c135

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

/-- A divergent chronological sequence of attained strict contact infima exhausts each compact contact set. -/
theorem solution (C : Set NNReal) (T : Nat → WithTop NNReal)
    (h0 : T 0 = 0)
    (hNext : ∀ n, T (n+1) = sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
      {r | T n < (r : WithTop NNReal) ∧ r ∈ C}))
    (hDiverge : ∀ t : NNReal, ∃ n, (t : WithTop NNReal) < T n) :
    ∀ t, (C ∩ Ioc 0 t).Finite := by
  classical
  intro t
  obtain ⟨k,hk⟩ := hDiverge t
  have hCover : C ∩ Ioc 0 t ⊆
      (fun n => (T n).untopD 0) '' (Set.Iio k) := by
    intro r hr
    have hex : ∃ n, (r : WithTop NNReal) < T n :=
      ⟨k,(WithTop.coe_le_coe.mpr hr.2.2).trans_lt hk⟩
    let n := Nat.find hex
    have hn : (r : WithTop NNReal) < T n := Nat.find_spec hex
    have hnle : n ≤ k := Nat.find_min' hex ((WithTop.coe_le_coe.mpr hr.2.2).trans_lt hk)
    have hn0 : n ≠ 0 := by
      intro he
      rw [he,h0] at hn
      exact (not_lt_of_ge bot_le) hn
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hprev : T j ≤ (r : WithTop NNReal) := by
      apply le_of_not_gt
      exact Nat.find_min hex (show j < Nat.find hex by change j < n; omega)
    have he : T j = (r : WithTop NNReal) := by
      apply le_antisymm hprev
      by_contra! hlt
      have hnext : T (j+1) ≤ (r : WithTop NNReal) := by
        rw [hNext]
        exact sInf_le ⟨r,⟨hlt,hr.1⟩,rfl⟩
      exact (not_lt_of_ge hnext) (by simpa [hj] using hn)
    exact ⟨j,show j < k by omega,by change (T j).untopD 0 = r; rw [he]; rfl⟩
  apply Set.Finite.subset _ hCover
  exact (Set.finite_Iio k).image _
