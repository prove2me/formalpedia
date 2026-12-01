-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.greedyMeshEpochsUnbounded
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T22:35:54.446164+00:00
-- url     : https://prove2.me/submissions/3241c36d-efff-45d9-a1c7-b35d7328bcd3

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (d : Nat → NNReal)
    (T : Nat → Nat → Omega → WithTop NNReal)
    (hd : ∀ n, 0 < d n)
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal)})) :
    ∀ (m : Nat) (w : Omega) (s : WithTop NNReal),
      s ≠ ⊤ → ∃ j, s < T m j w := by
  intro m w s hs
  obtain ⟨t, rfl⟩ := WithTop.ne_top_iff_exists.mp hs
  have hstep (j : Nat) :
      T m j w + (d m : WithTop NNReal) ≤ T m (j+1) w := by
    rw [hRec]
    apply le_sInf
    rintro _ ⟨r,hr,rfl⟩
    exact hr.le
  have htime (j : Nat) :
      ((j : NNReal) * d m : WithTop NNReal) ≤ T m j w := by
    induction j with
    | zero =>
        rw [hT0]
        simp only [Nat.cast_zero, WithTop.coe_zero, zero_mul]
        exact le_rfl
      | succ j ih =>
        change (((j+1 : Nat) : NNReal) * d m : WithTop NNReal) ≤ T m (j+1) w
        rw [Nat.cast_succ]
        change (((j : NNReal) + 1) * d m : WithTop NNReal) ≤ T m (j+1) w
        rw [add_mul, one_mul]
        calc
          ((j : NNReal) * d m : WithTop NNReal) + (d m : WithTop NNReal) ≤
              T m j w + (d m : WithTop NNReal) := add_le_add_left ih (d m : WithTop NNReal)
          _ ≤ T m (j+1) w := hstep j
  obtain ⟨j,hj⟩ := exists_nat_gt (t / d m)
  have ht : t < (j : NNReal) * d m := (div_lt_iff₀ (hd m)).mp hj
  have hcast : (t : WithTop NNReal) < ((j : NNReal) * d m : WithTop NNReal) := by
    exact_mod_cast ht
  exact ⟨j,lt_of_lt_of_le hcast (htime j)⟩
