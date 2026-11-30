-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.greedyMeshTranslatedCountLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:07:51.88356+00:00
-- url     : https://prove2.me/submissions/180a0e38-95f4-4366-a61b-47d031a1a45d

import Mathlib
import Theorems.hex_69.hex_fd.Thm_Kyprianou_Ch06_WorkerC1_strictContactSuccessorTranslation
import Theorems.hex_55.hex_2b.Thm_Kyprianou_Ch06_WorkerC1_delayedEpochPrefixCount
import Theorems.hex_d5.hex_81.Thm_Kyprianou_Ch06_WorkerC1_greedyRestartCountError
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false
theorem solution
    (C D : Set NNReal) (s : NNReal)
    (hD : ∀ t : NNReal, t ∈ D ↔ s+t ∈ C)
    (d c : Nat → NNReal) (hd : ∀ n, 0 < d n)
    (hc : Tendsto c atTop (nhds 0))
    (x y : Nat → Nat → WithTop NNReal)
    (hx0 : ∀ n, x n 0 = 0) (hy0 : ∀ n, y n 0 = 0)
    (hx : ∀ n i, x n (i+1) = sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
      {r | x n i + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ C}))
    (hy : ∀ n i, y n (i+1) = sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
      {r | y n i + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ D}))
    (L : NNReal → NNReal)
    (hL : ∀ t : NNReal, Tendsto (fun n => c n * ({i : Nat | x n i ≤ (t : WithTop NNReal)}.ncard : NNReal))
      atTop (nhds (L t))) :
    ∀ t : NNReal, Tendsto (fun n => c n * ({i : Nat | y n i ≤ (t : WithTop NNReal)}.ncard : NNReal))
      atTop (nhds (L (s+t)-L s)) := by
  classical
  let N (n : Nat) (t : NNReal) := {i : Nat | x n i ≤ (t : WithTop NNReal)}.ncard
  let M (n : Nat) (t : NNReal) := {i : Nat | y n i ≤ (t : WithTop NNReal)}.ncard
  let R (n : Nat) (a : WithTop NNReal) :=
    sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
      {r | a + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ C})
  have hR (n : Nat) : Monotone (R n) := by
    intro a b hab
    apply le_sInf
    rintro _ ⟨r,hr,rfl⟩
    exact sInf_le ⟨r,⟨(add_le_add_left hab _).trans_lt hr.1,hr.2⟩,rfl⟩
  have hStepX (n i : Nat) : x n i + (d n : WithTop NNReal) ≤ x n (i+1) := by
    rw [hx]
    exact le_sInf (by rintro _ ⟨r,hr,rfl⟩; exact hr.1.le)
  have hStepY (n i : Nat) : y n i + (d n : WithTop NNReal) ≤ y n (i+1) := by
    rw [hy]
    exact le_sInf (by rintro _ ⟨r,hr,rfl⟩; exact hr.1.le)
  have hN (n : Nat) := Kyprianou.Ch06.WorkerC1.delayedEpochPrefixCount
    (x n) (d n) (hd n) (hStepX n)
  have hM (n : Nat) := Kyprianou.Ch06.WorkerC1.delayedEpochPrefixCount
    (y n) (d n) (hd n) (hStepY n)
  let z (n i : Nat) := (s : WithTop NNReal) + y n i
  have hz (n i : Nat) : z n (i+1) = R n (z n i) := by
    change (s : WithTop NNReal) + y n (i+1) = _
    rw [hy]
    exact Kyprianou.Ch06.WorkerC1.strictContactSuccessorTranslation C D s (d n) hD (y n i)
  intro t
  have hZ (n : Nat) (u : NNReal) (i : Nat) :
      z n i ≤ (u : WithTop NNReal) ↔ i < (if s ≤ u then M n (u-s) else 0) := by
    by_cases hsu : s ≤ u
    · rw [if_pos hsu]
      change (s : WithTop NNReal) + y n i ≤ (u : WithTop NNReal) ↔ _
      rw [← hM n (u-s) i]
      have he : (s : WithTop NNReal) + ((u-s : NNReal) : WithTop NNReal) = (u : WithTop NNReal) := by
        rw [← WithTop.coe_add,add_tsub_cancel_of_le hsu]
      conv_lhs => rw [← he]
      exact WithTop.add_le_add_iff_left (show (s : WithTop NNReal) ≠ ⊤ from WithTop.coe_ne_top)
    · rw [if_neg hsu]
      simp only [Nat.not_lt_zero, iff_false]
      intro h
      exact hsu (WithTop.coe_le_coe.mp ((le_add_of_nonneg_right (zero_le : 0 ≤ y n i)).trans h))
  have hb (n : Nat) : N n (s+t) - N n s ≤ M n t ∧
      M n t ≤ N n (s+t) - N n s + 1 := by
    have hh := Kyprianou.Ch06.WorkerC1.greedyRestartCountError (R n) (hR n)
      (x n) (z n) (hx n) (hz n) s (s+t) (le_add_of_nonneg_right zero_le)
      (by rw [hx0]; exact zero_le) (by change (s : WithTop NNReal) + y n 0 = _; rw [hy0,add_zero]) (N n)
      (fun u => if s ≤ u then M n (u-s) else 0) (hN n) (hZ n)
    simpa [show s ≤ s+t from le_add_of_nonneg_right zero_le] using hh
  have hmono (n : Nat) : N n s ≤ N n (s+t) := by
    by_contra! h
    have hh := (hN n s _).mpr h
    exact (lt_irrefl _) ((hN n (s+t) _).mp (hh.trans (WithTop.coe_le_coe.mpr (le_add_of_nonneg_right zero_le))))
  let A (n : Nat) : NNReal := c n * (N n (s+t) : NNReal) - c n * (N n s : NNReal)
  have hA : Tendsto A atTop (nhds (L (s+t)-L s)) := by
    exact (hL (s+t)).sub (hL s)
  have hB : Tendsto (fun n => A n+c n) atTop (nhds (L (s+t)-L s)) := by
    simpa using hA.add hc
  have hEq (n : Nat) : A n = c n * ((N n (s+t)-N n s : Nat) : NNReal) := by
    simp [A,Nat.cast_sub (hmono n),mul_tsub]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hA hB
  · intro n
    change A n ≤ c n * (M n t : NNReal)
    rw [hEq]
    gcongr
    exact (hb n).1
  · intro n
    change c n * (M n t : NNReal) ≤ A n+c n
    rw [hEq, show c n * ((N n (s+t)-N n s : Nat) : NNReal) + c n = c n * (((N n (s+t)-N n s : Nat) : NNReal)+1) by rw [mul_add,mul_one]]
    gcongr
    exact_mod_cast (hb n).2
