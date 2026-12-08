-- Prove2me | solution 1 for Noba2018.Periodic.paid_jump_at_epoch
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:13:44.983477+00:00
-- url     : https://prove2.me/submissions/d69b819c-283f-4da4-ad14-6a733481dbd5

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic
theorem solution {Ω : Type*} (T : ℕ → Ω → ℝ≥0)
    (a : ℕ → Ω → ℝ) (ω : Ω) (hmono : StrictMono (fun n => T n ω)) (n : ℕ) :
    paid T a (T n ω) ω = paidBefore T a (T n ω) ω + a n ω := by
  have hpre : paidBefore T a (T n ω) ω = ∑ i ∈ Finset.range n, a i ω := by
    unfold paidBefore
    rw [tsum_eq_sum (s := Finset.range n)]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [if_pos (hmono (Finset.mem_range.1 hi))]
    · intro i hi
      simp only [Finset.mem_range] at hi
      rw [if_neg (mt hmono.lt_iff_lt.1 hi)]
  have hpost : paid T a (T n ω) ω = ∑ i ∈ Finset.range (n+1), a i ω := by
    unfold paid
    rw [tsum_eq_sum (s := Finset.range (n+1))]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [if_pos (hmono.monotone (Nat.le_of_lt_succ (Finset.mem_range.1 hi)))]
    · intro i hi
      rw [if_neg (fun h => hi (Finset.mem_range.2 (Nat.lt_succ_of_le (hmono.le_iff_le.1 h))))]
  rw [hpost,hpre,Finset.sum_range_succ]
