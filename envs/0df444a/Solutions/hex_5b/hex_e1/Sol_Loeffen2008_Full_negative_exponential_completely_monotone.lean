-- Prove2me | solution 1 for Loeffen2008.Full.negative_exponential_completely_monotone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T19:05:34.531864+00:00
-- url     : https://prove2.me/submissions/3096b04e-c76e-40f4-abd0-cdcef5810f04

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Set
open scoped Topology
noncomputable section

theorem solution (β : ℝ) (hβ : 0 < β) :
    ContDiffOn ℝ ⊤ (fun x : ℝ => Real.exp (-β*x)) (Ioi 0) ∧
    ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n *
        iteratedDerivWithin n (fun x : ℝ => Real.exp (-β*x)) (Ioi 0) x := by
  have hcont : ContDiffOn ℝ ⊤
      (fun x : ℝ => Real.exp ((-β) * x)) (Ioi 0) := by
    fun_prop
  constructor
  · simpa [mul_comm] using hcont
  · intro n x hx
    have hfin : ContDiffWithinAt ℝ n
        (fun z : ℝ => Real.exp ((-β) * z)) (Ioi 0) x :=
      (hcont x hx).of_le (by simp)
    have hat : ContDiffAt ℝ n
        (fun z : ℝ => Real.exp ((-β) * z)) x :=
      hfin.contDiffAt (isOpen_Ioi.mem_nhds hx)
    have hwithin := iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Ioi (0 : ℝ)) hat hx
    have hexp : iteratedDeriv n
        (fun z : ℝ => Real.exp ((-β) * z)) x =
        (-β)^n * Real.exp ((-β) * x) := by
      exact congrFun (iteratedDeriv_exp_const_mul n (-β)) x
    rw [hwithin, hexp]
    have hsign : (-1 : ℝ)^n * (-β)^n = β^n := by
      rw [← mul_pow]
      norm_num
    rw [← mul_assoc, hsign]
    positivity
