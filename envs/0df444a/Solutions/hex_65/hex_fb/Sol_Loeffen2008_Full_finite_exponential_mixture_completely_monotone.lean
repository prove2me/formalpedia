-- Prove2me | solution 1 for Loeffen2008.Full.finite_exponential_mixture_completely_monotone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T19:41:57.829275+00:00
-- url     : https://prove2.me/submissions/84de1280-3338-4776-88c5-617303cb6e3b

import Theorems.hex_5b.hex_e1.Thm_Loeffen2008_Full_negative_exponential_completely_monotone
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
open Set
open scoped Topology BigOperators
noncomputable section

theorem solution (m : ℕ) (A β : Fin m → ℝ)
    (hpos : ∀ j : Fin m, 0 < A j ∧ 0 < β j)
    (hsum : (∑ j : Fin m, A j) = 1) :
    ContDiffOn ℝ ⊤
      (fun x : ℝ => ∑ j : Fin m, A j * β j * Real.exp (-β j*x)) (Ioi 0) ∧
    ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n
        (fun x : ℝ => ∑ j : Fin m, A j * β j * Real.exp (-β j*x)) (Ioi 0) x := by
  let f : Fin m → ℝ → ℝ :=
    fun j x => A j * β j * Real.exp (-β j*x)
  have hcomponent : ∀ j : Fin m,
      ContDiffOn ℝ ⊤ (fun x : ℝ => f j x) (Ioi 0) := by
    intro j
    have hg : ContDiffOn ℝ ⊤
        (fun x : ℝ => Real.exp (-β j*x)) (Ioi 0) :=
      (Loeffen2008.Full.negative_exponential_completely_monotone
        (β j) (hpos j).2).1
    have hc : ContDiffOn ℝ ⊤
        (fun _ : ℝ => A j * β j) (Ioi 0) := contDiffOn_const
    simpa [f, mul_assoc] using hc.mul hg
  have hcont : ContDiffOn ℝ ⊤
      (fun x : ℝ => ∑ j : Fin m, f j x) (Ioi 0) := by
    simpa [f] using
      (ContDiffOn.sum (s := Finset.univ) (t := Ioi 0)
        (fun j hj => hcomponent j))
  constructor
  · simpa [f] using hcont
  · intro n x hx
    have hcontFinite : ContDiffWithinAt ℝ n
        (fun z : ℝ => ∑ j : Fin m, f j z) (Ioi 0) x :=
      (hcont x hx).of_le (by simp)
    have hcontAt : ContDiffAt ℝ n
        (fun z : ℝ => ∑ j : Fin m, f j z) x :=
      hcontFinite.contDiffAt (isOpen_Ioi.mem_nhds hx)
    have hsumFun : (fun z : ℝ => ∑ j : Fin m, f j z) =
        (∑ j : Fin m, f j) := by
      funext z
      simp
    have hcontSumAt : ContDiffAt ℝ n (∑ j : Fin m, f j) x := by
      rw [← hsumFun]
      exact hcontAt
    have hwithinSum := iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Ioi (0 : ℝ)) hcontSumAt hx
    have hwithin := hwithinSum
    rw [← hsumFun] at hwithin
    have hcomponentAt : ∀ j : Fin m, ContDiffAt ℝ n (f j) x := by
      intro j
      exact ((hcomponent j x hx).of_le (by simp)).contDiffAt
        (isOpen_Ioi.mem_nhds hx)
    have hsumDeriv :
        iteratedDeriv n (∑ j : Fin m, f j) x =
          ∑ j : Fin m, iteratedDeriv n (f j) x :=
      iteratedDeriv_sum (I := Finset.univ)
        (fun j hj => hcomponentAt j)
    have hsumDerivPointwise :
        iteratedDeriv n (fun z : ℝ => ∑ j : Fin m, f j z) x =
          ∑ j : Fin m, iteratedDeriv n (f j) x := by
      simpa [hsumFun] using hsumDeriv
    have htermSign : ∀ j : Fin m,
        0 ≤ (-1 : ℝ)^n * iteratedDeriv n (f j) x := by
      intro j
      let g : ℝ → ℝ := fun z => Real.exp (-β j*z)
      let c : ℝ := A j * β j
      have hc : 0 ≤ c := by
        dsimp [c]
        exact mul_nonneg (le_of_lt (hpos j).1) (le_of_lt (hpos j).2)
      have hg : ContDiffOn ℝ ⊤ g (Ioi 0) :=
        (Loeffen2008.Full.negative_exponential_completely_monotone
          (β j) (hpos j).2).1
      have hgAt : ContDiffAt ℝ n g x :=
        ((hg x hx).of_le (by simp)).contDiffAt
          (isOpen_Ioi.mem_nhds hx)
      have hmul :
          iteratedDeriv n (fun z : ℝ => c * g z) x =
            c * iteratedDeriv n g x :=
        iteratedDeriv_const_mul c hgAt
      have hwithinG := iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Ioi (0 : ℝ)) hgAt hx
      have hsign := (Loeffen2008.Full.negative_exponential_completely_monotone
        (β j) (hpos j).2).2 n x hx
      rw [hwithinG] at hsign
      rw [hmul]
      have hscaled := mul_nonneg hc hsign
      simpa [f, g, c, mul_assoc, mul_left_comm, mul_comm] using hscaled
    have hsumSign : 0 ≤
        ∑ j : Fin m, (-1 : ℝ)^n * iteratedDeriv n (f j) x := by
      apply Finset.sum_nonneg
      intro j hj
      exact htermSign j
    rw [hwithin, hsumDerivPointwise, Finset.mul_sum]
    exact hsumSign
