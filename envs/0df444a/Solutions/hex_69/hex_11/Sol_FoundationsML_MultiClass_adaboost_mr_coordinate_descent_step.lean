-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mr_coordinate_descent_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:19:42.223967+00:00
-- url     : https://prove2.me/submissions/8190d965-a3f6-4a65-ad2b-5bca103da678

import Mathlib

theorem solution {X : Type*} (k m N : ℕ)
    (S : Fin m → X × Fin k) (h : Fin N → X × Fin k → ℝ)
    (hh : ∀ j z, h j z = 1 ∨ h j z = -1) (α : Fin N → ℝ) (j0 : Fin N)
    (hWp : 0 < ∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
      Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
        (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = 2 then 1 else 0))
    (hWm : 0 < ∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
      Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
        (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = -2 then 1 else 0)) :
    (∀ η : ℝ, (∑ i, ∑ l ∈ Finset.univ.erase (S i).2, Real.exp
        (-((∑ j, (α j + η * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j ((S i).1, (S i).2)) -
          ∑ j, (α j + η * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j ((S i).1, l)))) =
      (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
        Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l)))) +
      (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
        Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
          (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = 2 then 1 else 0)) *
        (Real.exp (-2 * η) - 1) +
      (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
        Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
          (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = -2 then 1 else 0)) *
        (Real.exp (2 * η) - 1)) ∧
    ∀ η : ℝ,
      (∑ i, ∑ l ∈ Finset.univ.erase (S i).2, Real.exp
        (-((∑ j, (α j + ((1 / 4) * Real.log
            ((∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
              Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
                (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = 2 then 1 else 0)) /
             (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
              Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
                (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = -2 then 1 else 0)))) *
              (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j ((S i).1, (S i).2)) -
          ∑ j, (α j + ((1 / 4) * Real.log
            ((∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
              Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
                (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = 2 then 1 else 0)) /
             (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
              Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
                (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = -2 then 1 else 0)))) *
              (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j ((S i).1, l)))) =
      (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
        Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l)))) -
        (Real.sqrt (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
          Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
            (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = 2 then 1 else 0)) -
         Real.sqrt (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
          Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
            (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = -2 then 1 else 0))) ^ 2 ∧
      (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
        Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l)))) -
        (Real.sqrt (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
          Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
            (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = 2 then 1 else 0)) -
         Real.sqrt (∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
          Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
            (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = -2 then 1 else 0))) ^ 2 ≤
      (∑ i, ∑ l ∈ Finset.univ.erase (S i).2, Real.exp
        (-((∑ j, (α j + η * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j ((S i).1, (S i).2)) -
          ∑ j, (α j + η * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j ((S i).1, l)))) := by
  set F0 := ∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
    Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) with hF0
  set Wp := ∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
    Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
      (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = 2 then 1 else 0) with hWpd
  set Wm := ∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
    Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) *
      (if h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l) = -2 then 1 else 0) with hWmd
  have hlin : ∀ (η : ℝ) (z : X × Fin k),
      ∑ j, (α j + η * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j z = ∑ j, α j * h j z + η * h j0 z := by
    intro η z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j0]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ j0) h
  have hstep : ∀ η : ℝ, (∑ i, ∑ l ∈ Finset.univ.erase (S i).2, Real.exp
        (-((∑ j, (α j + η * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j ((S i).1, (S i).2)) -
          ∑ j, (α j + η * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j ((S i).1, l)))) =
      F0 + Wp * (Real.exp (-2 * η) - 1) + Wm * (Real.exp (2 * η) - 1) := by
    intro η
    rw [hF0, hWpd, hWmd, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hlin, hlin]
    set w := Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l)))
    have hsplit : Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2) + η * h j0 ((S i).1, (S i).2)) -
        (∑ j, α j * h j ((S i).1, l) + η * h j0 ((S i).1, l)))) =
        w * Real.exp (-η * (h j0 ((S i).1, (S i).2) - h j0 ((S i).1, l))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    rcases hh j0 ((S i).1, (S i).2) with h1 | h1 <;> rcases hh j0 ((S i).1, l) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
    · ring_nf
    · ring_nf
  refine ⟨hstep, fun η => ?_⟩
  set s := Real.sqrt Wp
  set r := Real.sqrt Wm
  have hs : 0 < s := Real.sqrt_pos.2 hWp
  have hr : 0 < r := Real.sqrt_pos.2 hWm
  have hss : s ^ 2 = Wp := Real.sq_sqrt hWp.le
  have hrr : r ^ 2 = Wm := Real.sq_sqrt hWm.le
  set η0 := (1 / 4) * Real.log (Wp / Wm)
  have he2 : Real.exp (2 * η0) = s / r := by
    have : 2 * η0 = Real.log (Wp / Wm) / 2 := by simp only [η0]; ring
    rw [this, ← Real.log_sqrt (div_pos hWp hWm).le, Real.exp_log (Real.sqrt_pos.2 (div_pos hWp hWm)),
      Real.sqrt_div' _ hWm.le]
  have hem2 : Real.exp (-2 * η0) = r / s := by
    rw [show -2 * η0 = -(2 * η0) by ring, Real.exp_neg, he2, inv_div]
  constructor
  · rw [hstep, he2, hem2, ← hss, ← hrr]
    field_simp
    ring
  · rw [hstep]
    have hsq : 0 ≤ (s * Real.exp (-η) - r * Real.exp η) ^ 2 := sq_nonneg _
    have e1 : Real.exp (-2 * η) = Real.exp (-η) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    have e2 : Real.exp (2 * η) = Real.exp η ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    have e3 : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
    rw [e1, e2, ← hss, ← hrr]
    nlinarith [e3]
