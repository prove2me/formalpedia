-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mh_coordinate_descent_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:22:17.56976+00:00
-- url     : https://prove2.me/submissions/7bf40b07-af05-452d-8eb2-002df6dafc2c

import Mathlib

theorem solution {X : Type*} (k m N : ℕ) (S : Fin m → X)
    (y : Fin m → Fin k → Bool) (h : Fin N → X × Fin k → ℝ)
    (hh : ∀ j z, h j z = 1 ∨ h j z = -1) (α : Fin N → ℝ) (j0 : Fin N) :
    (∀ η : ℝ, (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, (α j + η * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j (S i, l)))) =
      (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = 1 then 1 else 0)) * Real.exp (-η) + (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = -1 then 1 else 0)) * Real.exp η) ∧
    (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))) = (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = 1 then 1 else 0)) + (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = -1 then 1 else 0)) ∧
    (0 < (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = 1 then 1 else 0)) → 0 < (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = -1 then 1 else 0)) →
      (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, (α j + ((1 / 2) * Real.log ((∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = 1 then 1 else 0)) / (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = -1 then 1 else 0)))) * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j (S i, l)))) = 2 * Real.sqrt ((∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = 1 then 1 else 0)) * (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = -1 then 1 else 0))) ∧
      (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, (α j + ((1 / 2) * Real.log ((∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = 1 then 1 else 0)) / (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = -1 then 1 else 0)))) * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j (S i, l)))) = (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))) * (2 * Real.sqrt (((∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = -1 then 1 else 0)) / (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))))) * (1 - ((∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = -1 then 1 else 0)) / (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))))))) ∧
      ∀ η : ℝ, (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, (α j + ((1 / 2) * Real.log ((∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = 1 then 1 else 0)) / (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = -1 then 1 else 0)))) * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j (S i, l)))) ≤ (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, (α j + η * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j (S i, l))))) := by
  set F0 := (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))) with hF0
  set Wc := (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = 1 then 1 else 0)) with hWcd
  set We := (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = -1 then 1 else 0)) with hWed
  have hlin : ∀ (η : ℝ) (z : X × Fin k),
      ∑ j, (α j + η * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j z =
        ∑ j, α j * h j z + η * h j0 z := by
    intro η z
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j0]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ j0) h
  have hterm : ∀ (η : ℝ) (i : Fin m) (l : Fin k),
      Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, (α j + η * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j (S i, l))) =
      Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = 1 then 1 else 0) * Real.exp (-η) +
      Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * (if (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) = -1 then 1 else 0) * Real.exp η := by
    intro η i l
    rw [hlin]
    have hsplit : Real.exp (-((if y i l then (1 : ℝ) else -1) * (∑ j, α j * h j (S i, l) + η * h j0 (S i, l)))) =
        Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * Real.exp (-η * ((if y i l then (1 : ℝ) else -1) * h j0 (S i, l))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    rcases hh j0 (S i, l) with h1 | h1 <;> cases y i l <;> simp [h1] <;> norm_num
  have hstep : ∀ η : ℝ, (∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, (α j + η * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j (S i, l)))) = Wc * Real.exp (-η) + We * Real.exp η := by
    intro η
    simp only [hterm, hWcd, hWed, Finset.sum_mul, ← Finset.sum_add_distrib]
  have hsum : F0 = Wc + We := by
    have := hstep 0
    simp only [zero_mul, add_zero, neg_zero, Real.exp_zero, mul_one] at this
    rw [hF0, ← this]
  refine ⟨hstep, hsum, fun hc he => ?_⟩
  set s := Real.sqrt Wc
  set r := Real.sqrt We
  have hs : 0 < s := Real.sqrt_pos.2 hc
  have hr : 0 < r := Real.sqrt_pos.2 he
  have hss : s ^ 2 = Wc := Real.sq_sqrt hc.le
  have hrr : r ^ 2 = We := Real.sq_sqrt he.le
  set η0 := (1 / 2) * Real.log (Wc / We)
  have he1 : Real.exp η0 = s / r := by
    have : η0 = Real.log (Wc / We) / 2 := by simp only [η0]; ring
    rw [this, ← Real.log_sqrt (div_pos hc he).le, Real.exp_log (Real.sqrt_pos.2 (div_pos hc he)),
      Real.sqrt_div' _ he.le]
  have hem1 : Real.exp (-η0) = r / s := by rw [Real.exp_neg, he1, inv_div]
  have hmin : Wc * Real.exp (-η0) + We * Real.exp η0 = 2 * Real.sqrt (Wc * We) := by
    rw [he1, hem1, Real.sqrt_mul hc.le, ← hss, ← hrr, Real.sqrt_sq hs.le, Real.sqrt_sq hr.le]
    field_simp
    ring
  have hF0pos : 0 < F0 := by rw [hsum]; linarith
  refine ⟨by rw [hstep, hmin], ?_, fun η => ?_⟩
  · rw [hstep, hmin]
    have h1 : We / F0 * (1 - We / F0) = (Wc * We) / F0 ^ 2 := by
      rw [hsum]; field_simp; ring
    rw [h1, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hF0pos.le]
    field_simp
  · rw [hstep, hstep, hmin, Real.sqrt_mul hc.le]
    have hsq : 0 ≤ (s * Real.exp (-η / 2) - r * Real.exp (η / 2)) ^ 2 := sq_nonneg _
    have e1 : Real.exp (-η) = Real.exp (-η / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    have e2 : Real.exp η = Real.exp (η / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    have e3 : Real.exp (-η / 2) * Real.exp (η / 2) = 1 := by rw [← Real.exp_add]; ring_nf; simp
    rw [e1, e2, ← hss, ← hrr, Real.sqrt_sq hs.le, Real.sqrt_sq hr.le]
    have e4 : s * Real.exp (-η / 2) * (r * Real.exp (η / 2)) = s * r := by
      rw [mul_mul_mul_comm, e3, mul_one]
    nlinarith [hsq, e4]
