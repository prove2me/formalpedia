-- Prove2me | solution 1 for Kyprianou.Ch05.polarPackingBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-28T14:58:33.536754+00:00
-- url     : https://prove2.me/submissions/80d531e3-5842-4694-b0ec-5cbdcb378272

import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.Floor.Semiring
set_option autoImplicit false

theorem solution
    (h : ℝ → ℝ) (c ε M u r : ℝ)
    (hc : 0 < c) (hε : 0 < ε) (hu : 0 < u)
    (h0 : c ≤ h 0) (hr : c ≤ h r)
    (hprod : ∀ x y : ℝ, h x * h y ≤ h (x+y))
    (hgap : ∀ x : ℝ, |x| < ε → c*c ≤ h x → c ≤ h x)
    (hpack : ∀ n : ℕ, (∀ j : ℕ, j < n → c ≤ h ((j : ℝ)*r)) →
      (n : ℝ)*u ≤ M) :
    ε*u ≤ M*|r| := by
  rcases eq_or_ne r 0 with hr0 | hr0
  · -- r = 0: every multiple of r is 0, so hpack gives n*u ≤ M for every n, impossible.
    exfalso
    subst hr0
    obtain ⟨n, hn⟩ := Archimedean.arch M hu
    have h1 := hpack (n + 1) (fun j _ => by simpa using h0)
    have h2 : M ≤ (n : ℝ) * u := by simpa [nsmul_eq_mul] using hn
    push_cast at h1
    nlinarith
  · set a := |r| with ha
    have hapos : 0 < a := abs_pos.mpr hr0
    -- Every multiple j*r with j*|r| < ε stays above the threshold c.
    have key : ∀ j : ℕ, (j : ℝ) * a < ε → c ≤ h ((j : ℝ) * r) := by
      intro j
      induction j with
      | zero => intro _; simpa using h0
      | succ j ih =>
        intro hj
        have hj' : (j : ℝ) * a < ε := by
          have : (j : ℝ) * a ≤ ((j + 1 : ℕ) : ℝ) * a := by
            apply mul_le_mul_of_nonneg_right _ hapos.le
            exact_mod_cast Nat.le_succ j
          linarith
        have hjr := ih hj'
        have hmul : c * c ≤ h ((j : ℝ) * r) * h r :=
          mul_le_mul hjr hr hc.le (le_trans hc.le hjr)
        have hsum : h ((j : ℝ) * r) * h r ≤ h ((j : ℝ) * r + r) := hprod _ _
        have heq : ((j + 1 : ℕ) : ℝ) * r = (j : ℝ) * r + r := by push_cast; ring
        have habs : |((j + 1 : ℕ) : ℝ) * r| < ε := by
          rw [abs_mul, Nat.abs_cast]; simpa [ha] using hj
        apply hgap _ habs
        rw [heq]; linarith
    -- Take n = ⌈ε / |r|⌉₊: all j < n satisfy j*|r| < ε.
    set n := ⌈ε / a⌉₊ with hn
    have hpackn : (n : ℝ) * u ≤ M := by
      apply hpack n
      intro j hj
      apply key j
      have : (j : ℝ) < ε / a := Nat.lt_ceil.mp hj
      rwa [lt_div_iff₀ hapos] at this
    have hle : ε / a ≤ n := Nat.le_ceil _
    have hle' : ε ≤ (n : ℝ) * a := by rwa [div_le_iff₀ hapos] at hle
    calc ε * u ≤ ((n : ℝ) * a) * u := mul_le_mul_of_nonneg_right hle' hu.le
      _ = ((n : ℝ) * u) * a := by ring
      _ ≤ M * a := mul_le_mul_of_nonneg_right hpackn hapos.le
