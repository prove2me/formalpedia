-- Prove2me | solution 1 for Sublemma.MO.mo_124111
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:59:43.38687+00:00
-- url     : https://prove2.me/submissions/4f69a431-167b-44ef-9e64-5d9f637eba0c

import Mathlib

set_option autoImplicit false

namespace OMA.P124111

open Polynomial

theorem ev3 (p : ℝ[X]) (hm : p.Monic) (hd : p.natDegree = 3) (x : ℝ) :
    p.eval x = x ^ 3 + p.coeff 2 * x ^ 2 + p.coeff 1 * x + p.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range, hd]
  have h3 : p.coeff 3 = 1 := by have := hm.coeff_natDegree; rwa [hd] at this
  simp [Finset.sum_range_succ, h3]
  ring

theorem ev2 (p : ℝ[X]) (hm : p.Monic) (hd : p.natDegree = 2) (x : ℝ) :
    p.eval x = x ^ 2 + p.coeff 1 * x + p.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range, hd]
  have h3 : p.coeff 2 = 1 := by have := hm.coeff_natDegree; rwa [hd] at this
  simp [Finset.sum_range_succ, h3]
  ring

theorem ev1 (p : ℝ[X]) (hm : p.Monic) (hd : p.natDegree = 1) (x : ℝ) :
    p.eval x = x + p.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range, hd]
  have h3 : p.coeff 1 = 1 := by have := hm.coeff_natDegree; rwa [hd] at this
  simp [Finset.sum_range_succ, h3]
  ring

end OMA.P124111

open OMA.P124111 in
theorem solution : ∀ n ∈ ({1, 2, 3} : Finset ℕ), ∀ p : Polynomial ℝ, p.Monic → p.natDegree = n →
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, (1 / 2 : ℝ) ^ (n - 1) ≤ |p.eval x| := by
  intro n hn p hm hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · by_contra hcon
    push_neg at hcon
    have h1 := hcon 1 ⟨by norm_num, le_rfl⟩
    have h2 := hcon (-1) ⟨le_rfl, by norm_num⟩
    rw [ev1 p hm hd] at h1 h2
    simp at h1 h2
    rw [abs_lt] at h1 h2
    linarith [h1.1, h1.2, h2.1, h2.2]
  · by_contra hcon
    push_neg at hcon
    have h1 := hcon 1 ⟨by norm_num, le_rfl⟩
    have h2 := hcon 0 ⟨by norm_num, by norm_num⟩
    have h3 := hcon (-1) ⟨le_rfl, by norm_num⟩
    rw [ev2 p hm hd] at h1 h2 h3
    norm_num at h1 h2 h3
    rw [abs_lt] at h1 h2 h3
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · by_contra hcon
    push_neg at hcon
    have h1 := hcon 1 ⟨by norm_num, le_rfl⟩
    have h2 := hcon (1 / 2) ⟨by norm_num, by norm_num⟩
    have h3 := hcon (-1 / 2) ⟨by norm_num, by norm_num⟩
    have h4 := hcon (-1) ⟨le_rfl, by norm_num⟩
    rw [ev3 p hm hd] at h1 h2 h3 h4
    norm_num at h1 h2 h3 h4
    rw [abs_lt] at h1 h2 h3 h4
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
