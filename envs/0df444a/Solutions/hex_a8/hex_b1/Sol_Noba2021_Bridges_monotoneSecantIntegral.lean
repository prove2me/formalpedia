-- Prove2me | solution 1 for Noba2021.Bridges.monotoneSecantIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:00:32.03187+00:00
-- url     : https://prove2.me/submissions/0a7f0b1d-9b41-4865-b80b-ebb2cc551dd2

import Theorems.hex_60.hex_c4.Thm_Noba2021_Bridges_secantSandwichUnique
import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (F f : ℝ → ℝ) (x y : ℝ) (hxy : x ≤ y) (hf : Monotone f)
    (hF : ∀ a ∈ Icc x y, ∀ b ∈ Icc x y, a ≤ b →
      (b-a)*f a ≤ F b-F a ∧ F b-F a ≤ (b-a)*f b) :
    F y-F x = ∫ u in x..y, f u := by
  let G (z : ℝ) := ∫ u in x..z, f u
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := (hf.monotoneOn _).intervalIntegrable
  have hG (a : ℝ) (_ : a ∈ Icc x y) (b : ℝ) (_ : b ∈ Icc x y) (hab : a ≤ b) :
      (b-a)*f a ≤ G b-G a ∧ G b-G a ≤ (b-a)*f b := by
    change (b-a)*f a ≤ (∫ u in x..b, f u) - (∫ u in x..a, f u) ∧
      (∫ u in x..b, f u) - (∫ u in x..a, f u) ≤ (b-a)*f b
    rw [intervalIntegral.integral_interval_sub_left (hi x b) (hi x a)]
    constructor
    · have h := intervalIntegral.integral_mono_on hab
        (intervalIntegrable_const (c := f a)) (hi a b) (fun u hu => hf hu.1)
      simpa only [intervalIntegral.integral_const,smul_eq_mul] using h
    · have h := intervalIntegral.integral_mono_on hab
        (hi a b) (intervalIntegrable_const (c := f b)) (fun u hu => hf hu.2)
      simpa only [intervalIntegral.integral_const,smul_eq_mul] using h
  have H := Noba2021.Bridges.secantSandwichUnique F G f x y hxy hF hG
  simpa only [G,intervalIntegral.integral_same,sub_zero] using H
