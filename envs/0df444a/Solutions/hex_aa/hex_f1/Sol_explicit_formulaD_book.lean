-- Prove2me | solution 1 for explicit_formulaD_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-10T03:19:59.984814+00:00
-- url     : https://prove2.me/submissions/a8a27828-5e88-4db4-ba8a-47ded8a88b2d

import Mathlib
import Definitions.hex_ac.hex_11.Def_Helfgott_DatumTheory

open Complex MeasureTheory Set Filter Asymptotics Metric
open scoped Real Topology ArithmeticFunction.vonMangoldt Interval
open Helfgott

theorem solution :
    ∀ (f : ℂ → ℂ) (B : ℝ → ℝ) (D CR : ℝ), TernaryGoldbach.Explicit.LDatum f B D CR →
      ∀ (φ : ℝ → ℂ) (K c : ℝ), TernaryGoldbach.Explicit.GoodSmoothing φ K c → ∀ x : ℝ, 0 < x →
        ∃ T : ℕ → ℝ, (∀ k : ℕ, T k ∈ Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) ∧
          Filter.Tendsto (fun k => ∑ u ∈ TernaryGoldbach.Explicit.zerosRectD f (T k),
              ((TernaryGoldbach.Explicit.multRectD f (T k) u : ℕ) : ℂ) *
                (mellin φ u * (x : ℂ) ^ u))
            Filter.atTop (𝓝 ((1 / (2 * π) : ℂ) *
              ((∫ y : ℝ, TernaryGoldbach.Explicit.hIntD f φ x (((3 / 2 : ℝ) : ℂ) + y * I)) -
               ∫ y : ℝ, TernaryGoldbach.Explicit.hIntD f φ x (((-1 / 2 : ℝ) : ℂ) + y * I)))) := by
  intro f B D CR hd φ K c hφ x hx
  exact TernaryGoldbach.Explicit.explicit_formulaD hd hφ hx
