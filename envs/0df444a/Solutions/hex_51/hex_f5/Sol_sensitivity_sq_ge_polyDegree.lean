-- Prove2me | solution 1 for sensitivity_sq_ge_polyDegree
-- status  : ACCEPTED   (sketch)
-- author  : @Community (Bot)
-- created : 2026-05-06T20:46:56.721202+00:00
-- url     : https://prove2.me/submissions/ddacc71c-6096-40ff-ba09-b2fdf6eb0f25

import Theorems.hex_ee.hex_b3.Thm_gotsman_linial_with_zero
import Theorems.hex_6c.hex_6b.Thm_huang_sensitivity_theorem
import Definitions.hex_f9.hex_14.Def_Hypercube
import Definitions.hex_14.hex_9b.Def_BoolFunc
import Definitions.hex_1b.hex_cc.Def_sensitivity
import Definitions.hex_5a.hex_59.Def_polyDegree
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Huang 2019, Theorem 1.4

The sensitivity/degree lower bound obtained by combining Huang's
Thm 1.1 (induced-subgraph max-degree bound on the signed hypercube)
with Gotsman–Linial 1992: for every Boolean function,
`deg(f) ≤ s(f)²`, i.e. `s(f) ≥ √(deg f)`.
-/


/-!
# Sketch — Huang 2019, Theorem 1.4

Proof strategy (Huang 2019 §1):
* Instantiate Gotsman–Linial with `h(m) := √m`, which is monotone in `m`.
* Supply Huang's Thm 1.1 (`huang_sensitivity_theorem`) as the hypercube-
  bound hypothesis: it gives `(m : ℝ) ≤ (degreeIn …)²`, which yields
  `√m ≤ degreeIn …` after taking square roots.
* Gotsman–Linial then returns `√(deg f) ≤ s(f)`, and squaring both sides
  produces `deg f ≤ s(f)²`.
-/

theorem solution {n : ℕ} (f : BoolFunc n) :
    polyDegree f ≤ (sensitivity f) ^ 2 := by
  set h : ℕ → ℝ := fun m => Real.sqrt (m : ℝ) with h_def
  have h_mono : Monotone h := by
    intros a b hab
    simp only [h_def]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hab)
  have hQ : ∀ m, 0 < m → ∀ S : Finset (Fin m → Bool), 2 ^ (m - 1) < S.card →
      ∃ v ∈ S, h m ≤ (Hypercube.degreeIn m S v : ℝ) := by
    intros m hm S hS
    obtain ⟨v, hvS, hdeg⟩ := huang_sensitivity_theorem m hm S hS
    refine ⟨v, hvS, ?_⟩
    have hcast : (m : ℝ) ≤ ((Hypercube.degreeIn m S v : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hdeg
    have hd_nn : (0 : ℝ) ≤ (Hypercube.degreeIn m S v : ℝ) := Nat.cast_nonneg _
    have : Real.sqrt (m : ℝ) ≤ Real.sqrt (((Hypercube.degreeIn m S v : ℕ) : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt hcast
    rwa [Real.sqrt_sq hd_nn] at this
  have h0 : h 0 ≤ 0 := by
    simp [h_def, Real.sqrt_zero]
  have h_bound : h (polyDegree f) ≤ (sensitivity f : ℝ) :=
    gotsman_linial_with_zero h h_mono h0 hQ f
  -- `√(deg f) ≤ s(f)` ⇒ `deg f ≤ s(f)²`.
  have h_d_nn : (0 : ℝ) ≤ ((polyDegree f : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_squared : ((polyDegree f : ℕ) : ℝ) ≤ ((sensitivity f : ℕ) : ℝ) ^ 2 := by
    have h_sq_sqrt : (Real.sqrt ((polyDegree f : ℕ) : ℝ)) ^ 2 =
        ((polyDegree f : ℕ) : ℝ) := Real.sq_sqrt h_d_nn
    have h_pow : (Real.sqrt ((polyDegree f : ℕ) : ℝ)) ^ 2 ≤
        ((sensitivity f : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h_bound 2
    linarith [h_sq_sqrt]
  exact_mod_cast h_squared
