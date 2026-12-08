-- Prove2me | solution 1 for BOLDSelect.Balance.root_stability_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T16:49:53.02507+00:00
-- url     : https://prove2.me/submissions/506b9b00-e40b-4649-8dfe-82348edd2d19

import Theorems.hex_64.hex_cc.Thm_BOLDSelect_Balance_gammaRate_poisson

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma rs_wavg (a b a' b' p q p' q' : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (haa : a ≤ a') (hbb : b ≤ b') :
    |(a' * p' + b' * q') / (a' + b') - (a * p + b * q) / (a + b)| ≤
      max |p' - p| |q' - q| + ((a' - a) + (b' - b)) / (a + b) * |p - q| := by
  have hab' : 0 < a' + b' := by linarith
  have e1 : (a' * p' + b' * q') / (a' + b') - (a' * p + b' * q) / (a' + b') =
      (a' * (p' - p) + b' * (q' - q)) / (a' + b') := by field_simp; ring
  have e2 : (a' * p + b' * q) / (a' + b') - (a * p + b * q) / (a + b) =
      (a' * b - a * b') * (p - q) / ((a + b) * (a' + b')) := by field_simp; ring
  have t1 : |(a' * (p' - p) + b' * (q' - q)) / (a' + b')| ≤ max |p' - p| |q' - q| := by
    rw [abs_div, abs_of_pos hab', div_le_iff₀ hab']
    have h1 : |a' * (p' - p)| ≤ a' * max |p' - p| |q' - q| := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
    have h2 : |b' * (q' - q)| ≤ b' * max |p' - p| |q' - q| := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
    calc |a' * (p' - p) + b' * (q' - q)| ≤ |a' * (p' - p)| + |b' * (q' - q)| := abs_add_le _ _
      _ ≤ _ := by nlinarith
  have t2 : |(a' * b - a * b') * (p - q) / ((a + b) * (a' + b'))| ≤
      ((a' - a) + (b' - b)) / (a + b) * |p - q| := by
    have hk : |a' * b - a * b'| ≤ ((a' - a) + (b' - b)) * (a' + b') := by
      have e : a' * b - a * b' = (a' - a) * b - a * (b' - b) := by ring
      rw [e, abs_le]
      constructor <;> nlinarith
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hab hab'), div_le_iff₀ (mul_pos hab hab')]
    have hpq := abs_nonneg (p - q)
    have : ((a' - a) + (b' - b)) / (a + b) * |p - q| * ((a + b) * (a' + b')) =
        ((a' - a) + (b' - b)) * (a' + b') * |p - q| := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right hk hpq
  calc _ = |(a' * (p' - p) + b' * (q' - q)) / (a' + b') +
        (a' * b - a * b') * (p - q) / ((a + b) * (a' + b'))| := by rw [← e1, ← e2]; ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add t1 t2)

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N N' : Fin M → ℕ) (θ θ' : Fin M → ℝ) (x y : Fin M)
    (hθx : 0 < θ x) (hθy : 0 < θ y) (hθx' : 0 < θ' x) (hθy' : 0 < θ' y)
    (hN : 0 < N x + N y) (hNx : N x ≤ N' x) (hNy : N y ≤ N' y) :
    |Real.log (root Fam N' θ' x y) - Real.log (root Fam N θ x y)| ≤
      max |Real.log (θ' x) - Real.log (θ x)| |Real.log (θ' y) - Real.log (θ y)| +
        (((N' x : ℝ) - N x) + ((N' y : ℝ) - N y)) / ((N x : ℝ) + N y) *
          |Real.log (θ x) - Real.log (θ y)| := by
  have hN' : 0 < N' x + N' y := by omega
  rw [(gammaRate_poisson Fam hFam N θ x y hθx hθy hN _ rfl).1,
    (gammaRate_poisson Fam hFam N' θ' x y hθx' hθy' hN' _ rfl).1, Real.log_exp, Real.log_exp]
  have hAB : (0 : ℝ) < (N x : ℝ) + N y := by exact_mod_cast hN
  have := rs_wavg (N x : ℝ) (N y : ℝ) (N' x : ℝ) (N' y : ℝ) (Real.log (θ x)) (Real.log (θ y))
    (Real.log (θ' x)) (Real.log (θ' y)) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAB
    (by exact_mod_cast hNx) (by exact_mod_cast hNy)
  exact this


