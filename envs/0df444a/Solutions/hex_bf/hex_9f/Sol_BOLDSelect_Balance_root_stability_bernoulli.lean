-- Prove2me | solution 1 for BOLDSelect.Balance.root_stability_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T16:51:54.935973+00:00
-- url     : https://prove2.me/submissions/d5b853a1-2d92-408a-bfb7-4a65700d5d81

import Theorems.hex_bd.hex_a1.Thm_BOLDSelect_Balance_root_bernoulli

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

lemma rs_logit (L : ℝ) : Real.log ((1 / (1 + Real.exp (-L))) / (1 - 1 / (1 + Real.exp (-L)))) = L := by
  have he : 0 < Real.exp (-L) := Real.exp_pos _
  have hd : 0 < 1 + Real.exp (-L) := by linarith
  have h1 : (1 / (1 + Real.exp (-L))) / (1 - 1 / (1 + Real.exp (-L))) = Real.exp L := by
    have hm : Real.exp (-L) * Real.exp L = 1 := by rw [← Real.exp_add]; simp
    have hlt : 1 / (1 + Real.exp (-L)) < 1 := by rw [div_lt_one hd]; linarith
    have hne : 1 - 1 / (1 + Real.exp (-L)) ≠ 0 := (show (0 : ℝ) < 1 - 1 / (1 + Real.exp (-L)) by linarith).ne'
    rw [div_eq_iff hne]
    field_simp
    linear_combination -hm
  rw [h1, Real.log_exp]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N N' : Fin M → ℕ) (θ θ' : Fin M → ℝ) (x y : Fin M)
    (hθx : 0 < θ x ∧ θ x < 1) (hθy : 0 < θ y ∧ θ y < 1)
    (hθx' : 0 < θ' x ∧ θ' x < 1) (hθy' : 0 < θ' y ∧ θ' y < 1)
    (hx : 0 < N x) (hy : 0 < N y) (hNx : N x ≤ N' x) (hNy : N y ≤ N' y) :
    |Real.log (root Fam N' θ' x y / (1 - root Fam N' θ' x y)) -
        Real.log (root Fam N θ x y / (1 - root Fam N θ x y))| ≤
      max |Real.log (θ' x / (1 - θ' x)) - Real.log (θ x / (1 - θ x))|
          |Real.log (θ' y / (1 - θ' y)) - Real.log (θ y / (1 - θ y))| +
        (((N' x : ℝ) - N x) + ((N' y : ℝ) - N y)) / ((N x : ℝ) + N y) *
          |Real.log (θ x / (1 - θ x)) - Real.log (θ y / (1 - θ y))| := by
  rw [root_bernoulli Fam hFam N θ x y hx hy hθx hθy,
    root_bernoulli Fam hFam N' θ' x y (by omega) (by omega) hθx' hθy', rs_logit, rs_logit]
  have hl : ∀ t : ℝ, 0 < t ∧ t < 1 → Real.log (t / (1 - t)) = Real.log t - Real.log (1 - t) :=
    fun t ht => Real.log_div ht.1.ne' (by linarith [ht.2])
  rw [hl _ hθx, hl _ hθy, hl _ hθx', hl _ hθy']
  have hAB : (0 : ℝ) < (N x : ℝ) + N y := by
    have : (0 : ℝ) < N x := by exact_mod_cast hx
    have : (0 : ℝ) ≤ N y := Nat.cast_nonneg _
    linarith
  exact rs_wavg (N x : ℝ) (N y : ℝ) (N' x : ℝ) (N' y : ℝ) _ _ _ _ (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hAB (by exact_mod_cast hNx) (by exact_mod_cast hNy)


