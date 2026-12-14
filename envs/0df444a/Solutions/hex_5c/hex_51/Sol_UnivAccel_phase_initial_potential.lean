-- Prove2me | solution 1 for UnivAccel.phase_initial_potential
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:47.340245+00:00
-- url     : https://prove2.me/submissions/30335250-3310-4109-b62b-cc1c0436693f

import Mathlib
import Definitions.hex_5b.hex_fd.Def_UnivAccel_regObj

open UnivAccel Filter
open scoped Topology

theorem solution {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ)
    (xstar a z : EuclideanSpace ℝ (Fin n))
    (hconv : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f) (hmin : ∀ y, f xstar ≤ f y)
    (hμ : 0 < μ) (hz : ∀ y, regObj f μ a z ≤ regObj f μ a y) :
    μ / 2 * ‖a - z‖ ^ 2 ≤ regObj f μ a a - regObj f μ a z ∧
    regObj f μ a a - regObj f μ a z + 1 / 2 * ‖Real.sqrt μ • (a - z)‖ ^ 2
      ≤ 2 * (regObj f μ a a - regObj f μ a z) ∧
    2 * (regObj f μ a a - regObj f μ a z) ≤ 2 * (f a - f xstar) ∧
    (∀ R : ℝ, 0 < R → μ = (f a - f xstar) / R ^ 2 → 2 * (f a - f xstar) = 2 * μ * R ^ 2) := by
  let q := μ / 2 * ‖a - z‖ ^ 2
  have ha : regObj f μ a a = f a := by simp [regObj]
  have hza : regObj f μ a z = f z + q := by rw [regObj, norm_sub_rev z a]
  have hgap : q ≤ regObj f μ a a - regObj f μ a z := by
    have hc : Continuous (fun t : ℝ => (1 - t) * q) := by fun_prop
    have hlim : Tendsto (fun t : ℝ => (1 - t) * q) (𝓝[>] 0) (𝓝 q) := by
      simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have ht' := sub_nonneg.mpr ht.2.le
    have hseg := hconv.2 (Set.mem_univ z) (Set.mem_univ a) ht' ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hseg
    have hy : (1 - t) • z + t • a - a = (1 - t) • (z - a) := by
      rw [smul_sub, sub_smul (1 : ℝ) t a, one_smul]
      abel
    have hopt := hz ((1 - t) • z + t • a)
    rw [hza, regObj, hy, norm_smul, Real.norm_of_nonneg ht', mul_pow, norm_sub_rev z a] at hopt
    apply le_of_mul_le_mul_left _ ht.1
    rw [ha, hza]
    unfold q at hopt ⊢
    linarith only [hseg, hopt]
  refine ⟨hgap, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg μ), mul_pow, Real.sq_sqrt hμ.le]
    unfold q at hgap
    linarith only [hgap]
  · have hq : 0 ≤ q := by unfold q; positivity
    rw [ha, hza]
    linarith only [hmin z, hq]
  · intro R hR heq
    rw [mul_assoc, (eq_div_iff (pow_ne_zero 2 hR.ne')).mp heq]
