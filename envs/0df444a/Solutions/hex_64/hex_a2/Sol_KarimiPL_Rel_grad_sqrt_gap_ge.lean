-- Prove2me | solution 1 for KarimiPL.Rel.grad_sqrt_gap_ge
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:22:01.210158+00:00
-- url     : https://prove2.me/submissions/370b302e-5508-4ee2-8419-64dbbb705405

import Mathlib
import Definitions.hex_e2.hex_77.Def_ShiOptrates_FunctionClass
import Definitions.hex_95.hex_4b.Def_KarimiPL_Rel_Conditions

open KarimiPL.Rel

theorem solution {d : ℕ} (f : E d → ℝ) (hdiff : Differentiable ℝ f)
    (xstar : E d) (hxstar : ∀ y, f xstar ≤ f y)
    (μ : ℝ) (hμ : 0 < μ) (hPL : ShiOptRates.PolyakLojasiewicz f (gradient f) μ (f xstar))
    (x : E d) (hx : x ∉ solSet f) :
    Real.sqrt (μ / 2) ≤ ‖gradient (fun y => Real.sqrt (f y - f xstar)) x‖ := by
  have hne : f xstar ≠ f x := by
    intro heq
    apply hx
    intro y
    exact (le_of_eq heq.symm).trans (hxstar y)
  have hgap : 0 < f x - f xstar :=
    sub_pos.mpr (lt_of_le_of_ne (hxstar x) hne)
  have hspos : 0 < Real.sqrt (f x - f xstar) := Real.sqrt_pos.mpr hgap
  have hdenpos : 0 < 2 * Real.sqrt (f x - f xstar) := mul_pos (by norm_num) hspos
  have hcpos : 0 < 1 / (2 * Real.sqrt (f x - f xstar)) := one_div_pos.mpr hdenpos
  have hfd := ((hdiff x).hasFDerivAt.sub_const (f xstar)).sqrt (ne_of_gt hgap)
  have hgrad : gradient (fun y => Real.sqrt (f y - f xstar)) x =
      (1 / (2 * Real.sqrt (f x - f xstar))) • gradient f x := by
    simp only [gradient, hfd.fderiv, map_smul]
  have hsquare :
      (Real.sqrt (μ / 2) * (2 * Real.sqrt (f x - f xstar))) ^ 2 =
        2 * μ * (f x - f xstar) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hgap.le]
    ring
  have hprod : Real.sqrt (μ / 2) * (2 * Real.sqrt (f x - f xstar)) ≤
      ‖gradient f x‖ := by
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hdenpos.le) (norm_nonneg _)).mp
    rw [hsquare]
    exact hPL x
  rw [hgrad, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
  calc
    Real.sqrt (μ / 2) ≤ ‖gradient f x‖ / (2 * Real.sqrt (f x - f xstar)) :=
      (le_div_iff₀ hdenpos).2 hprod
    _ = (1 / (2 * Real.sqrt (f x - f xstar))) * ‖gradient f x‖ := by ring
