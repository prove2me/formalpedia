-- Prove2me | solution 1 for KarimiPL.Rel.pl_of_eb
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:20:22.445942+00:00
-- url     : https://prove2.me/submissions/1108fb7f-5786-4d84-a589-2acf2e201490

import Mathlib
import Definitions.hex_e2.hex_77.Def_ShiOptrates_FunctionClass
import Definitions.hex_95.hex_4b.Def_KarimiPL_Rel_Conditions
import Theorems.hex_22.hex_b6.Thm_KarimiPL_GD_quadUpper_of_lipschitz

open KarimiPL.Rel

theorem solution {d : ℕ} (f : E d → ℝ) (hdiff : Differentiable ℝ f)
    (L : ℝ) (hL : 0 < L) (hLip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (xstar : E d) (hxstar : ∀ y, f xstar ≤ f y)
    (p : E d → E d) (hp : IsProjSel f p)
    (μ : ℝ) (hμ : 0 < μ) (hEB : EB f p μ) :
    ShiOptRates.PolyakLojasiewicz f (gradient f) (μ ^ 2 / L) (f xstar) := by
  intro x
  have hminp : ∀ y, f (p x) ≤ f y := (hp x).1
  have hvalue : f (p x) = f xstar :=
    le_antisymm (hminp xstar) (hxstar (p x))
  have hlocal : IsLocalMin f (p x) := Filter.Eventually.of_forall hminp
  have hgrad0 : gradient f (p x) = 0 := by
    simp only [gradient, hlocal.fderiv_eq_zero, map_zero]
  have hu := KarimiPL.GD.quadUpper_of_lipschitz f hdiff L hLip (p x) x
  rw [hgrad0, inner_zero_left, add_zero, hvalue, norm_sub_rev x (p x)] at hu
  have hgap : f x - f xstar ≤ L / 2 * ‖p x - x‖ ^ 2 := by linarith
  have hebsq : μ ^ 2 * ‖p x - x‖ ^ 2 ≤ ‖gradient f x‖ ^ 2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (mul_nonneg hμ.le (norm_nonneg _)) (norm_nonneg _)).2 (hEB x)
  calc
    2 * (μ ^ 2 / L) * (f x - f xstar)
        ≤ 2 * (μ ^ 2 / L) * (L / 2 * ‖p x - x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hgap (by positivity)
    _ = μ ^ 2 * ‖p x - x‖ ^ 2 := by field_simp [ne_of_gt hL] <;> ring
    _ ≤ ‖gradient f x‖ ^ 2 := hebsq
