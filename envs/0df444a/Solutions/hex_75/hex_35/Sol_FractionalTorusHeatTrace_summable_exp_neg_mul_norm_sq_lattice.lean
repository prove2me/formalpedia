-- Prove2me | solution 1 for FractionalTorusHeatTrace.summable_exp_neg_mul_norm_sq_lattice
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-01T10:00:28.976057+00:00
-- url     : https://prove2.me/submissions/52f3a2d0-e485-4950-8c76-bf8ab7ba944d

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice
import Mathlib.Algebra.Module.ZLattice.Summable

set_option autoImplicit false

open FractionalTorusHeatTrace

theorem solution
    (d : ℕ) (hd : 1 ≤ d)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] [IsZLattice ℝ L]
    (c : ℝ) (hc : 0 < c) :
    Summable (fun v : L =>
      Real.exp (-c * ‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2)) := by
  let _ := hd
  let E := EuclideanSpace ℝ (Fin d)
  have hrank : Module.finrank ℤ L < 2 * (d + 1) := by
    rw [ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
    omega
  have hpow : Summable (fun v : L => ‖(v : E)‖⁻¹ ^ (2 * (d + 1))) :=
    ZLattice.summable_norm_pow_inv L (2 * (d + 1)) hrank
  let C : ℝ := ((d + 1).factorial : ℝ) / c ^ (d + 1)
  have hmul : Summable (fun v : L => C * (‖(v : E)‖⁻¹ ^ (2 * (d + 1)))) := hpow.mul_left C
  let g : L → ℝ := fun v => (if v = 0 then (1 : ℝ) else 0) + C * (‖(v : E)‖⁻¹ ^ (2 * (d + 1)))
  have hzero : Summable (fun v : L => if v = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun v hv => by simp at hv; simp [hv])
  have hg : Summable g := hzero.add hmul
  refine Summable.of_nonneg_of_le (fun v => (Real.exp_pos _).le) (fun v => ?_) hg
  by_cases hv : v = 0
  · subst hv; simp [g]
  · simp only [g, hv, ↓reduceIte, zero_add]
    have hv_norm : 0 < ‖(v : E)‖ := norm_pos_iff.mpr (by simpa using hv)
    have hexp_le : (c * ‖(v : E)‖ ^ 2) ^ (d + 1) / ((d + 1).factorial : ℝ) ≤
        Real.exp (c * ‖(v : E)‖ ^ 2) :=
      Real.pow_div_factorial_le_exp (c * ‖(v : E)‖ ^ 2) (by positivity) (d + 1)
    have hexp_pos : 0 < Real.exp (c * ‖(v : E)‖ ^ 2) := Real.exp_pos _
    rw [show -c * ‖(v : E)‖ ^ 2 = -(c * ‖(v : E)‖ ^ 2) by ring, Real.exp_neg,
      inv_eq_one_div, div_le_iff₀ hexp_pos]
    calc (1 : ℝ)
        = C * ‖(v : E)‖⁻¹ ^ (2 * (d + 1)) * ((c * ‖(v : E)‖ ^ 2) ^ (d + 1) / ((d + 1).factorial : ℝ)) := by
          have hpow_eq : ‖(v : E)‖⁻¹ ^ (2 * (d + 1)) * (‖(v : E)‖ ^ 2) ^ (d + 1) = 1 := by
            rw [inv_pow, ← pow_mul, mul_comm 2 (d + 1), inv_mul_cancel₀ (by positivity)]
          simp only [C, mul_pow]
          calc (1 : ℝ)
              = (((d + 1).factorial : ℝ) / c ^ (d + 1)) * (c ^ (d + 1) / ((d + 1).factorial : ℝ)) *
                  (‖(v : E)‖⁻¹ ^ (2 * (d + 1)) * (‖(v : E)‖ ^ 2) ^ (d + 1)) := by
                rw [hpow_eq, mul_one]
                field_simp
            _ = ((d + 1).factorial : ℝ) / c ^ (d + 1) * ‖(v : E)‖⁻¹ ^ (2 * (d + 1)) *
                  (c ^ (d + 1) * (‖(v : E)‖ ^ 2) ^ (d + 1) / ((d + 1).factorial : ℝ)) := by ring
      _ ≤ C * ‖(v : E)‖⁻¹ ^ (2 * (d + 1)) * Real.exp (c * ‖(v : E)‖ ^ 2) := by
          gcongr
