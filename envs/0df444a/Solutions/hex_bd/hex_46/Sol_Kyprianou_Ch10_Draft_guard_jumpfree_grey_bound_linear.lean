-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_jumpfree_grey_bound_linear
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T09:53:05.180773+00:00
-- url     : https://prove2.me/submissions/d0c559eb-5f0c-4850-8a3d-ddb22eafda78

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (d : ℝ) (v : ℝ≥0) (theta : ℝ≥0), theta ≤ 1 →
      |Kyprianou.Ch10.Mechanism.psi
          (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism 0 d v) theta|
        ≤ (theta : ℝ) * (|d| + (v : ℝ)) := by
  intro d v theta hθ
  have hθr : (0 : ℝ) ≤ (theta : ℝ) := NNReal.coe_nonneg theta
  have hθr1 : (theta : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hθ
  have hv : (0 : ℝ) ≤ (v : ℝ) := NNReal.coe_nonneg v
  have hpsi : Kyprianou.Ch10.Mechanism.psi
      (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism 0 d v) theta
      = (theta : ℝ) * (-d + (v : ℝ) * (theta : ℝ) / 2) := by
    have hj : (∫ z : ℝ≥0, Kyprianou.Ch10.Mechanism.jumpIntegrand theta z ∂
        (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism 0 d v).jumps) = 0 := by
      simp [Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism]
    simp only [Kyprianou.Ch10.Mechanism.psi]
    rw [hj]
    simp [Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism]
    ring
  rw [hpsi]
  have hA : (0 : ℝ) ≤ (v : ℝ) * (theta : ℝ) / 2 := by
    have h1 : (0 : ℝ) ≤ (v : ℝ) * (theta : ℝ) := mul_nonneg hv hθr
    exact div_nonneg h1 (by norm_num)
  have habs : |-d + (v : ℝ) * (theta : ℝ) / 2| ≤ |d| + (v : ℝ) * (theta : ℝ) / 2 := by
    rw [abs_le]
    constructor
    · have h1 : d ≤ |d| := le_abs_self d
      have h2 : (0 : ℝ) ≤ (v : ℝ) * (theta : ℝ) / 2 := hA
      linarith
    · have h1 : -d ≤ |d| := neg_le_abs d
      linarith
  calc
    |(theta : ℝ) * (-d + (v : ℝ) * (theta : ℝ) / 2)|
        = (theta : ℝ) * |-d + (v : ℝ) * (theta : ℝ) / 2| := by
          rw [abs_mul, abs_of_nonneg hθr]
    _ ≤ (theta : ℝ) * (|d| + (v : ℝ) * (theta : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left habs hθr
    _ ≤ (theta : ℝ) * (|d| + (v : ℝ)) := by
          have hterm : (v : ℝ) * (theta : ℝ) / 2 ≤ (v : ℝ) := by
            have h1 : (v : ℝ) * (theta : ℝ) ≤ (v : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hθr1 hv
            linarith
          have h2 : |d| + (v : ℝ) * (theta : ℝ) / 2 ≤ |d| + (v : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_left h2 hθr
