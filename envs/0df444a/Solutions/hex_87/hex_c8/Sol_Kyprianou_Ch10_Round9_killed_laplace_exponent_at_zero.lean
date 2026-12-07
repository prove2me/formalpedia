-- Prove2me | solution 1 for Kyprianou.Ch10.Round9.killed_laplace_exponent_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T13:53:18.13388+00:00
-- url     : https://prove2.me/submissions/53886bd3-b6b7-4bb5-804b-4cb113adf715

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The killed Laplace exponent identity at zero parameter is the survival law of
the killing time. -/
theorem solution :
    ∀ {Ω : Type*} [MeasurableSpace Ω]
      (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω) (kill : Ω → Kyprianou.Ch10.Mass)
      (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.HasKilledLaplaceExponent X kill T →
      ∀ (x : ℝ) (t : Kyprianou.Ch10.Time),
        (∫⁻ ω,
          (if (t : Kyprianou.Ch10.Mass) < kill ω then (1 : Kyprianou.Ch10.Mass) else 0)
            ∂ X.law x) =
          ENNReal.ofReal (Real.exp (-((T.killing : ℝ) * (t : ℝ)))) := by
  intro Ω _ X kill T hL x t
  have hpsi : Kyprianou.Ch10.Mechanism.psi T 0 = -(T.killing : ℝ) := by
    simp [Kyprianou.Ch10.Mechanism.psi, Kyprianou.Ch10.Mechanism.jumpIntegrand]
  have h0 := hL x t 0
  rw [hpsi] at h0
  have hexp : ((t : ℝ) * -(T.killing : ℝ)) = -((T.killing : ℝ) * (t : ℝ)) := by ring
  rw [hexp] at h0
  simpa using h0
