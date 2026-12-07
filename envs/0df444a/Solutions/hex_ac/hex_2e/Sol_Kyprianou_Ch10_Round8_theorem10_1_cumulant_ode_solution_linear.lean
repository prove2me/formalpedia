-- Prove2me | solution 1 for Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution_linear
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T19:11:27.851672+00:00
-- url     : https://prove2.me/submissions/52d496d0-5d38-429e-997b-4b8b9455b7df

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

/-- B0 sanity child: the LINEAR case of the cumulant-ODE existence node
`theorem10_1_cumulant_ode_solution`. For parameters with no jumps and no
Gaussian part, the mechanism is affine,
`psi T θ = -((T.killing : ℝ) + T.drift * θ)`, and the explicit witness
`u t θ = θ * exp (drift * t) + killing * ∫ s in 0..t, exp (drift * s)`
satisfies `HasCumulantODE`. -/
theorem solution :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters),
      T.jumps = 0 → T.gaussianVariance = 0 →
      ∃ (u : ℝ → ℝ≥0 → ℝ), Kyprianou.Ch10.Mechanism.HasCumulantODE u T := by
  intro T hjumps hgauss
  -- The mechanism is affine in the linear case.
  have hpsi : ∀ v : ℝ, 0 ≤ v →
      Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal v)
        = -((T.killing : ℝ) + T.drift * v) := by
    intro v hv
    unfold Kyprianou.Ch10.Mechanism.psi
    rw [hjumps, hgauss]
    simp [Real.coe_toNNReal v hv]
    ring
  -- Derivative of the exponential factor.
  have hderiv_exp : ∀ x : ℝ, HasDerivAt (fun s => Real.exp (T.drift * s))
      (T.drift * Real.exp (T.drift * x)) x := by
    intro x
    have hlin : HasDerivAt (fun s => T.drift * s) T.drift x := by
      simpa using (hasDerivAt_id x).const_mul T.drift
    have h := hlin.exp
    rwa [mul_comm (Real.exp (T.drift * x)) T.drift] at h
  -- The exponential integral identity: drift * ∫₀ᵗ exp(drift·s) ds = exp(drift·t) − 1.
  have hF : ∀ t : ℝ, T.drift * (∫ s in (0:ℝ)..t, Real.exp (T.drift * s))
      = Real.exp (T.drift * t) - 1 := by
    intro t
    have hint : IntervalIntegrable (fun s => T.drift * Real.exp (T.drift * s))
        MeasureTheory.volume 0 t :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id'))).intervalIntegrable 0 t
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => Real.exp (T.drift * s))
      (f' := fun s => T.drift * Real.exp (T.drift * s))
      (fun x _ => hderiv_exp x) hint
    rw [intervalIntegral.integral_const_mul, mul_zero, Real.exp_zero] at h
    exact h
  refine ⟨fun t θ => (θ : ℝ) * Real.exp (T.drift * t)
      + (T.killing : ℝ) * ∫ s in (0:ℝ)..t, Real.exp (T.drift * s), ?_, ?_⟩
  · -- Initial condition.
    intro θ
    simp
  · -- Nonnegativity and the ODE at every t ≥ 0.
    intro t ht θ
    have hnn : 0 ≤ (θ : ℝ) * Real.exp (T.drift * t)
        + (T.killing : ℝ) * ∫ s in (0:ℝ)..t, Real.exp (T.drift * s) :=
      add_nonneg (mul_nonneg θ.coe_nonneg (Real.exp_nonneg _))
        (mul_nonneg T.killing.coe_nonneg
          (intervalIntegral.integral_nonneg_of_forall ht (fun s => Real.exp_nonneg _)))
    refine ⟨hnn, ?_⟩
    have hcont : Continuous (fun s => Real.exp (T.drift * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id')
    have h2 : HasDerivAt (fun s => ∫ x in (0:ℝ)..s, Real.exp (T.drift * x))
        (Real.exp (T.drift * t)) t :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    have h1 : HasDerivAt (fun s => (θ : ℝ) * Real.exp (T.drift * s))
        ((θ : ℝ) * (T.drift * Real.exp (T.drift * t))) t :=
      (hderiv_exp t).const_mul (θ : ℝ)
    have hsum : HasDerivWithinAt
        (fun s => (θ : ℝ) * Real.exp (T.drift * s)
          + (T.killing : ℝ) * ∫ x in (0:ℝ)..s, Real.exp (T.drift * x))
        ((θ : ℝ) * (T.drift * Real.exp (T.drift * t))
          + (T.killing : ℝ) * Real.exp (T.drift * t))
        (Ici (0 : ℝ)) t :=
      (h1.add (h2.const_mul (T.killing : ℝ))).hasDerivWithinAt
    -- Identify the derivative value with `-psi T (toNNReal (u t θ))`.
    have hqI : T.drift * ((T.killing : ℝ) * ∫ s in (0:ℝ)..t, Real.exp (T.drift * s))
        = (T.killing : ℝ) * (Real.exp (T.drift * t) - 1) := by
      calc T.drift * ((T.killing : ℝ) * ∫ s in (0:ℝ)..t, Real.exp (T.drift * s))
          = (T.killing : ℝ) * (T.drift * ∫ s in (0:ℝ)..t, Real.exp (T.drift * s)) := by ring
        _ = (T.killing : ℝ) * (Real.exp (T.drift * t) - 1) := by rw [hF t]
    have hval : (θ : ℝ) * (T.drift * Real.exp (T.drift * t))
          + (T.killing : ℝ) * Real.exp (T.drift * t)
        = (T.killing : ℝ) + T.drift * ((θ : ℝ) * Real.exp (T.drift * t)
          + (T.killing : ℝ) * ∫ s in (0:ℝ)..t, Real.exp (T.drift * s)) := by
      calc (θ : ℝ) * (T.drift * Real.exp (T.drift * t))
            + (T.killing : ℝ) * Real.exp (T.drift * t)
          = T.drift * ((θ : ℝ) * Real.exp (T.drift * t))
            + T.drift * ((T.killing : ℝ) * ∫ s in (0:ℝ)..t, Real.exp (T.drift * s))
            + (T.killing : ℝ) := by rw [hqI]; ring
        _ = (T.killing : ℝ) + T.drift * ((θ : ℝ) * Real.exp (T.drift * t)
            + (T.killing : ℝ) * ∫ s in (0:ℝ)..t, Real.exp (T.drift * s)) := by ring
    have htarget : -(Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal
          ((θ : ℝ) * Real.exp (T.drift * t)
            + (T.killing : ℝ) * ∫ s in (0:ℝ)..t, Real.exp (T.drift * s))))
        = (θ : ℝ) * (T.drift * Real.exp (T.drift * t))
          + (T.killing : ℝ) * Real.exp (T.drift * t) := by
      rw [hpsi _ hnn, neg_neg]
      exact hval.symm
    rw [htarget]
    exact hsum
