-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.bounded_lipschitz_autonomous_ode_on_finite_horizon
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T13:57:24.643235+00:00
-- url     : https://prove2.me/submissions/a6e528cf-a33a-4306-af9b-37e5011cc115

import Mathlib.Analysis.ODE.ExistUnique

open Set Metric
open scoped NNReal
set_option autoImplicit false

theorem solution (F : ℝ → ℝ) (K B : ℝ≥0)
    (hK : LipschitzWith K F) (hB : ∀ x, ‖F x‖ ≤ (B : ℝ))
    (x T : ℝ) (hT : 0 ≤ T) :
    ∃ y : ℝ → ℝ, y 0 = x ∧
      ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt y (F (y t)) (Icc 0 T) t := by
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl,hT⟩
  let a := B * T.toNNReal
  have H : IsPicardLindelof (fun (_ : ℝ) z => F z) t₀ x a 0 B K := by
    refine ⟨fun _ _ => hK.lipschitzOnWith, fun _ _ => continuousOn_const,
      fun _ _ z _ => hB z, ?_⟩
    change (B : ℝ) * max (T-0) ((0:ℝ)-0) ≤ (a : ℝ) - 0
    simp [a,Real.coe_toNNReal _ hT,max_eq_left hT]
  exact H.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
