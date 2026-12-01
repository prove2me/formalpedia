-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.restrictedIntegralLeConstMulMeasure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:07:49.250775+00:00
-- url     : https://prove2.me/submissions/700d5624-69e6-4770-b29c-c20b522bd332

import Mathlib
open MeasureTheory
set_option autoImplicit false
theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P] (f : Omega → Real) (c : Real) (E : Set Omega) (hf : Integrable f P) (hfc : ∀ᵐ w ∂P.restrict E, f w ≤ c) : ∫ w in E, f w ∂P ≤ c * P.real E := by
  have hRHS : Integrable (fun _ : Omega => c) (P.restrict E) := integrable_const c
  have hmeas : (P.restrict E).real Set.univ = P.real E := by rw [measureReal_restrict_apply_univ]
  have hm : ∫ w in E, f w ∂P ≤ ∫ w in E, c ∂P := by
    exact integral_mono_ae hf.restrict hRHS hfc
  rwa [integral_const, smul_eq_mul, mul_comm, hmeas] at hm
