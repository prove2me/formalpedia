-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.compensated_history_test_implies_exponential_history_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:58:33.105304+00:00
-- url     : https://prove2.me/submissions/d6777eea-830c-4488-958d-f92fabbc2258

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Theorems.hex_15.hex_05.Thm_Kyprianou_Ch10_LampertiRepair_restricted_joint_compensator_implies_scalar_renewal_identity
import Theorems.hex_7b.hex_8e.Thm_Kyprianou_Ch10_LampertiRepair_scalar_operational_exponential_renewal_identity
open MeasureTheory Set Filter
set_option autoImplicit false
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (H : ℝ × Ω → ℝ) (hH : Measurable H) (A : Set Ω)
    (a b ψ : ℝ) (hab : a ≤ b)
    (hJ : ∀ s t : ℝ, Integrable H ((volume.restrict (Ioc s t)).prod (P.restrict A)))
    (hEach : ∀ s : ℝ, Integrable (fun w => H (s,w)) (P.restrict A))
    (hTest : ∀ s ≥ a,
      (∫ w in A, H (s,w) - ψ * (∫ t in a..s, H (t,w)) ∂P) =
        ∫ w in A, H (a,w) ∂P) :
    (∫ w in A, H (b,w) ∂P) =
      Real.exp (ψ * (b-a)) * ∫ w in A, H (a,w) ∂P := by
  let Q := P.restrict A
  let f (s : ℝ) := ∫ w, H (s,w) ∂Q
  change f b = Real.exp (ψ * (b-a)) * f a
  have hm : StronglyMeasurable f := hH.stronglyMeasurable.integral_prod_right' (ν := Q)
  have hi (s t : ℝ) : IntervalIntegrable f volume s t := by
    refine ⟨?_,?_⟩
    · exact (hJ s t).integral_prod_left
    · exact (hJ t s).integral_prod_left
  refine Kyprianou.Ch10.LampertiRepair.scalar_operational_exponential_renewal_identity f a ψ hm hi ?_ b hab
  intro t ht
  exact Kyprianou.Ch10.LampertiRepair.restricted_joint_compensator_implies_scalar_renewal_identity
    P H hH A a t ψ ht (hJ a t) (hEach a) (hEach t) (hTest t ht)
