-- Prove2me | solution 1 for CVQKD.TraceClass.HermitianTC.densityIntegral_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:58.123663+00:00
-- url     : https://prove2.me/submissions/f72b3bab-e674-4837-9ab1-693102437c57

import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Theorems.hex_10.hex_78.Thm_CVQKD_TraceClass_HermitianTC_densityIntegral_add

noncomputable section

/-! Operator order and finite sums for the actual positive density integral. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap
variable {X H G J : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem solution [SeparableSpace H] (s : Finset J)
    (f : J → X → HermitianTC H) (hf : ∀ j ∈ s, Integrable (f j) μ)
    (hp : ∀ j ∈ s, ∀ᵐ x ∂μ, Positive (f j x)) :
    densityIntegral (fun x => ∑ j ∈ s, f j x) μ = ∑ j ∈ s, densityIntegral (f j) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      apply operator_injective
      simp only [Finset.sum_empty, map_zero]
      rw [densityIntegral_operator (f := fun _ : X => (0 : HermitianTC H))
        (integrable_zero X (HermitianTC H) μ)
        (Filter.Eventually.of_forall (fun _ => by exact ContinuousLinearMap.isPositive_zero))]
      simp [ambientIntegral]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [densityIntegral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finsetSum s (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
        (hp a (Finset.mem_insert_self a s))]
      · rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => hp j (Finset.mem_insert_of_mem hj))]
      · have hps : ∀ᵐ x ∂μ, ∀ j ∈ s, Positive (f j x) :=
          (ae_ball_iff s.finite_toSet.countable).mpr (fun j hj => hp j (Finset.mem_insert_of_mem hj))
        filter_upwards [hps] with x hx
        unfold Positive
        rw [map_sum]
        exact ContinuousLinearMap.isPositive_sum s hx
