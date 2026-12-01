-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.independentProductSequencePairLaw
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T00:41:01.069615+00:00
-- url     : https://prove2.me/submissions/490b5da8-3e7e-4849-971b-34f8f60929a8

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution (F G : Measure Real) [IsProbabilityMeasure F] [IsProbabilityMeasure G] :
    let P := Measure.infinitePi (fun _ : Nat => F)
    let Q := Measure.infinitePi (fun _ : Nat => G)
    (P.prod Q).map (fun z : (Nat → Real) × (Nat → Real) => fun n : Nat => (z.1 n,z.2 n)) =
      Measure.infinitePi (fun _ : Nat => F.prod G) := by
  intro P Q
  have hΦ : Measurable (fun z : (Nat → Real) × (Nat → Real) => fun n : Nat => (z.1 n,z.2 n)) := by
    fun_prop
  refine (Measure.isProjectiveLimit_infinitePi (fun _ : Nat => F.prod G)).unique ?_ |>.symm
  intro I
  rw [Measure.map_map (Finset.measurable_restrict I) hΦ]
  have hcomp : (I.restrict ∘ fun z : (Nat → Real) × (Nat → Real) => fun n : Nat => (z.1 n,z.2 n)) =
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ I).symm ∘
        Prod.map (I.restrict (π := fun _ => ℝ)) (I.restrict (π := fun _ => ℝ)) := by
    funext z i; rfl
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ I).symm.measurable
    ((Finset.measurable_restrict I).prodMap (Finset.measurable_restrict I))]
  rw [← Measure.map_prod_map _ _ (Finset.measurable_restrict I) (Finset.measurable_restrict I)]
  rw [Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  exact ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ I (fun _ => F) (fun _ => G)).symm _).map_eq
