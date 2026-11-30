-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bvZeroDriftBertoinCriterion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:53:16.111529+00:00
-- url     : https://prove2.me/submissions/5faca428-b4c9-4a66-8f0e-34992d2d0969

import Theorems.hex_61.hex_70.Thm_Kyprianou_Ch06_WorkerA_bertFiniteRatioOccupationFinite
import Theorems.hex_64.hex_91.Thm_Kyprianou_Ch06_WorkerA_bertInfiniteRatioOccupationDiverges
import Theorems.hex_26.hex_48.Thm_Kyprianou_Ch06_spitzerOpenRegularityCriterion
import Theorems.hex_94.hex_53.Thm_Kyprianou_Ch06_WorkerA_subordinatorNonCompoundOpenSpitzer
open MeasureTheory Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : (sigma2 = 0 ∧
      (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤))
    (hDrift : (b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu) = 0)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X) :
    Kyprianou.Ch06.IsRegularFor P X 0 (Set.Ioi 0) ↔
    (∫⁻ x in Set.Ioo (0 : Real) 1,
          (ENNReal.ofReal x) /
            (∫⁻ y in Set.Ioo (0 : Real) x,
              nu (Set.Iio (-y)) ∂volume) ∂nu) = ⊤  := by
  have hs : IsRegularFor P X 0 (Set.Ioi 0) ↔ PositiveOccupationDiverges P X := by
    by_cases hSub : IsSubordinatorProcess P X
    · obtain ⟨hr,ho⟩ := WorkerA.subordinatorNonCompoundOpenSpitzer P X hX hSub hNonCompound
      exact iff_of_true hr ho
    · exact spitzerOpenRegularityCriterion P X hX hSub
  constructor
  · intro hreg
    by_contra hn
    exact WorkerA.bertFiniteRatioOccupationFinite P X hX b sigma2 nu hTriplet hBV hDrift
      hNonCompound hn (hs.mp hreg)
  · intro hratio
    exact hs.mpr (WorkerA.bertInfiniteRatioOccupationDiverges P X hX b sigma2 nu hTriplet hBV
      hDrift hNonCompound hratio)
