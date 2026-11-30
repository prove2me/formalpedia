-- Prove2me | solution 1 for Kyprianou.Ch06.uniquenessOfAdmissibleWienerHopfFactors
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:48:29.814378+00:00
-- url     : https://prove2.me/submissions/021fb013-3bb7-43ee-853d-4181bcf7b1c0

import Theorems.hex_95.hex_61.Thm_Kyprianou_Ch06_admissibleFactorSignedFrullaniV2
import Theorems.hex_7c.hex_f2.Thm_Kyprianou_Ch06_Bridges_bivariateCharacteristicIntegralDeterminesMeasureV1
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

/-- Corollary 6.19: uniqueness of the two bivariate Wiener-Hopf factors
in the admissible half-line infinitely divisible class. Equality is
of full joint time-position laws, hence of their characteristic
functions, not merely of their product. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (p : Real)
    (psi : Real → Complex)
    (muPlus muMinus nuPlus nuMinus : Measure (NNReal × Real))
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        Complex.exp (Complex.I *
          (↑(theta * X t omega) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * psi theta))
    (hPositive : IsAdmissibleWienerHopfFactor true muPlus)
    (hNegative : IsAdmissibleWienerHopfFactor false muMinus)
    (hPositive' : IsAdmissibleWienerHopfFactor true nuPlus)
    (hNegative' : IsAdmissibleWienerHopfFactor false nuMinus)
    (hFirst : ∀ (vartheta theta : Real),
      (∫ z : NNReal × Real,
        Complex.exp (Complex.I *
          (↑(vartheta * (z.1 : Real) + theta * z.2) : Complex)) ∂muPlus) *
      (∫ z : NNReal × Real,
        Complex.exp (Complex.I *
          (↑(vartheta * (z.1 : Real) + theta * z.2) : Complex)) ∂muMinus) =
        (↑p : Complex) /
          ((↑p : Complex) -
            Complex.I * (↑vartheta : Complex) + psi theta))
    (hSecond : ∀ (vartheta theta : Real),
      (∫ z : NNReal × Real,
        Complex.exp (Complex.I *
          (↑(vartheta * (z.1 : Real) + theta * z.2) : Complex)) ∂nuPlus) *
      (∫ z : NNReal × Real,
        Complex.exp (Complex.I *
          (↑(vartheta * (z.1 : Real) + theta * z.2) : Complex)) ∂nuMinus) =
        (↑p : Complex) /
          ((↑p : Complex) -
            Complex.I * (↑vartheta : Complex) + psi theta)) :
    muPlus = nuPlus ∧ muMinus = nuMinus := by
  have hmu := admissibleFactorSignedFrullaniV2 P X p psi muPlus muMinus
    hp hX hNonCompound hPsi hPositive hNegative hFirst
  have hnu := admissibleFactorSignedFrullaniV2 P X p psi nuPlus nuMinus
    hp hX hNonCompound hPsi hPositive' hNegative' hSecond
  letI : IsProbabilityMeasure muPlus := hPositive.1
  letI : IsProbabilityMeasure muMinus := hNegative.1
  letI : IsProbabilityMeasure nuPlus := hPositive'.1
  letI : IsProbabilityMeasure nuMinus := hNegative'.1
  constructor
  · apply Bridges.bivariateCharacteristicIntegralDeterminesMeasureV1
    intro v t
    exact (hmu.1 v t).trans (hnu.1 v t).symm
  · apply Bridges.bivariateCharacteristicIntegralDeterminesMeasureV1
    intro v t
    exact (hmu.2 v t).trans (hnu.2 v t).symm
