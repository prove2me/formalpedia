-- Prove2me | solution 1 for Kyprianou.Ch07.gaussianComponentUpwardCreeping
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T17:06:39.857165+00:00
-- url     : https://prove2.me/submissions/7e69a55e-fed4-4b4d-814c-6b2a54e5a494

import Theorems.hex_c6.hex_d0.Thm_Kyprianou_Ch07_exercise7_6_GaussianAndTwoSidedCreeping
import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi) :
    let finiteVariationJumpMass : Prop :=
      (∫⁻ x : Real in {x | |x| < 1},
        ENNReal.ofReal |x| ∂Pi) < ⊤
    let canonicalDrift : Real :=
      b - ∫ x : Real in {x | |x| < 1}, x ∂Pi
    let unboundedPureJump : Prop :=
      sigma2 = 0 ∧ ¬ finiteVariationJumpMass
    let mixedJumpCriterion : Prop :=
      (∫⁻ x : Real in Set.Ioo 0 1,
         (ENNReal.ofReal x * Pi (Set.Ioi x)) /
         (∫⁻ u : Real in Set.Ioo 0 x,
            Pi (Set.Ioo (-1) (-u)) ∂volume) ∂volume) < ⊤
    0 < sigma2 →
      0 < Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1 := by
  let Psi (θ : ℝ) : ℂ := -(Complex.I * ((b * θ : ℝ) : ℂ) -
      (((sigma2 : ℝ) * θ ^ 2 / 2 : ℝ) : ℂ) +
      ∫ x : ℝ, (Complex.exp (Complex.I * ((θ*x : ℝ) : ℂ)) - 1 -
        (if |x| < 1 then Complex.I * ((θ*x : ℝ) : ℂ) else 0)) ∂Pi)
  have hp (t : NNReal) (θ : ℝ) :
      (∫ w, Complex.exp (Complex.I * ((θ * X t w : ℝ) : ℂ)) ∂P) =
        Complex.exp (-((t : ℝ) : ℂ) * Psi θ) := by
    simpa only [Psi, neg_mul_neg] using hTriplet.2.2.2 t θ
  dsimp only
  intro hσ
  exact ((Kyprianou.Ch07.exercise7_6_GaussianAndTwoSidedCreeping P X b sigma2 Pi Psi hX hTriplet hp).2.mpr hσ).1
