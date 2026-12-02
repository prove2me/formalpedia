-- Prove2me | solution 1 for OAI.DefocusingNLS.spectralWeakEquation_robin_C1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:40:22.170786+00:00
-- url     : https://prove2.me/submissions/57794d1d-36ff-4971-8d29-f44e526034fe

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence
import Definitions.hex_d1.hex_a7.Def_OAIQ533NLSB010

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralAngularComplexIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The angular term uses r^9 dr while the radial terms use r^11 dr. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectral_angular_complex_integral (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℂ) :
    (∫ r, f r ∂spectralAngularMeasure R)=∫ r in (0 : ℝ)..R, (r : ℂ)^9*f r := by
  unfold spectralAngularMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
    intervalIntegral.integral_of_le hR]
  calc
    _ = ∫ r in Icc (0 : ℝ) R, (r : ℂ)^9*f r := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro r hr
      change (ENNReal.ofReal ((max r 0)^9)).toReal • f r=(r : ℂ)^9*f r
      rw [ENNReal.toReal_ofReal (by positivity),max_eq_left hr.1]
      simp only [Complex.real_smul,Complex.ofReal_pow]
    _ = _ := integral_Icc_eq_integral_Ioc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeightedPairing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact scalar integrands of the completed weighted harmonic form. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralL2ComplexMultiplier_pairing (μ : Measure ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q μ) (M : ℝ) (hb : ∀ᵐ r ∂μ, ‖q r‖ ≤ M)
    (u v : Lp ℂ 2 μ) :
    inner ℂ v (spectralL2ComplexMultiplier μ q hq M hb u)=
      ∫ r, star (v r)*(q r • u r) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spectralL2ComplexMultiplier_ae μ q hq M hb u] with r hr
  rw [RCLike.inner_apply',hr]
  rfl

theorem spectralL2ComplexMultiplier_pairing_test (μ : Measure ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q μ) (M : ℝ) (hb : ∀ᵐ r ∂μ, ‖q r‖ ≤ M)
    (u v : Lp ℂ 2 μ) (f : ℝ → ℂ) (hv : v =ᵐ[μ] f) :
    inner ℂ v (spectralL2ComplexMultiplier μ q hq M hb u)=
      ∫ r, star (f r)*(q r • u r) ∂μ := by
  rw [spectralL2ComplexMultiplier_pairing]
  apply integral_congr_ae
  filter_upwards [hv] with r hr
  rw [hr]

theorem spectralHarmonicValue_smooth_ae (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f)
      =ᵐ[radialPressureMeasure R] f :=
  spectralRadialSmoothValue_ae R f

theorem spectralHarmonicDerivative_smooth_ae (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicDerivative ell R (spectralHarmonicSmoothEmbedding ell R f)
      =ᵐ[radialPressureMeasure R] deriv f := by
  have h := spectralRadialSmoothValue_ae R (SchwartzMap.derivCLM ℂ ℂ f)
  change spectralRadialSmoothValue R (SchwartzMap.derivCLM ℂ ℂ f)
    =ᵐ[radialPressureMeasure R] deriv (f : ℝ → ℂ)
  filter_upwards [h] with r hr
  exact hr.trans (SchwartzMap.derivCLM_apply ℂ f r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicScalarPairing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar test identity of the weighted harmonic form, including its angular term. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectral_star_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) : star (inner ℂ u v)=inner ℂ v u := by
  exact inner_conj_symm v u

theorem spectralHarmonicAngular_smooth_ae (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicAngularValue ell R (spectralHarmonicSmoothEmbedding ell R f)
      =ᵐ[spectralAngularMeasure R]
        fun r => (Real.sqrt ((ell : ℝ)*(ell+10)) : ℂ)*f r := by
  rw [spectralHarmonicAngularValue_smooth]
  filter_upwards [Lp.coeFn_smul (Real.sqrt ((ell : ℝ)*(ell+10)) : ℂ)
      (spectralSmoothAngularValue R f),
    BoundedContinuousFunction.coeFn_toLp 2 (spectralAngularMeasure R) ℂ
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ f)] with r hs hf
  rw [hs,Pi.smul_apply]
  change spectralSmoothAngularValue R f r=f r at hf
  rw [hf]
  rfl

theorem spectralHarmonicScalar_pairing (ell : ℕ) (R : ℝ) (w : SpectralHarmonicWeight R)
    (u : SpectralHarmonicEnergy ell R) (f : 𝓢(ℝ,ℂ)) :
    star (spectralHarmonicComplexForm ell R w u (spectralHarmonicSmoothEmbedding ell R f))=
      (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u r)
        ∂radialPressureMeasure R) +
      (∫ r, star (deriv f r)*(w.density r • spectralHarmonicDerivative ell R u r)
        ∂radialPressureMeasure R) +
      (((ell : ℝ)*(ell+10) : ℝ) : ℂ)*
        (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u r)
          ∂spectralAngularMeasure R) := by
  let P := spectralL2ComplexMultiplier (radialPressureMeasure R) w.density
    w.radial_measurable w.bound w.radial_bound
  let A := spectralL2ComplexMultiplier (spectralAngularMeasure R) w.density
    w.angular_measurable w.bound w.angular_bound
  have hangle : inner ℂ
      (spectralHarmonicAngularValue ell R (spectralHarmonicSmoothEmbedding ell R f))
      (A (spectralHarmonicAngularValue ell R u))=
      (((ell : ℝ)*(ell+10) : ℝ) : ℂ)*
        (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u r)
          ∂spectralAngularMeasure R) := by
    rw [spectralL2ComplexMultiplier_pairing,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [spectralHarmonicAngular_smooth_ae ell R f,
      spectralHarmonicAngularValue_ae ell R u] with r hf hu
    rw [hf,hu]
    have hη : (Real.sqrt ((ell : ℝ)*(ell+10)) : ℂ)^2=
        (((ell : ℝ)*(ell+10) : ℝ) : ℂ) := by
      norm_cast
      exact Real.sq_sqrt (by positivity)
    simp only [Complex.real_smul,star_mul,Complex.star_def,Complex.conj_ofReal]
    calc
      _ = (Real.sqrt ((ell : ℝ)*(ell+10)) : ℂ)^2 *
          (star (f r)*(w.density r • spectralHarmonicValue ell R u r)) := by
        simp only [Complex.real_smul,Complex.star_def]
        ring
      _ = _ := by
        rw [hη]
        rfl
  change star (inner ℂ (P (spectralHarmonicValue ell R u))
      (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f))+
    inner ℂ (P (spectralHarmonicDerivative ell R u))
      (spectralHarmonicDerivative ell R (spectralHarmonicSmoothEmbedding ell R f))+
    inner ℂ (A (spectralHarmonicAngularValue ell R u))
      (spectralHarmonicAngularValue ell R (spectralHarmonicSmoothEmbedding ell R f)))=_
  rw [star_add,star_add,spectral_star_inner,spectral_star_inner,spectral_star_inner,hangle]
  rw [spectralL2ComplexMultiplier_pairing_test _ _ _ _ _ _ _ _
    (spectralHarmonicValue_smooth_ae ell R f),
    spectralL2ComplexMultiplier_pairing_test _ _ _ _ _ _ _ _
    (spectralHarmonicDerivative_smooth_ae ell R f)]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLowerOrderOperator
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The lower-order weak operator from volume and boundary observations.
The two real multipliers are the mass and weighted radial flux. The boundary
operator contains the outgoing Robin matrix and its transport correction. -/

open InnerProductSpace
namespace DefocusingNLS

theorem spectralPairRiesz_inner {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] F × F) (x : E) (y : F × F) :
    inner ℂ x (spectralPairRiesz A y)=
      inner ℂ (A x).1 y.1+inner ℂ (A x).2 y.2 := by
  simp only [spectralPairRiesz,add_apply,
    ContinuousLinearMap.comp_apply,inner_add_right,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem spectralWeakOperator_inner {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V D : E →L[ℂ] F × F) (T : E →L[ℂ] ℂ × ℂ)
    (Q A : F →L[ℂ] F) (c ζ : ℂ) (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (θ : E) (z : (F × F) × (ℂ × ℂ)) :
    inner ℂ θ (spectralWeakOperator V D T Q A c ζ B z)=
      spectralWeakPairing V D T Q A c ζ B θ z := by
  change inner ℂ θ
    (spectralPairRiesz V (Q z.1.1,Q z.1.2)+
      (c-ζ) • spectralPairRiesz V (Q z.1.2,Q (-z.1.1))+
      spectralPairRiesz D (A z.1.2,A (-z.1.1))+
      spectralPairRiesz T (B z.2))=_
  simp only [inner_add_right,inner_smul_right,spectralPairRiesz_inner,
    map_neg,inner_neg_right,sub_eq_add_neg,spectralWeakPairing]

theorem spectralLowerOrderOperator_inner (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (Q A : SpectralRadialL2 R →L[ℂ] SpectralRadialL2 R)
    (c ζ : ℂ) (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (θ : SpectralHarmonicPair ell R) (z : SpectralRadialObservationSpace R) :
    inner ℂ θ (spectralLowerOrderOperator ell R hR Q A c ζ B z)=
      spectralWeakPairing (spectralHarmonicPairValues ell R)
        (spectralHarmonicPairDerivatives ell R) (spectralHarmonicPairTraces ell R hR)
        Q A c ζ B θ z := by
  unfold spectralLowerOrderOperator
  exact spectralWeakOperator_inner _ _ _ _ _ _ _ _ _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSecondTest
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The second scalar equation may be tested across the constrained core boundary. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralSecondTest_core (ell : ℕ) (R l : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralSecondTest ell R f ∈ spectralHarmonicCoreSubspace ell R l := by
  rw [spectralHarmonicCore_mem]
  change (fun r => spectralHarmonicValue ell R 0 r)=ᵐ[_] 0
  simp only [map_zero]
  exact ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 (radialPressureMeasure R))

theorem spectralSecondTest_values (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicPairValues ell R (spectralSecondTest ell R f)=
      (0,spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f)) := by
  change (spectralHarmonicValue ell R 0,_)=_
  rw [map_zero]
  rfl

theorem spectralSecondTest_derivatives (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicPairDerivatives ell R (spectralSecondTest ell R f)=
      (0,spectralHarmonicDerivative ell R (spectralHarmonicSmoothEmbedding ell R f)) := by
  change (spectralHarmonicDerivative ell R 0,_)=_
  rw [map_zero]
  rfl

theorem spectralSecondTest_traces (ell : ℕ) (R : ℝ) (hR : 0 < R) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicPairTraces ell R hR (spectralSecondTest ell R f)=(0,f R) := by
  change (spectralRadialTrace R hR 0,
    spectralRadialTrace R hR (spectralRadialSmoothEmbedding R f))=_
  rw [map_zero,spectralRadialTrace_smooth]

theorem spectralSecondTest_equation (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R)
    (Q A : SpectralRadialL2 R →L[ℂ] SpectralRadialL2 R) (c ζ : ℂ)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ) (z : SpectralRadialObservationSpace R)
    (f : 𝓢(ℝ,ℂ))
    (he : spectralHarmonicPairComplexForm ell R w u (spectralSecondTest ell R f)=
      inner ℂ (spectralLowerOrderOperator ell R hR Q A c ζ B z) (spectralSecondTest ell R f)) :
    star (spectralHarmonicComplexForm ell R w u.snd (spectralHarmonicSmoothEmbedding ell R f))=
      inner ℂ (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f)) (Q z.1.2)-
      (c-ζ)*inner ℂ (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f)) (Q z.1.1)-
      inner ℂ (spectralHarmonicDerivative ell R (spectralHarmonicSmoothEmbedding ell R f)) (A z.1.1)+
      star (f R)*(B z.2).2 := by
  have hs := congrArg star he
  rw [spectral_star_inner,spectralLowerOrderOperator_inner] at hs
  change star (spectralHarmonicComplexForm ell R w u.fst 0+
    spectralHarmonicComplexForm ell R w u.snd (spectralHarmonicSmoothEmbedding ell R f))=_ at hs
  have hz : spectralHarmonicComplexForm ell R w u.fst 0=0 := by
    simp only [spectralHarmonicComplexForm,map_zero,inner_zero_right,add_zero]
  rw [hz,zero_add] at hs
  unfold spectralWeakPairing at hs
  rw [spectralSecondTest_values,spectralSecondTest_derivatives,spectralSecondTest_traces] at hs
  simpa only [inner_zero_left,zero_add,zero_sub,add_zero,RCLike.inner_apply',
    sub_eq_add_neg,mul_neg,neg_mul,zero_mul,star_zero,starRingEnd_apply] using hs

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFirstTest
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The first scalar equation can be tested outside the constrained core. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralFirstTest_core (ell : ℕ) (R l : ℝ) (f : 𝓢(ℝ,ℂ))
    (hf : ∀ r ≤ l, f r=0) :
    spectralFirstTest ell R f ∈ spectralHarmonicCoreSubspace ell R l := by
  rw [spectralHarmonicCore_mem]
  change ∀ᵐ r ∂(radialPressureMeasure R).restrict (Iic l),
    spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f) r=0
  rw [ae_restrict_iff' measurableSet_Iic]
  filter_upwards [spectralHarmonicValue_smooth_ae ell R f] with r hr hrl
  exact hr.trans (hf r hrl)

theorem spectralFirstTest_values (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicPairValues ell R (spectralFirstTest ell R f)=
      (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f),0) := by
  change (_,spectralHarmonicValue ell R 0)=_
  rw [map_zero]
  rfl

theorem spectralFirstTest_derivatives (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicPairDerivatives ell R (spectralFirstTest ell R f)=
      (spectralHarmonicDerivative ell R (spectralHarmonicSmoothEmbedding ell R f),0) := by
  change (_,spectralHarmonicDerivative ell R 0)=_
  rw [map_zero]
  rfl

theorem spectralFirstTest_traces (ell : ℕ) (R : ℝ) (hR : 0 < R) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicPairTraces ell R hR (spectralFirstTest ell R f)=(f R,0) := by
  change (spectralRadialTrace R hR (spectralRadialSmoothEmbedding R f),
    spectralRadialTrace R hR 0)=_
  rw [map_zero,spectralRadialTrace_smooth]

theorem spectralFirstTest_equation (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R)
    (Q A : SpectralRadialL2 R →L[ℂ] SpectralRadialL2 R) (c ζ : ℂ)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ) (z : SpectralRadialObservationSpace R)
    (f : 𝓢(ℝ,ℂ))
    (he : spectralHarmonicPairComplexForm ell R w u (spectralFirstTest ell R f)=
      inner ℂ (spectralLowerOrderOperator ell R hR Q A c ζ B z) (spectralFirstTest ell R f)) :
    star (spectralHarmonicComplexForm ell R w u.fst (spectralHarmonicSmoothEmbedding ell R f))=
      inner ℂ (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f)) (Q z.1.1)+
      (c-ζ)*inner ℂ (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f)) (Q z.1.2)+
      inner ℂ (spectralHarmonicDerivative ell R (spectralHarmonicSmoothEmbedding ell R f)) (A z.1.2)+
      star (f R)*(B z.2).1 := by
  have hs := congrArg star he
  rw [spectral_star_inner,spectralLowerOrderOperator_inner] at hs
  change star (spectralHarmonicComplexForm ell R w u.fst (spectralHarmonicSmoothEmbedding ell R f)+
    spectralHarmonicComplexForm ell R w u.snd 0)=_ at hs
  have hz : spectralHarmonicComplexForm ell R w u.snd 0=0 := by
    simp only [spectralHarmonicComplexForm,map_zero,inner_zero_right,add_zero]
  rw [hz,add_zero] at hs
  unfold spectralWeakPairing at hs
  rw [spectralFirstTest_values,spectralFirstTest_derivatives,spectralFirstTest_traces] at hs
  simpa only [inner_zero_left,zero_add,sub_zero,add_zero,RCLike.inner_apply',
    zero_mul,star_zero,starRingEnd_apply] using hs

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFirstBalance
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact first-channel balance outside the core. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralFirstTest_balance (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ) (f : 𝓢(ℝ,ℂ)) (hfR : f R=0)
    (he : spectralHarmonicPairComplexForm ell R w u (spectralFirstTest ell R f)=
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ B
        (spectralHarmonicObservation ell R hR u)) (spectralFirstTest ell R f)) :
    (∫ r, star (deriv f r)*(w.density r • spectralHarmonicDerivative ell R u.fst r)
      ∂radialPressureMeasure R) +
    (((ell : ℝ)*(ell+10) : ℝ) : ℂ)*
      (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.fst r)
        ∂spectralAngularMeasure R) -
    (c-ζ)*(∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.snd r)
      ∂radialPressureMeasure R) -
    (∫ r, star (deriv f r)*(a.density r • spectralHarmonicValue ell R u.snd r)
      ∂radialPressureMeasure R)=0 := by
  have h := spectralFirstTest_equation ell R hR w u
    (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a)
    c ζ B (spectralHarmonicObservation ell R hR u) f he
  rw [spectralHarmonicScalar_pairing] at h
  have hv (v : SpectralRadialL2 R) :
      inner ℂ (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f))
        (spectralRadialWeightMultiplier R w v)=
      ∫ r, star (f r)*(w.density r • v r) ∂radialPressureMeasure R :=
    spectralL2ComplexMultiplier_pairing_test _ _ _ _ _ _ _ _
      (spectralHarmonicValue_smooth_ae ell R f)
  have hd (v : SpectralRadialL2 R) :
      inner ℂ (spectralHarmonicDerivative ell R (spectralHarmonicSmoothEmbedding ell R f))
        (spectralRadialWeightMultiplier R a v)=
      ∫ r, star (deriv f r)*(a.density r • v r) ∂radialPressureMeasure R :=
    spectralL2ComplexMultiplier_pairing_test _ _ _ _ _ _ _ _
      (spectralHarmonicDerivative_smooth_ae ell R f)
  rw [hv,hv,hd,hfR,star_zero,zero_mul,add_zero] at h
  change _ =
    (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.fst r)
      ∂radialPressureMeasure R)+
    (c-ζ)*(∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.snd r)
      ∂radialPressureMeasure R)+
    (∫ r, star (deriv f r)*(a.density r • spectralHarmonicValue ell R u.snd r)
      ∂radialPressureMeasure R) at h
  linear_combination h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralBoundaryBalance
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Retain the exact outer-boundary terms in both scalar variational equations. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralSecondTest_boundaryBalance (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ) (f : 𝓢(ℝ,ℂ))
    (he : spectralHarmonicPairComplexForm ell R w u (spectralSecondTest ell R f)=
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ B
        (spectralHarmonicObservation ell R hR u)) (spectralSecondTest ell R f)) :
    (∫ r, star (deriv f r)*(w.density r • spectralHarmonicDerivative ell R u.snd r)
      ∂radialPressureMeasure R) +
    (((ell : ℝ)*(ell+10) : ℝ) : ℂ)*
      (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.snd r)
        ∂spectralAngularMeasure R) +
    (c-ζ)*(∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.fst r)
      ∂radialPressureMeasure R) +
    (∫ r, star (deriv f r)*(a.density r • spectralHarmonicValue ell R u.fst r)
      ∂radialPressureMeasure R)=star (f R)*(B (spectralHarmonicPairTraces ell R hR u)).2 := by
  have h := spectralSecondTest_equation ell R hR w u
    (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a)
    c ζ B (spectralHarmonicObservation ell R hR u) f he
  rw [spectralHarmonicScalar_pairing] at h
  have hv (v : SpectralRadialL2 R) :
      inner ℂ (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f))
        (spectralRadialWeightMultiplier R w v)=
      ∫ r, star (f r)*(w.density r • v r) ∂radialPressureMeasure R :=
    spectralL2ComplexMultiplier_pairing_test _ _ _ _ _ _ _ _
      (spectralHarmonicValue_smooth_ae ell R f)
  have hd (v : SpectralRadialL2 R) :
      inner ℂ (spectralHarmonicDerivative ell R (spectralHarmonicSmoothEmbedding ell R f))
        (spectralRadialWeightMultiplier R a v)=
      ∫ r, star (deriv f r)*(a.density r • v r) ∂radialPressureMeasure R :=
    spectralL2ComplexMultiplier_pairing_test _ _ _ _ _ _ _ _
      (spectralHarmonicDerivative_smooth_ae ell R f)
  rw [hv,hv,hd] at h
  change _ =
    (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.snd r)
      ∂radialPressureMeasure R)-
    (c-ζ)*(∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.fst r)
      ∂radialPressureMeasure R)-
    (∫ r, star (deriv f r)*(a.density r • spectralHarmonicValue ell R u.fst r)
      ∂radialPressureMeasure R)+
    star (f R)*(B (spectralHarmonicPairTraces ell R hR u)).2 at h
  linear_combination h

theorem spectralFirstTest_boundaryBalance (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ) (f : 𝓢(ℝ,ℂ))
    (he : spectralHarmonicPairComplexForm ell R w u (spectralFirstTest ell R f)=
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ B
        (spectralHarmonicObservation ell R hR u)) (spectralFirstTest ell R f)) :
    (∫ r, star (deriv f r)*(w.density r • spectralHarmonicDerivative ell R u.fst r)
      ∂radialPressureMeasure R) +
    (((ell : ℝ)*(ell+10) : ℝ) : ℂ)*
      (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.fst r)
        ∂spectralAngularMeasure R) -
    (c-ζ)*(∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.snd r)
      ∂radialPressureMeasure R) -
    (∫ r, star (deriv f r)*(a.density r • spectralHarmonicValue ell R u.snd r)
      ∂radialPressureMeasure R)=star (f R)*(B (spectralHarmonicPairTraces ell R hR u)).1 := by
  have h := spectralFirstTest_equation ell R hR w u
    (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a)
    c ζ B (spectralHarmonicObservation ell R hR u) f he
  rw [spectralHarmonicScalar_pairing] at h
  have hv (v : SpectralRadialL2 R) :
      inner ℂ (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f))
        (spectralRadialWeightMultiplier R w v)=
      ∫ r, star (f r)*(w.density r • v r) ∂radialPressureMeasure R :=
    spectralL2ComplexMultiplier_pairing_test _ _ _ _ _ _ _ _
      (spectralHarmonicValue_smooth_ae ell R f)
  have hd (v : SpectralRadialL2 R) :
      inner ℂ (spectralHarmonicDerivative ell R (spectralHarmonicSmoothEmbedding ell R f))
        (spectralRadialWeightMultiplier R a v)=
      ∫ r, star (deriv f r)*(a.density r • v r) ∂radialPressureMeasure R :=
    spectralL2ComplexMultiplier_pairing_test _ _ _ _ _ _ _ _
      (spectralHarmonicDerivative_smooth_ae ell R f)
  rw [hv,hv,hd] at h
  change _ =
    (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.fst r)
      ∂radialPressureMeasure R)+
    (c-ζ)*(∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.snd r)
      ∂radialPressureMeasure R)+
    (∫ r, star (deriv f r)*(a.density r • spectralHarmonicValue ell R u.snd r)
      ∂radialPressureMeasure R)+
    star (f R)*(B (spectralHarmonicPairTraces ell R hR u)).1 at h
  linear_combination h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialOpenContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The completed radial representative is continuous throughout the positive-radius domain. -/

open Set
namespace DefocusingNLS

theorem spectralRadialRepresentative_continuousOn_open (R : ℝ) (hR : 0 < R)
    (u : SpectralRadialEnergy R) :
    ContinuousOn (spectralRadialRepresentative R hR u) (Ioo 0 R) := by
  intro x hx
  have ha : 0 < x/2 := by linarith [hx.1]
  have hax : x/2 < x := by linarith [hx.1]
  exact ((spectralRadialRepresentative_continuousOn R (x/2) hR ha u).continuousAt
    (Icc_mem_nhds hax hx.2)).continuousWithinAt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicRepresentative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuous positive-radius representatives of the completed harmonic coordinates. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralHarmonicRepresentative_continuousOn (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicEnergy ell R) :
    ContinuousOn (spectralHarmonicRepresentative ell R hR u) (Ioo 0 R) :=
  spectralRadialRepresentative_continuousOn_open R hR _

theorem spectralHarmonicRepresentative_ae (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicEnergy ell R) :
    spectralHarmonicRepresentative ell R hR u =ᵐ[volume.restrict (Icc 0 R)]
      spectralHarmonicValue ell R u :=
  (spectralRadialVolume_absolutelyContinuous R).ae_le
    (spectralRadialRepresentative_ae R hR (spectralHarmonicRadialForget ell R u))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialLocalIntegrable
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Completed radial values and weak derivatives are locally integrable away from the origin. -/

open Set MeasureTheory Filter Topology
namespace DefocusingNLS

theorem spectralRadialL2_locallyIntegrableOn (R : ℝ) (u : SpectralRadialL2 R) :
    LocallyIntegrableOn (fun r => u r) (Ioo 0 R) := by
  intro x hx
  rcases hx with ⟨hx0,hxR⟩
  have hlo : 0 < x/2 := by linarith
  have hlx : x/2 < x := by linarith
  have hxu : x < (x+R)/2 := by linarith
  have huR : (x+R)/2 ≤ R := by linarith
  refine ⟨Icc (x/2) ((x+R)/2),mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hlx hxu),?_⟩
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (hlx.trans hxu).le).mp
    (spectralRadialL2_intervalIntegrable R (x/2) ((x+R)/2) hlo
      (hlx.trans hxu).le huR u)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMeasureIntegrability
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_complete _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Turn integrability in the radial measures into ordinary weighted integrability. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralRadial_integrableOn (R : ℝ) (f : ℝ → ℂ)
    (hf : Integrable f (radialPressureMeasure R)) :
    IntegrableOn (fun r : ℝ => (r : ℂ)^11*f r) (Icc 0 R) := by
  have h := (integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hf
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  change (ENNReal.ofReal ((max r 0)^11)).toReal • f r=(r : ℂ)^11*f r
  rw [ENNReal.toReal_ofReal (by positivity),max_eq_left hr.1]
  simp only [Complex.real_smul,Complex.ofReal_pow]

theorem spectralAngular_integrableOn (R : ℝ) (f : ℝ → ℂ)
    (hf : Integrable f (spectralAngularMeasure R)) :
    IntegrableOn (fun r : ℝ => (r : ℂ)^9*f r) (Icc 0 R) := by
  have h := (integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hf
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  change (ENNReal.ofReal ((max r 0)^9)).toReal • f r=(r : ℂ)^9*f r
  rw [ENNReal.toReal_ofReal (by positivity),max_eq_left hr.1]
  simp only [Complex.real_smul,Complex.ofReal_pow]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSecondBalance
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Cancellation of the mass terms gives the exact weak flux balance. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralSecondTest_balance (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ) (f : 𝓢(ℝ,ℂ)) (hfR : f R=0)
    (he : spectralHarmonicPairComplexForm ell R w u (spectralSecondTest ell R f)=
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ B
        (spectralHarmonicObservation ell R hR u)) (spectralSecondTest ell R f)) :
    (∫ r, star (deriv f r)*(w.density r • spectralHarmonicDerivative ell R u.snd r)
      ∂radialPressureMeasure R) +
    (((ell : ℝ)*(ell+10) : ℝ) : ℂ)*
      (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.snd r)
        ∂spectralAngularMeasure R) +
    (c-ζ)*(∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.fst r)
      ∂radialPressureMeasure R) +
    (∫ r, star (deriv f r)*(a.density r • spectralHarmonicValue ell R u.fst r)
      ∂radialPressureMeasure R)=0 := by
  have h := spectralSecondTest_equation ell R hR w u
    (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a)
    c ζ B (spectralHarmonicObservation ell R hR u) f he
  rw [spectralHarmonicScalar_pairing] at h
  have hv (v : SpectralRadialL2 R) :
      inner ℂ (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f))
        (spectralRadialWeightMultiplier R w v)=
      ∫ r, star (f r)*(w.density r • v r) ∂radialPressureMeasure R :=
    spectralL2ComplexMultiplier_pairing_test _ _ _ _ _ _ _ _
      (spectralHarmonicValue_smooth_ae ell R f)
  have hd (v : SpectralRadialL2 R) :
      inner ℂ (spectralHarmonicDerivative ell R (spectralHarmonicSmoothEmbedding ell R f))
        (spectralRadialWeightMultiplier R a v)=
      ∫ r, star (deriv f r)*(a.density r • v r) ∂radialPressureMeasure R :=
    spectralL2ComplexMultiplier_pairing_test _ _ _ _ _ _ _ _
      (spectralHarmonicDerivative_smooth_ae ell R f)
  rw [hv,hv,hd,hfR,star_zero,zero_mul,add_zero] at h
  change _ =
    (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.snd r)
      ∂radialPressureMeasure R)-
    (c-ζ)*(∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.fst r)
      ∂radialPressureMeasure R)-
    (∫ r, star (deriv f r)*(a.density r • spectralHarmonicValue ell R u.fst r)
      ∂radialPressureMeasure R) at h
  linear_combination h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeightedTestIntegrable
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Integrability of the exact scalar test integrands. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralWeightedTest_integrable (μ : Measure ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q μ) (M : ℝ) (hb : ∀ᵐ r ∂μ, ‖q r‖ ≤ M)
    (u v : Lp ℂ 2 μ) (f : ℝ → ℂ) (hv : v =ᵐ[μ] f) :
    Integrable (fun r => star (f r)*(q r • u r)) μ := by
  apply (L2.integrable_inner (𝕜 := ℂ) v
    (spectralL2ComplexMultiplier μ q hq M hb u)).congr
  filter_upwards [hv,spectralL2ComplexMultiplier_ae μ q hq M hb u] with r hr hp
  rw [RCLike.inner_apply',hr,hp]
  rfl

theorem spectralAngularTest_integrable (ell : ℕ) (R : ℝ) (w : SpectralHarmonicWeight R)
    (u : SpectralHarmonicEnergy ell R) (f : 𝓢(ℝ,ℂ)) :
    Integrable (fun r => (((ell : ℝ)*(ell+10) : ℝ) : ℂ)*
      (star (f r)*(w.density r • spectralHarmonicValue ell R u r)))
      (spectralAngularMeasure R) := by
  let A := spectralL2ComplexMultiplier (spectralAngularMeasure R) w.density
    w.angular_measurable w.bound w.angular_bound
  apply (L2.integrable_inner (𝕜 := ℂ)
    (spectralHarmonicAngularValue ell R (spectralHarmonicSmoothEmbedding ell R f))
    (A (spectralHarmonicAngularValue ell R u))).congr
  filter_upwards [spectralHarmonicAngular_smooth_ae ell R f,
    spectralHarmonicAngularValue_ae ell R u,
    spectralL2ComplexMultiplier_ae (spectralAngularMeasure R) w.density
      w.angular_measurable w.bound w.angular_bound (spectralHarmonicAngularValue ell R u)]
    with r hf hu hA
  rw [RCLike.inner_apply',hf,hA,hu]
  have hη : (Real.sqrt ((ell : ℝ)*(ell+10)) : ℂ)^2=
      (((ell : ℝ)*(ell+10) : ℝ) : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (by positivity)
  rw [← hη]
  rw [map_mul,Complex.conj_ofReal]
  simp only [Complex.real_smul,Complex.star_def]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSecondFluxTesting
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar balance is the ordinary weak derivative equation for the weighted flux. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralSecondBalance_to_flux (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (f : 𝓢(ℝ,ℂ))
    (hbal :
      (∫ r, star (deriv f r)*(w.density r • spectralHarmonicDerivative ell R u.snd r)
        ∂radialPressureMeasure R) +
      (((ell : ℝ)*(ell+10) : ℝ) : ℂ)*
        (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.snd r)
          ∂spectralAngularMeasure R) +
      (c-ζ)*(∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.fst r)
        ∂radialPressureMeasure R) +
      (∫ r, star (deriv f r)*(a.density r • spectralHarmonicValue ell R u.fst r)
        ∂radialPressureMeasure R)=0) :
    (∫ r in (0 : ℝ)..R, star (deriv f r)*spectralSecondFlux ell R w a u r)=
      -(∫ r in (0 : ℝ)..R, star (f r)*spectralSecondSource ell R w u c ζ r) := by
  let J₁ := fun r => star (deriv f r)*(w.density r • spectralHarmonicDerivative ell R u.snd r)
  let J₂ := fun r => star (deriv f r)*(a.density r • spectralHarmonicValue ell R u.fst r)
  let J₃ := fun r => star (f r)*(w.density r • spectralHarmonicValue ell R u.snd r)
  let J₄ := fun r => star (f r)*(w.density r • spectralHarmonicValue ell R u.fst r)
  let η : ℂ := (((ell : ℝ)*(ell+10) : ℝ) : ℂ)
  have hd (v : SpectralRadialL2 R) (b : SpectralHarmonicWeight R) :
      Integrable (fun r => star (deriv f r)*(b.density r • v r)) (radialPressureMeasure R) :=
    spectralWeightedTest_integrable _ _ b.radial_measurable b.bound b.radial_bound v
      (spectralHarmonicDerivative ell R (spectralHarmonicSmoothEmbedding ell R f))
      (deriv f) (spectralHarmonicDerivative_smooth_ae ell R f)
  have hv (v : SpectralRadialL2 R) :
      Integrable (fun r => star (f r)*(w.density r • v r)) (radialPressureMeasure R) :=
    spectralWeightedTest_integrable _ _ w.radial_measurable w.bound w.radial_bound v
      (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f))
      f (spectralHarmonicValue_smooth_ae ell R f)
  have hi₁ : IntervalIntegrable (fun r => (r : ℂ)^11*J₁ r) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr
      (spectralRadial_integrableOn R J₁ (hd _ w))
  have hi₂ : IntervalIntegrable (fun r => (r : ℂ)^11*J₂ r) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr
      (spectralRadial_integrableOn R J₂ (hd _ a))
  have hi₄ : IntervalIntegrable (fun r => (r : ℂ)^11*J₄ r) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr
      (spectralRadial_integrableOn R J₄ (hv _))
  have hi₃ : IntervalIntegrable (fun r => η*((r : ℂ)^9*J₃ r)) volume 0 R := by
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr
      (spectralAngular_integrableOn R _ (spectralAngularTest_integrable ell R w u.snd f))
    convert hi using 1
    all_goals try with_reducible_and_instances rfl
    funext r
    dsimp only [η,J₃]
    ring
  have hflux : (∫ r in (0 : ℝ)..R, star (deriv f r)*spectralSecondFlux ell R w a u r)=
      (∫ r in (0 : ℝ)..R, (r : ℂ)^11*J₁ r)+
        ∫ r in (0 : ℝ)..R, (r : ℂ)^11*J₂ r := by
    rw [← intervalIntegral.integral_add hi₁ hi₂]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [spectralSecondFlux,J₁,J₂]
    ring
  have hsource : (∫ r in (0 : ℝ)..R, star (f r)*spectralSecondSource ell R w u c ζ r)=
      η*(∫ r in (0 : ℝ)..R, (r : ℂ)^9*J₃ r)+
        (c-ζ)*(∫ r in (0 : ℝ)..R, (r : ℂ)^11*J₄ r) := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi₃ (hi₄.const_mul (c-ζ))]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [spectralSecondSource,J₃,J₄,η]
    ring
  rw [hflux,hsource]
  change (∫ r, J₁ r ∂radialPressureMeasure R)+
    η*(∫ r, J₃ r ∂spectralAngularMeasure R)+
    (c-ζ)*(∫ r, J₄ r ∂radialPressureMeasure R)+
    (∫ r, J₂ r ∂radialPressureMeasure R)=0 at hbal
  rw [spectral_radial_complex_integral R hR.le,
    spectral_angular_complex_integral R hR.le,
    spectral_radial_complex_integral R hR.le,
    spectral_radial_complex_integral R hR.le] at hbal
  linear_combination hbal

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSecondFluxRegularity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weak flux is locally integrable and its source has a continuous representative. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralSecondContinuousSource_continuousOn (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (hw : ContinuousOn w.density (Ioo 0 R)) :
    ContinuousOn (spectralSecondContinuousSource ell R hR w u c ζ) (Ioo 0 R) := by
  have hf := spectralHarmonicRepresentative_continuousOn ell R hR u.fst
  have hg := spectralHarmonicRepresentative_continuousOn ell R hR u.snd
  exact ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 9)).mul
    (hw.smul hg)).add
      ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 11)).mul (hw.smul hf))

theorem spectralSecondSource_ae (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ) :
    spectralSecondSource ell R w u c ζ =ᵐ[volume.restrict (Icc 0 R)]
      spectralSecondContinuousSource ell R hR w u c ζ := by
  filter_upwards [spectralHarmonicRepresentative_ae ell R hR u.fst,
    spectralHarmonicRepresentative_ae ell R hR u.snd] with r hf hg
  simp only [spectralSecondSource,spectralSecondContinuousSource,hf,hg]

theorem spectralSecondFlux_locallyIntegrableOn (ell : ℕ) (R : ℝ)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R)
    (hw : ContinuousOn w.density (Ioo 0 R)) (ha : ContinuousOn a.density (Ioo 0 R)) :
    LocallyIntegrableOn (spectralSecondFlux ell R w a u) (Ioo 0 R) := by
  have hd := spectralRadialL2_locallyIntegrableOn R (spectralHarmonicDerivative ell R u.snd)
  have hv := spectralRadialL2_locallyIntegrableOn R (spectralHarmonicValue ell R u.fst)
  have h1 := hd.continuousOn_smul isOpen_Ioo.isLocallyClosed hw
  have h2 := hv.continuousOn_smul isOpen_Ioo.isLocallyClosed ha
  exact (h1.add h2).continuousOn_smul isOpen_Ioo.isLocallyClosed
    (Complex.continuous_ofReal.continuousOn.pow 11)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFirstFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The first channel has flux r¹¹(μ f′−A g), with tests confined outside the core. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralFirstBalance_to_flux (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ) (f : 𝓢(ℝ,ℂ)) (hfR : f R=0)
    (he : spectralHarmonicPairComplexForm ell R w u (spectralFirstTest ell R f)=
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ B
        (spectralHarmonicObservation ell R hR u)) (spectralFirstTest ell R f)) :
    (∫ r in (0 : ℝ)..R, star (deriv f r)*
      spectralSecondFlux ell R w (spectralNegWeight a) (spectralSwapPair ell R u) r)=
      -(∫ r in (0 : ℝ)..R, star (f r)*
        spectralSecondSource ell R w (spectralSwapPair ell R u) (-c) (-ζ) r) := by
  have hb := spectralFirstTest_balance ell R hR w a u c ζ B f hfR he
  apply spectralSecondBalance_to_flux ell R hR w (spectralNegWeight a)
    (spectralSwapPair ell R u) (-c) (-ζ) f
  change (∫ r, star (deriv f r)*(w.density r • spectralHarmonicDerivative ell R u.fst r)
      ∂radialPressureMeasure R) +
    (((ell : ℝ)*(ell+10) : ℝ) : ℂ)*
      (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.fst r)
        ∂spectralAngularMeasure R) +
    (-c- -ζ)*(∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.snd r)
      ∂radialPressureMeasure R) +
    (∫ r, star (deriv f r)*(-a.density r • spectralHarmonicValue ell R u.snd r)
      ∂radialPressureMeasure R)=0
  simp only [neg_smul,mul_neg,integral_neg]
  linear_combination hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralBoundaryFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Ordinary radial integration retains the boundary trace in the weak flux identity. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralSecondBoundaryBalance_to_flux (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (f : 𝓢(ℝ,ℂ)) (β : ℂ)
    (hbal :
      (∫ r, star (deriv f r)*(w.density r • spectralHarmonicDerivative ell R u.snd r)
        ∂radialPressureMeasure R) +
      (((ell : ℝ)*(ell+10) : ℝ) : ℂ)*
        (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.snd r)
          ∂spectralAngularMeasure R) +
      (c-ζ)*(∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.fst r)
        ∂radialPressureMeasure R) +
      (∫ r, star (deriv f r)*(a.density r • spectralHarmonicValue ell R u.fst r)
        ∂radialPressureMeasure R)=β) :
    (∫ r in (0 : ℝ)..R, star (deriv f r)*spectralSecondFlux ell R w a u r)=
      β-(∫ r in (0 : ℝ)..R, star (f r)*spectralSecondSource ell R w u c ζ r) := by
  let J₁ := fun r => star (deriv f r)*(w.density r • spectralHarmonicDerivative ell R u.snd r)
  let J₂ := fun r => star (deriv f r)*(a.density r • spectralHarmonicValue ell R u.fst r)
  let J₃ := fun r => star (f r)*(w.density r • spectralHarmonicValue ell R u.snd r)
  let J₄ := fun r => star (f r)*(w.density r • spectralHarmonicValue ell R u.fst r)
  let η : ℂ := (((ell : ℝ)*(ell+10) : ℝ) : ℂ)
  have hd (v : SpectralRadialL2 R) (b : SpectralHarmonicWeight R) :
      Integrable (fun r => star (deriv f r)*(b.density r • v r)) (radialPressureMeasure R) :=
    spectralWeightedTest_integrable _ _ b.radial_measurable b.bound b.radial_bound v
      (spectralHarmonicDerivative ell R (spectralHarmonicSmoothEmbedding ell R f))
      (deriv f) (spectralHarmonicDerivative_smooth_ae ell R f)
  have hv (v : SpectralRadialL2 R) :
      Integrable (fun r => star (f r)*(w.density r • v r)) (radialPressureMeasure R) :=
    spectralWeightedTest_integrable _ _ w.radial_measurable w.bound w.radial_bound v
      (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f))
      f (spectralHarmonicValue_smooth_ae ell R f)
  have hi₁ : IntervalIntegrable (fun r => (r : ℂ)^11*J₁ r) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr
      (spectralRadial_integrableOn R J₁ (hd _ w))
  have hi₂ : IntervalIntegrable (fun r => (r : ℂ)^11*J₂ r) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr
      (spectralRadial_integrableOn R J₂ (hd _ a))
  have hi₄ : IntervalIntegrable (fun r => (r : ℂ)^11*J₄ r) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr
      (spectralRadial_integrableOn R J₄ (hv _))
  have hi₃ : IntervalIntegrable (fun r => η*((r : ℂ)^9*J₃ r)) volume 0 R := by
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr
      (spectralAngular_integrableOn R _ (spectralAngularTest_integrable ell R w u.snd f))
    convert hi using 1
    all_goals try with_reducible_and_instances rfl
    funext r
    dsimp only [η,J₃]
    ring
  have hflux : (∫ r in (0 : ℝ)..R, star (deriv f r)*spectralSecondFlux ell R w a u r)=
      (∫ r in (0 : ℝ)..R, (r : ℂ)^11*J₁ r)+
        ∫ r in (0 : ℝ)..R, (r : ℂ)^11*J₂ r := by
    rw [← intervalIntegral.integral_add hi₁ hi₂]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [spectralSecondFlux,J₁,J₂]
    ring
  have hsource : (∫ r in (0 : ℝ)..R, star (f r)*spectralSecondSource ell R w u c ζ r)=
      η*(∫ r in (0 : ℝ)..R, (r : ℂ)^9*J₃ r)+
        (c-ζ)*(∫ r in (0 : ℝ)..R, (r : ℂ)^11*J₄ r) := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi₃ (hi₄.const_mul (c-ζ))]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [spectralSecondSource,J₃,J₄,η]
    ring
  rw [hflux,hsource]
  change (∫ r, J₁ r ∂radialPressureMeasure R)+
    η*(∫ r, J₃ r ∂spectralAngularMeasure R)+
    (c-ζ)*(∫ r, J₄ r ∂radialPressureMeasure R)+
    (∫ r, J₂ r ∂radialPressureMeasure R)=β at hbal
  rw [spectral_radial_complex_integral R hR.le,
    spectral_angular_complex_integral R hR.le,
    spectral_radial_complex_integral R hR.le,
    spectral_radial_complex_integral R hR.le] at hbal
  linear_combination hbal

theorem spectralSecond_boundaryFlux (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ) (f : 𝓢(ℝ,ℂ))
    (he : spectralHarmonicPairComplexForm ell R w u (spectralSecondTest ell R f)=
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ B
        (spectralHarmonicObservation ell R hR u)) (spectralSecondTest ell R f)) :
    (∫ r in (0 : ℝ)..R, star (deriv f r)*spectralSecondFlux ell R w a u r)=
      star (f R)*(B (spectralHarmonicPairTraces ell R hR u)).2-
        (∫ r in (0 : ℝ)..R, star (f r)*spectralSecondSource ell R w u c ζ r) :=
  spectralSecondBoundaryBalance_to_flux ell R hR w a u c ζ f _
    (spectralSecondTest_boundaryBalance ell R hR w a u c ζ B f he)

theorem spectralFirstBoundaryBalance_to_flux (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ) (f : 𝓢(ℝ,ℂ))
    (he : spectralHarmonicPairComplexForm ell R w u (spectralFirstTest ell R f)=
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ B
        (spectralHarmonicObservation ell R hR u)) (spectralFirstTest ell R f)) :
    (∫ r in (0 : ℝ)..R, star (deriv f r)*
      spectralSecondFlux ell R w (spectralNegWeight a) (spectralSwapPair ell R u) r)=
      star (f R)*(B (spectralHarmonicPairTraces ell R hR u)).1-
        (∫ r in (0 : ℝ)..R, star (f r)*
        spectralSecondSource ell R w (spectralSwapPair ell R u) (-c) (-ζ) r) := by
  have hb := spectralFirstTest_boundaryBalance ell R hR w a u c ζ B f he
  apply spectralSecondBoundaryBalance_to_flux ell R hR w (spectralNegWeight a)
    (spectralSwapPair ell R u) (-c) (-ζ) f
    (star (f R)*(B (spectralHarmonicPairTraces ell R hR u)).1)
  change (∫ r, star (deriv f r)*(w.density r • spectralHarmonicDerivative ell R u.fst r)
      ∂radialPressureMeasure R) +
    (((ell : ℝ)*(ell+10) : ℝ) : ℂ)*
      (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.fst r)
        ∂spectralAngularMeasure R) +
    (-c- -ζ)*(∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.snd r)
      ∂radialPressureMeasure R) +
    (∫ r, star (deriv f r)*(-a.density r • spectralHarmonicValue ell R u.snd r)
      ∂radialPressureMeasure R)=star (f R)*(B (spectralHarmonicPairTraces ell R hR u)).1
  simp only [neg_smul,mul_neg,integral_neg]
  linear_combination hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTestPrimitive
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compactly supported primitives for the radial weak-flux equation. -/

open Set MeasureTheory
open scoped ContDiff
namespace DefocusingNLS

theorem spectralTestPrimitive (a b : ℝ) (ψ : ℝ → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hs : Function.support ψ ⊆ Ioo a b)
    (hz : ∫ x, ψ x = 0) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧
      tsupport Φ ⊆ Icc a b ∧ ∀ x, deriv Φ x = ψ x := by
  let Φ := fun t => ∫ x in a..t, ψ x
  have hd (t : ℝ) : HasDerivAt Φ (ψ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hψ.continuous.intervalIntegrable a t)
      hψ.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hψ.continuous.continuousAt
  have he : deriv Φ=ψ := funext (fun t => (hd t).deriv)
  have hc : ContDiff ℝ ∞ Φ := contDiff_infty_iff_deriv.mpr
    ⟨fun t => (hd t).differentiableAt,by simpa only [he] using hψ⟩
  have hzero (t : ℝ) (ht : t ∉ Icc a b) : Φ t=0 := by
    rcases not_and_or.mp ht with ht | ht
    · have hta : t < a := lt_of_not_ge ht
      change (∫ x in a..t, ψ x)=0
      rw [intervalIntegral.integral_symm]
      have hi : (∫ x in t..a, ψ x)=0 := by
        calc
          (∫ x in t..a, ψ x) = ∫ _ in t..a, (0 : ℝ) := by
            apply intervalIntegral.integral_congr_Ioo_of_le hta.le
            intro x hx
            apply Function.notMem_support.mp
            intro hxs
            exact (not_lt_of_ge (hs hxs).1.le) hx.2
          _ = 0 := intervalIntegral.integral_zero
      rw [hi,neg_zero]
    · have hbt : b < t := lt_of_not_ge ht
      change (∫ x in a..t, ψ x)=0
      rw [intervalIntegral.integral_eq_integral_of_support_subset
        (fun x hx => ⟨(hs hx).1,(hs hx).2.le.trans hbt.le⟩),hz]
  have hsup : Function.support Φ ⊆ Icc a b := by
    intro t ht
    by_contra h
    exact ht (hzero t h)
  exact ⟨Φ,hc,HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsup,
    closure_minimal hsup isClosed_Icc,fun t => (hd t).deriv⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCompactRadialTest
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Real compact tests as Schwartz functions and as full-line radial integrals. -/

open Set MeasureTheory
open scoped SchwartzMap ContDiff
namespace DefocusingNLS

theorem spectralRealSchwartzTest_apply (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (r : ℝ) :
    spectralRealSchwartzTest φ hφ hc r=(φ r : ℂ) := rfl

theorem spectralRealSchwartzTest_deriv (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (r : ℝ) :
    deriv (spectralRealSchwartzTest φ hφ hc) r=((deriv φ r : ℝ) : ℂ) :=
  ((hφ.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) r).hasDerivAt.ofReal_comp).deriv

theorem spectralCompactTest_integral (R : ℝ) (φ : ℝ → ℝ) (F : ℝ → ℂ)
    (hs : tsupport φ ⊆ Ioo 0 R) :
    (∫ r in (0 : ℝ)..R, φ r • F r)=∫ r, φ r • F r := by
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro r hr
  have hn : φ r ≠ 0 := by
    intro hz
    exact hr (by simp only [hz,zero_smul])
  have h := hs (subset_tsupport φ hn)
  exact ⟨h.1,h.2.le⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralUnitTest
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A unit-integral smooth test strictly inside each nonempty radial interval. -/

open Set MeasureTheory
open scoped ContDiff
namespace DefocusingNLS

theorem spectralUnitTest (a b : ℝ) (hab : a < b) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
      tsupport β ⊆ Ioo a b ∧ ∫ x, β x = 1 := by
  let f : ContDiffBump ((a+b)/2) :=
    { rIn := (b-a)/8
      rOut := (b-a)/4
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  refine ⟨f.normed volume,f.contDiff_normed,f.hasCompactSupport_normed,?_,f.integral_normed⟩
  rw [f.tsupport_normed_eq]
  intro x hx
  have hx' : |x-(a+b)/2| ≤ (b-a)/4 := by
    simpa only [Metric.mem_closedBall,Real.dist_eq,f] using hx
  constructor <;> linarith [(abs_le.mp hx').1,(abs_le.mp hx').2]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeakFluxConstant
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A locally integrable flux with zero weak derivative is constant on an interval. -/

open Set MeasureTheory
open scoped ContDiff
namespace DefocusingNLS

theorem spectralWeakFlux_constant (a b : ℝ) (hab : a < b) (F : ℝ → ℂ)
    (hF : LocallyIntegrable F)
    (hw : ∀ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ Icc a b → ∫ x, deriv Φ x • F x = 0) :
    ∃ c : ℂ, ∀ᵐ x, x ∈ Ioo a b → F x=c := by
  obtain ⟨β,hβ,hβc,hβs,hβi⟩ := spectralUnitTest a b hab
  let c : ℂ := ∫ x, β x • F x
  refine ⟨c,?_⟩
  have hfc : LocallyIntegrable (fun x => F x-c) := hF.sub (locallyIntegrable_const c)
  have hz := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hfc.locallyIntegrableOn (Ioo a b))
  have ha : ∀ᵐ x, x ∈ Ioo a b → F x-c=0 := by
    apply hz
    intro φ hφ hφc hφs
    let d : ℝ := ∫ x, φ x
    let ψ := fun x => φ x-d*β x
    have hd : ContDiff ℝ ∞ ψ := hφ.sub (contDiff_const.mul hβ)
    have hψs : Function.support ψ ⊆ Ioo a b := by
      intro x hx
      by_contra h
      have h1 : φ x=0 := Function.notMem_support.mp (fun hx => h (hφs (subset_tsupport _ hx)))
      have h2 : β x=0 := Function.notMem_support.mp (fun hx => h (hβs (subset_tsupport _ hx)))
      exact hx (by simp [ψ,h1,h2])
    have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
    have hβi' : Integrable β := hβ.continuous.integrable_of_hasCompactSupport hβc
    have hψi : ∫ x, ψ x=0 := by
      simp only [ψ]
      rw [integral_sub hφi (hβi'.const_mul d),integral_const_mul,hβi,mul_one]
      exact sub_self d
    obtain ⟨Φ,hΦ,hΦc,hΦs,hΦd⟩ := spectralTestPrimitive a b ψ hd hψs hψi
    have hp : ∫ x, ψ x • F x=0 := by
      simpa only [hΦd] using hw Φ hΦ hΦc hΦs
    have hφF := hF.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    have hβF := hF.integrable_smul_left_of_hasCompactSupport hβ.continuous hβc
    have hrel : (∫ x, φ x • F x)=d • c := by
      have he : (∫ x, ψ x • F x)=(∫ x, φ x • F x)-d • c := by
        have heq : (fun x => ψ x • F x)=
            (fun x => φ x • F x-d • (β x • F x)) := by
          funext x
          dsimp only [ψ]
          rw [sub_smul,smul_smul]
        rw [heq,integral_sub,integral_smul]
        · exact hφF
        · exact hβF.smul d
      rw [he] at hp
      exact sub_eq_zero.mp hp
    simp only [smul_sub]
    rw [integral_sub hφF (hφi.smul_const c),integral_smul_const,hrel,sub_self]
  filter_upwards [ha] with x hx hxab
  exact sub_eq_zero.mp (hx hxab)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeakFluxPrimitive
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The continuous primitive represented by an inhomogeneous weak flux. -/

open Set MeasureTheory
open scoped ContDiff
namespace DefocusingNLS

theorem spectralCompactTest_integrationByParts (φ : ℝ → ℝ) (P G : ℝ → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hP : ∀ x, HasDerivAt P (G x) x) (hG : Continuous G) :
    (∫ x, deriv φ x • P x) = -(∫ x, φ x • G x) := by
  have hPc : Continuous P := (show Differentiable ℝ P from fun x => (hP x).differentiableAt).continuous
  have hφd : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hp := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt)
    (fun x _ => hP x)
    (hG.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc)
    (hPc.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφd hφc.deriv)
    (hPc.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc)
  simpa only [neg_neg,ContinuousLinearMap.lsmul_apply] using congrArg Neg.neg hp.symm

theorem spectralWeakFlux_primitive (a b : ℝ) (hab : a < b) (F G : ℝ → ℂ)
    (hF : LocallyIntegrable F) (hG : Continuous G)
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Icc a b → (∫ x, deriv φ x • F x) = -(∫ x, φ x • G x)) :
    ∃ P : ℝ → ℂ, (∀ x, HasDerivAt P (G x) x) ∧
      ∀ᵐ x, x ∈ Ioo a b → F x=P x := by
  let P := fun t => ∫ x in a..t, G x
  have hd (x : ℝ) : HasDerivAt P (G x) x :=
    intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable a x)
      hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have hc : Continuous P := (show Differentiable ℝ P from fun x => (hd x).differentiableAt).continuous
  obtain ⟨c,he⟩ := spectralWeakFlux_constant a b hab (fun x => F x-P x)
    (hF.sub (hc.locallyIntegrable (μ := volume))) (by
      intro φ hφ hφc hφs
      have h1 := hF.integrable_smul_left_of_hasCompactSupport
        (hφ.continuous_deriv (by simp)) hφc.deriv
      have h2 := (hc.locallyIntegrable (μ := volume)).integrable_smul_left_of_hasCompactSupport
        (hφ.continuous_deriv (by simp)) hφc.deriv
      simp only [smul_sub]
      rw [integral_sub h1 h2,hw φ hφ hφc hφs,
        spectralCompactTest_integrationByParts φ P G hφ hφc hd hG,sub_self])
  refine ⟨fun x => P x+c,fun x => (hd x).add_const c,?_⟩
  filter_upwards [he] with x hx hxab
  have heq : F x=c+P x := sub_eq_iff_eq_add.mp (hx hxab)
  simpa only [add_comm] using heq

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralInteriorFluxPrimitive
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Localize a weak-flux primitive on an interval that stays outside the core. -/

open Set MeasureTheory
open scoped ContDiff
namespace DefocusingNLS

theorem spectralInteriorFlux_primitive (L R a b : ℝ) (ha : L < a) (hab : a < b) (hb : b < R)
    (F G : ℝ → ℂ) (hF : LocallyIntegrableOn F (Ioo L R))
    (hG : ContinuousOn G (Ioo L R))
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo L R → (∫ x, deriv φ x • F x)=-(∫ x, φ x • G x)) :
    ∃ P : ℝ → ℂ, (∀ x ∈ Ioo a b, HasDerivAt P (G x) x) ∧
      ∀ᵐ x, x ∈ Ioo a b → F x=P x := by
  have hsub : Icc a b ⊆ Ioo L R := fun x hx => ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
  let clamp := fun x : ℝ => max a (min b x)
  have hclamp (x : ℝ) : clamp x ∈ Icc a b :=
    ⟨le_max_left _ _,max_le hab.le (min_le_left _ _)⟩
  have hfix (x : ℝ) (hx : x ∈ Icc a b) : clamp x=x := by
    dsimp only [clamp]
    rw [min_eq_right hx.2,max_eq_right hx.1]
  let F₀ := (Icc a b).indicator F
  let G₀ := fun x => G (clamp x)
  have hF₀ : LocallyIntegrable F₀ := by
    apply Integrable.locallyIntegrable
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      (hF.integrableOn_compact_subset hsub isCompact_Icc)
  have hG₀ : Continuous G₀ :=
    hG.comp_continuous (by fun_prop) (fun x => hsub (hclamp x))
  obtain ⟨P,hP,he⟩ := spectralWeakFlux_primitive a b hab F₀ G₀ hF₀ hG₀ (by
    intro φ hφ hφc hφs
    have hFtest : (fun x => deriv φ x • F₀ x)=(fun x => deriv φ x • F x) := by
      funext x
      by_cases hx : x ∈ Icc a b
      · simp only [F₀,indicator_of_mem hx]
      · have hzero : deriv φ x=0 := image_eq_zero_of_notMem_tsupport
          (fun h => hx (hφs (tsupport_deriv_subset h)))
        simp only [hzero,zero_smul]
    have hGtest : (fun x => φ x • G₀ x)=(fun x => φ x • G x) := by
      funext x
      by_cases hx : x ∈ Icc a b
      · simp only [G₀,hfix x hx]
      · have hzero : φ x=0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h))
        simp only [hzero,zero_smul]
    rw [hFtest,hGtest]
    exact hw φ hφ hφc (hφs.trans hsub))
  refine ⟨P,fun x hx => ?_,?_⟩
  · simpa only [G₀,hfix x ⟨hx.1.le,hx.2.le⟩] using hP x
  · filter_upwards [he] with x hx hxab
    have h := hx hxab
    simpa only [F₀,indicator_of_mem (show x ∈ Icc a b from ⟨hxab.1.le,hxab.2.le⟩)] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFirstFluxPrimitive
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The first flux has a classical primitive on every exterior annulus. -/

open Set MeasureTheory
open scoped SchwartzMap ContDiff
namespace DefocusingNLS

theorem spectralFirstFlux_primitive (ell : ℕ) (R l α β : ℝ) (hR : 0 < R)
    (hl : 0 < l) (hα : l < α) (hαβ : α < β) (hβ : β < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hw : ContinuousOn w.density (Ioo 0 R)) (ha : ContinuousOn a.density (Ioo 0 R))
    (he : ∀ v : spectralHarmonicCoreSubspace ell R l,
      spectralHarmonicPairComplexForm ell R w u v=
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ B
        (spectralHarmonicObservation ell R hR u)) v) :
    ∃ P : ℝ → ℂ,
      (∀ x ∈ Ioo α β, HasDerivAt P
        (spectralSecondContinuousSource ell R hR w (spectralSwapPair ell R u) (-c) (-ζ) x) x) ∧
      ∀ᵐ x, x ∈ Ioo α β →
        spectralSecondFlux ell R w (spectralNegWeight a) (spectralSwapPair ell R u) x=P x := by
  have hsub : Ioo l R ⊆ Ioo 0 R := fun x hx => ⟨hl.trans hx.1,hx.2⟩
  apply spectralInteriorFlux_primitive l R α β hα hαβ hβ
    (spectralSecondFlux ell R w (spectralNegWeight a) (spectralSwapPair ell R u))
    (spectralSecondContinuousSource ell R hR w (spectralSwapPair ell R u) (-c) (-ζ))
    ((spectralSecondFlux_locallyIntegrableOn ell R w (spectralNegWeight a)
      (spectralSwapPair ell R u) hw ha.neg).mono_set hsub)
    ((spectralSecondContinuousSource_continuousOn ell R hR w
      (spectralSwapPair ell R u) (-c) (-ζ) hw).mono hsub)
  intro φ hφ hφc hφs
  let f := spectralRealSchwartzTest φ hφ hφc
  have hzero (r : ℝ) (hr : r ≤ l) : f r=0 := by
    have hz : φ r=0 := image_eq_zero_of_notMem_tsupport
      (fun h => (not_lt_of_ge hr) (hφs h).1)
    simp only [f,spectralRealSchwartzTest_apply,hz,Complex.ofReal_zero]
  have hφR : φ R=0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl R) (hφs h).2)
  have hfR : f R=0 := by simp only [f,spectralRealSchwartzTest_apply,hφR,Complex.ofReal_zero]
  have ht := spectralFirstBalance_to_flux ell R hR w a u c ζ B f hfR
    (he ⟨spectralFirstTest ell R f,spectralFirstTest_core ell R l f hzero⟩)
  simp only [f,spectralRealSchwartzTest_deriv,spectralRealSchwartzTest_apply,
    Complex.star_def,Complex.conj_ofReal,← Complex.real_smul] at ht
  rw [spectralCompactTest_integral R (deriv φ) _ (tsupport_deriv_subset.trans (hφs.trans hsub)),
    spectralCompactTest_integral R φ _ (hφs.trans hsub)] at ht
  have hs : (∫ x, φ x • spectralSecondSource ell R w (spectralSwapPair ell R u) (-c) (-ζ) x)=
      ∫ x, φ x • spectralSecondContinuousSource ell R hR w
        (spectralSwapPair ell R u) (-c) (-ζ) x := by
    apply integral_congr_ae
    have hae := (ae_restrict_iff' measurableSet_Icc).mp
      (spectralSecondSource_ae ell R hR w (spectralSwapPair ell R u) (-c) (-ζ))
    filter_upwards [hae] with x hx
    by_cases hmem : x ∈ Icc (0 : ℝ) R
    · rw [hx hmem]
    · have hz : φ x=0 := image_eq_zero_of_notMem_tsupport
        (fun h => hmem (Ioo_subset_Icc_self (hsub (hφs h))))
      simp only [hz,zero_smul]
  rwa [hs] at ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialDerivativeUpgrade
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Recover a classical derivative from the continuous representative of the weak radial derivative. -/

open Set MeasureTheory Filter Topology
namespace DefocusingNLS

theorem spectralRadialRepresentative_hasDerivAt (R a b : ℝ) (hR : 0 < R)
    (ha : 0 < a) (hbR : b ≤ R) (u : SpectralRadialEnergy R)
    (F : ℝ → ℂ) (hF : Continuous F)
    (hD : ∀ᵐ t, t ∈ Icc a b → spectralRadialDerivative R u t=F t)
    (x : ℝ) (hx : x ∈ Ioo a b) :
    HasDerivAt (spectralRadialRepresentative R hR u) (F x) x := by
  let P := fun t => spectralRadialPointValue R hR a ha u + ∫ s in a..t, F s
  have hd : HasDerivAt P (F x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable a x)
      hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt).const_add _
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  have he := spectralRadialPointValue_integral R a t hR ha ht.1.le
    (ht.2.le.trans hbR) u
  have hi : (∫ s in a..t, spectralRadialDerivative R u s)=∫ s in a..t, F s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hD] with s hs hst
    rw [uIoc_of_le ht.1.le] at hst
    exact hs ⟨hst.1.le,hst.2.trans ht.2.le⟩
  rw [hi] at he
  rw [spectralRadialRepresentative,dite_eq_left (ha.trans ht.1)]
  have heq := sub_eq_iff_eq_add.mp he
  simpa only [P,add_comm] using heq

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialLocalDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A locally continuous weak derivative is the classical derivative of the radial representative. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralRadialRepresentative_hasDerivAt_local (R a b : ℝ) (hR : 0 < R)
    (ha : 0 < a) (hbR : b ≤ R) (u : SpectralRadialEnergy R)
    (F : ℝ → ℂ) (hF : ContinuousOn F (Ioo a b))
    (hD : ∀ᵐ t, t ∈ Ioo a b → spectralRadialDerivative R u t=F t)
    (x : ℝ) (hx : x ∈ Ioo a b) :
    HasDerivAt (spectralRadialRepresentative R hR u) (F x) x := by
  let a' := (a+x)/2
  let b' := (x+b)/2
  have hax : a < a' ∧ a' < x := by dsimp only [a']; constructor <;> linarith [hx.1]
  have hxb : x < b' ∧ b' < b := by dsimp only [b']; constructor <;> linarith [hx.2]
  have hab' : a' ≤ b' := le_of_lt (hax.2.trans hxb.1)
  let clamp := fun t : ℝ => max a' (min b' t)
  have hc (t : ℝ) : clamp t ∈ Icc a' b' :=
    ⟨le_max_left _ _,max_le hab' (min_le_left _ _)⟩
  have hs : Icc a' b' ⊆ Ioo a b := fun t ht => ⟨hax.1.trans_le ht.1,ht.2.trans_lt hxb.2⟩
  have hfix (t : ℝ) (ht : t ∈ Icc a' b') : clamp t=t := by
    dsimp only [clamp]
    rw [min_eq_right ht.2,max_eq_right ht.1]
  have hd := spectralRadialRepresentative_hasDerivAt R a' b' hR (ha.trans hax.1)
    (hxb.2.le.trans hbR) u (fun t => F (clamp t))
    (hF.comp_continuous (by fun_prop) (fun t => hs (hc t))) (by
      filter_upwards [hD] with t ht htab
      simpa only [hfix t htab] using ht (hs htab)) x ⟨hax.2,hxb.1⟩
  simpa only [hfix x ⟨hax.2.le,hxb.1.le⟩] using hd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLocalFluxPrimitive
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Localize the weak-flux primitive strictly inside the radial domain. -/

open Set MeasureTheory
open scoped ContDiff
namespace DefocusingNLS

theorem spectralLocalFlux_primitive (R a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < R)
    (F G : ℝ → ℂ) (hF : LocallyIntegrableOn F (Ioo 0 R))
    (hG : ContinuousOn G (Ioo 0 R))
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 R → (∫ x, deriv φ x • F x)=-(∫ x, φ x • G x)) :
    ∃ P : ℝ → ℂ, (∀ x ∈ Ioo a b, HasDerivAt P (G x) x) ∧
      ∀ᵐ x, x ∈ Ioo a b → F x=P x := by
  have hsub : Icc a b ⊆ Ioo 0 R := fun x hx => ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
  let clamp := fun x : ℝ => max a (min b x)
  have hclamp (x : ℝ) : clamp x ∈ Icc a b :=
    ⟨le_max_left _ _,max_le hab.le (min_le_left _ _)⟩
  have hfix (x : ℝ) (hx : x ∈ Icc a b) : clamp x=x := by
    dsimp only [clamp]
    rw [min_eq_right hx.2,max_eq_right hx.1]
  let F₀ := (Icc a b).indicator F
  let G₀ := fun x => G (clamp x)
  have hF₀ : LocallyIntegrable F₀ := by
    apply Integrable.locallyIntegrable
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      (hF.integrableOn_compact_subset hsub isCompact_Icc)
  have hG₀ : Continuous G₀ :=
    hG.comp_continuous (by fun_prop) (fun x => hsub (hclamp x))
  obtain ⟨P,hP,he⟩ := spectralWeakFlux_primitive a b hab F₀ G₀ hF₀ hG₀ (by
    intro φ hφ hφc hφs
    have hFtest : (fun x => deriv φ x • F₀ x)=(fun x => deriv φ x • F x) := by
      funext x
      by_cases hx : x ∈ Icc a b
      · simp only [F₀,indicator_of_mem hx]
      · have hzero : deriv φ x=0 := image_eq_zero_of_notMem_tsupport
          (fun h => hx (hφs (tsupport_deriv_subset h)))
        simp only [hzero,zero_smul]
    have hGtest : (fun x => φ x • G₀ x)=(fun x => φ x • G x) := by
      funext x
      by_cases hx : x ∈ Icc a b
      · simp only [G₀,hfix x hx]
      · have hzero : φ x=0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h))
        simp only [hzero,zero_smul]
    rw [hFtest,hGtest]
    exact hw φ hφ hφc (hφs.trans hsub))
  refine ⟨P,fun x hx => ?_,?_⟩
  · simpa only [G₀,hfix x ⟨hx.1.le,hx.2.le⟩] using hP x
  · filter_upwards [he] with x hx hxab
    have h := hx hxab
    simpa only [F₀,indicator_of_mem (show x ∈ Icc a b from ⟨hxab.1.le,hxab.2.le⟩)] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSecondFluxPrimitive
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual second weak equation gives a continuous flux across every interior radius. -/

open Set MeasureTheory
open scoped SchwartzMap ContDiff
namespace DefocusingNLS

theorem spectralSecondFlux_primitive (ell : ℕ) (R l r : ℝ) (hR : 0 < R)
    (hl : 0 < l) (hlr : l < r) (hr : r < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hw : ContinuousOn w.density (Ioo 0 R)) (ha : ContinuousOn a.density (Ioo 0 R))
    (he : ∀ f : 𝓢(ℝ,ℂ),
      spectralHarmonicPairComplexForm ell R w u (spectralSecondTest ell R f)=
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ B
        (spectralHarmonicObservation ell R hR u)) (spectralSecondTest ell R f)) :
    ∃ P : ℝ → ℂ,
      (∀ x ∈ Ioo l r, HasDerivAt P (spectralSecondContinuousSource ell R hR w u c ζ x) x) ∧
      ∀ᵐ x, x ∈ Ioo l r → spectralSecondFlux ell R w a u x=P x := by
  apply spectralLocalFlux_primitive R l r hl hlr hr
    (spectralSecondFlux ell R w a u) (spectralSecondContinuousSource ell R hR w u c ζ)
    (spectralSecondFlux_locallyIntegrableOn ell R w a u hw ha)
    (spectralSecondContinuousSource_continuousOn ell R hR w u c ζ hw)
  intro φ hφ hφc hφs
  let f := spectralRealSchwartzTest φ hφ hφc
  have hφR : φ R=0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl R) (hφs h).2)
  have hfR : f R=0 := by simp only [f,spectralRealSchwartzTest_apply,hφR,Complex.ofReal_zero]
  have hbal := spectralSecondTest_balance ell R hR w a u c ζ B f hfR (he f)
  have ht := spectralSecondBalance_to_flux ell R hR w a u c ζ f hbal
  simp only [f,spectralRealSchwartzTest_deriv,spectralRealSchwartzTest_apply,
    Complex.star_def,Complex.conj_ofReal,← Complex.real_smul] at ht
  rw [spectralCompactTest_integral R (deriv φ) _ (tsupport_deriv_subset.trans hφs),
    spectralCompactTest_integral R φ _ hφs] at ht
  have hs : (∫ x, φ x • spectralSecondSource ell R w u c ζ x)=
      ∫ x, φ x • spectralSecondContinuousSource ell R hR w u c ζ x := by
    apply integral_congr_ae
    have hae := (ae_restrict_iff' measurableSet_Icc).mp
      (spectralSecondSource_ae ell R hR w u c ζ)
    filter_upwards [hae] with x hx
    by_cases hmem : x ∈ Icc (0 : ℝ) R
    · rw [hx hmem]
    · have hz : φ x=0 := image_eq_zero_of_notMem_tsupport
        (fun h => hmem (Ioo_subset_Icc_self (hφs h)))
      simp only [hz,zero_smul]
  rwa [hs] at ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSecondFluxDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Recover the classical second derivative coordinate from its continuous weighted flux. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralSecondFlux_hasDerivAt (ell : ℕ) (R l r : ℝ) (hR : 0 < R)
    (hl : 0 < l) (hr : r ≤ R) (w a : SpectralHarmonicWeight R)
    (u : SpectralHarmonicPair ell R) (P : ℝ → ℂ)
    (hw : ContinuousOn w.density (Ioo l r)) (ha : ContinuousOn a.density (Ioo l r))
    (hpos : ∀ x ∈ Ioo l r, 0 < w.density x) (hP : ContinuousOn P (Ioo l r))
    (hflux : ∀ᵐ x, x ∈ Ioo l r → spectralSecondFlux ell R w a u x=P x)
    (x : ℝ) (hx : x ∈ Ioo l r) :
    HasDerivAt (spectralHarmonicRepresentative ell R hR u.snd)
      (spectralSecondDerivativeValue ell R hR w a u P x) x := by
  have hs : Ioo l r ⊆ Ioo 0 R := fun t ht => ⟨hl.trans ht.1,ht.2.trans_le hr⟩
  have hn (t : ℝ) (ht : t ∈ Ioo l r) : (t : ℂ)^11 ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (hl.trans ht.1).ne')
  have hm (t : ℝ) (ht : t ∈ Ioo l r) : (w.density t : ℂ) ≠ 0 :=
    by exact_mod_cast (hpos t ht).ne'
  have hF : ContinuousOn (spectralSecondDerivativeValue ell R hR w a u P) (Ioo l r) :=
    ((hP.div (Complex.continuous_ofReal.continuousOn.pow 11) hn).sub
      ((Complex.continuous_ofReal.comp_continuousOn ha).mul
        ((spectralHarmonicRepresentative_continuousOn ell R hR u.fst).mono hs))).div
          (Complex.continuous_ofReal.comp_continuousOn hw) hm
  have hf := (ae_restrict_iff' measurableSet_Icc).mp
    (spectralHarmonicRepresentative_ae ell R hR u.fst)
  apply spectralRadialRepresentative_hasDerivAt_local R l r hR hl hr
    (spectralHarmonicRadialForget ell R u.snd) _ hF _ x hx
  filter_upwards [hflux,hf] with t ht hf htmem
  have hft := hf (Ioo_subset_Icc_self (hs htmem))
  change spectralHarmonicDerivative ell R u.snd t = _
  apply (eq_div_iff (hm t htmem)).mpr
  have he : (w.density t : ℂ)*spectralHarmonicDerivative ell R u.snd t +
      (a.density t : ℂ)*spectralHarmonicRepresentative ell R hR u.fst t = P t/(t : ℂ)^11 := by
    apply (eq_div_iff (hn t htmem)).mpr
    simpa only [spectralSecondFlux,Complex.real_smul,← hft,mul_comm] using ht htmem
  linear_combination he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSecondClassicalFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weak flux equals the flux of the classical radial representative. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralSecondDerivativeValue_continuousOn (ell : ℕ) (R l r : ℝ) (hR : 0 < R)
    (hl : 0 < l) (hr : r ≤ R) (w a : SpectralHarmonicWeight R)
    (u : SpectralHarmonicPair ell R) (P : ℝ → ℂ)
    (hw : ContinuousOn w.density (Ioo l r)) (ha : ContinuousOn a.density (Ioo l r))
    (hpos : ∀ x ∈ Ioo l r, 0 < w.density x) (hP : ContinuousOn P (Ioo l r)) :
    ContinuousOn (spectralSecondDerivativeValue ell R hR w a u P) (Ioo l r) := by
  have hs : Ioo l r ⊆ Ioo 0 R := fun t ht => ⟨hl.trans ht.1,ht.2.trans_le hr⟩
  exact ((hP.div (Complex.continuous_ofReal.continuousOn.pow 11)
    (fun t ht => pow_ne_zero _ (by exact_mod_cast (hl.trans ht.1).ne'))).sub
      ((Complex.continuous_ofReal.comp_continuousOn ha).mul
        ((spectralHarmonicRepresentative_continuousOn ell R hR u.fst).mono hs))).div
          (Complex.continuous_ofReal.comp_continuousOn hw)
          (fun t ht => by exact_mod_cast (hpos t ht).ne')

theorem spectralSecondClassicalFlux_eq (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (P : ℝ → ℂ)
    (x : ℝ) (hx : x ≠ 0) (hw : w.density x ≠ 0)
    (hd : HasDerivAt (spectralHarmonicRepresentative ell R hR u.snd)
      (spectralSecondDerivativeValue ell R hR w a u P x) x) :
    spectralSecondClassicalFlux ell R hR w a u x=P x := by
  unfold spectralSecondClassicalFlux
  rw [hd.deriv]
  dsimp only [spectralSecondDerivativeValue]
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hw' : (w.density x : ℂ) ≠ 0 := by exact_mod_cast hw
  field_simp
  ring

theorem spectralSecond_classical (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hw : ContinuousOn w.density (Ioo 0 R)) (ha : ContinuousOn a.density (Ioo 0 R))
    (hpos : ∀ x ∈ Ioo 0 R, 0 < w.density x)
    (he : ∀ f : 𝓢(ℝ,ℂ),
      spectralHarmonicPairComplexForm ell R w u (spectralSecondTest ell R f)=
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ B
        (spectralHarmonicObservation ell R hR u)) (spectralSecondTest ell R f)) :
    DifferentiableOn ℝ (spectralHarmonicRepresentative ell R hR u.snd) (Ioo 0 R) ∧
      ContinuousOn (deriv (spectralHarmonicRepresentative ell R hR u.snd)) (Ioo 0 R) ∧
      ∀ x ∈ Ioo 0 R, HasDerivAt (spectralSecondClassicalFlux ell R hR w a u)
        (spectralSecondContinuousSource ell R hR w u c ζ x) x := by
  have hlocal (x : ℝ) (hx : x ∈ Ioo 0 R) :
      DifferentiableAt ℝ (spectralHarmonicRepresentative ell R hR u.snd) x ∧
      ContinuousAt (deriv (spectralHarmonicRepresentative ell R hR u.snd)) x ∧
      HasDerivAt (spectralSecondClassicalFlux ell R hR w a u)
        (spectralSecondContinuousSource ell R hR w u c ζ x) x := by
    let l := x/2
    let r := (x+R)/2
    have hl : 0 < l := by dsimp only [l] <;> linarith [hx.1]
    have hxl : l < x := by dsimp only [l] <;> linarith [hx.1]
    have hxr : x < r := by dsimp only [r] <;> linarith [hx.2]
    have hr : r < R := by dsimp only [r] <;> linarith [hx.2]
    have hs : Ioo l r ⊆ Ioo 0 R := fun t ht => ⟨hl.trans ht.1,ht.2.trans hr⟩
    obtain ⟨P,hP,hflux⟩ := spectralSecondFlux_primitive ell R l r hR hl (hxl.trans hxr) hr
      w a u c ζ B hw ha he
    have hPc : ContinuousOn P (Ioo l r) := fun t ht => (hP t ht).continuousAt.continuousWithinAt
    have hd (t : ℝ) (ht : t ∈ Ioo l r) := spectralSecondFlux_hasDerivAt ell R l r hR
      hl hr.le w a u P (hw.mono hs) (ha.mono hs) (fun s hs' => hpos s (hs hs')) hPc hflux t ht
    have heq (t : ℝ) (ht : t ∈ Ioo l r) :
        spectralSecondClassicalFlux ell R hR w a u t=P t :=
      spectralSecondClassicalFlux_eq ell R hR w a u P t (hl.trans ht.1).ne'
        (hpos t (hs ht)).ne' (hd t ht)
    refine ⟨(hd x ⟨hxl,hxr⟩).differentiableAt,?_,?_⟩
    · have hDc := spectralSecondDerivativeValue_continuousOn ell R l r hR hl hr.le
        w a u P (hw.mono hs) (ha.mono hs) (fun s hs' => hpos s (hs hs')) hPc
      exact (hDc.congr (fun t ht => (hd t ht).deriv)).continuousAt
        (Ioo_mem_nhds hxl hxr)
    · apply (hP x ⟨hxl,hxr⟩).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hxl hxr] with t ht
      exact heq t ht
  exact ⟨fun x hx => (hlocal x hx).1.differentiableWithinAt,
    fun x hx => (hlocal x hx).2.1.continuousWithinAt,fun x hx => (hlocal x hx).2.2⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLocalClassicalFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Recover a classical scalar channel on any positive annulus from a flux primitive. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLocalFlux_classical (ell : ℕ) (R l r : ℝ) (hR : 0 < R)
    (hl : 0 < l) (hr : r ≤ R) (w a : SpectralHarmonicWeight R)
    (u : SpectralHarmonicPair ell R) (P G : ℝ → ℂ)
    (hw : ContinuousOn w.density (Ioo l r)) (ha : ContinuousOn a.density (Ioo l r))
    (hpos : ∀ x ∈ Ioo l r, 0 < w.density x)
    (hP : ∀ x ∈ Ioo l r, HasDerivAt P (G x) x)
    (hflux : ∀ᵐ x, x ∈ Ioo l r → spectralSecondFlux ell R w a u x=P x) :
    (∀ x ∈ Ioo l r, DifferentiableAt ℝ (spectralHarmonicRepresentative ell R hR u.snd) x) ∧
      ContinuousOn (deriv (spectralHarmonicRepresentative ell R hR u.snd)) (Ioo l r) ∧
      ∀ x ∈ Ioo l r, HasDerivAt (spectralSecondClassicalFlux ell R hR w a u) (G x) x := by
  have hPc : ContinuousOn P (Ioo l r) := fun x hx => (hP x hx).continuousAt.continuousWithinAt
  have hd (x : ℝ) (hx : x ∈ Ioo l r) :=
    spectralSecondFlux_hasDerivAt ell R l r hR hl hr w a u P hw ha hpos hPc hflux x hx
  have hDc := spectralSecondDerivativeValue_continuousOn ell R l r hR hl hr w a u P hw ha hpos hPc
  refine ⟨fun x hx => (hd x hx).differentiableAt,hDc.congr (fun x hx => (hd x hx).deriv),?_⟩
  intro x hx
  apply (hP x hx).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact spectralSecondClassicalFlux_eq ell R hR w a u P y (hl.trans hy.1).ne'
    (hpos y hy).ne' (hd y hy)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFirstClassicalFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact weak equation gives a classical first channel throughout the exterior. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralFirst_classical (ell : ℕ) (R l : ℝ) (hR : 0 < R) (hl : 0 < l)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hw : ContinuousOn w.density (Ioo 0 R)) (ha : ContinuousOn a.density (Ioo 0 R))
    (hpos : ∀ x ∈ Ioo 0 R, 0 < w.density x)
    (he : ∀ v : spectralHarmonicCoreSubspace ell R l,
      spectralHarmonicPairComplexForm ell R w u v=
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ B
        (spectralHarmonicObservation ell R hR u)) v) :
    DifferentiableOn ℝ (spectralHarmonicRepresentative ell R hR u.fst) (Ioo l R) ∧
      ContinuousOn (deriv (spectralHarmonicRepresentative ell R hR u.fst)) (Ioo l R) ∧
      ∀ x ∈ Ioo l R,
        HasDerivAt (spectralSecondClassicalFlux ell R hR w (spectralNegWeight a) (spectralSwapPair ell R u))
          (spectralSecondContinuousSource ell R hR w (spectralSwapPair ell R u) (-c) (-ζ) x) x := by
  have hlocal (x : ℝ) (hx : x ∈ Ioo l R) :
      DifferentiableAt ℝ (spectralHarmonicRepresentative ell R hR u.fst) x ∧
      ContinuousAt (deriv (spectralHarmonicRepresentative ell R hR u.fst)) x ∧
      HasDerivAt (spectralSecondClassicalFlux ell R hR w (spectralNegWeight a) (spectralSwapPair ell R u))
        (spectralSecondContinuousSource ell R hR w (spectralSwapPair ell R u) (-c) (-ζ) x) x := by
    let α := (l+x)/2
    let β := (x+R)/2
    have hα : l < α := by dsimp only [α] <;> linarith [hx.1]
    have hαx : α < x := by dsimp only [α] <;> linarith [hx.1]
    have hxβ : x < β := by dsimp only [β] <;> linarith [hx.2]
    have hβ : β < R := by dsimp only [β] <;> linarith [hx.2]
    have hs : Ioo α β ⊆ Ioo 0 R := fun t ht => ⟨(hl.trans hα).trans ht.1,ht.2.trans hβ⟩
    obtain ⟨P,hP,hflux⟩ := spectralFirstFlux_primitive ell R l α β hR hl hα
      (hαx.trans hxβ) hβ w a u c ζ B hw ha he
    obtain ⟨hdf,hdc,hdF⟩ := spectralLocalFlux_classical ell R α β hR (hl.trans hα) hβ.le
      w (spectralNegWeight a) (spectralSwapPair ell R u) P
      (spectralSecondContinuousSource ell R hR w (spectralSwapPair ell R u) (-c) (-ζ))
      (hw.mono hs) (ha.neg.mono hs) (fun t ht => hpos t (hs ht)) hP hflux
    exact ⟨hdf x ⟨hαx,hxβ⟩,hdc.continuousAt (Ioo_mem_nhds hαx hxβ),hdF x ⟨hαx,hxβ⟩⟩
  exact ⟨fun x hx => (hlocal x hx).1.differentiableWithinAt,
    fun x hx => (hlocal x hx).2.1.continuousWithinAt,fun x hx => (hlocal x hx).2.2⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClassicalFluxAE
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The classical flux agrees almost everywhere with the original completed flux. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralLocalFlux_classical_ae (ell : ℕ) (R l r : ℝ) (hR : 0 < R)
    (hl : 0 < l) (hr : r ≤ R) (w a : SpectralHarmonicWeight R)
    (u : SpectralHarmonicPair ell R) (P : ℝ → ℂ)
    (hw : ContinuousOn w.density (Ioo l r)) (ha : ContinuousOn a.density (Ioo l r))
    (hpos : ∀ x ∈ Ioo l r, 0 < w.density x) (hP : ContinuousOn P (Ioo l r))
    (hflux : ∀ᵐ x, x ∈ Ioo l r → spectralSecondFlux ell R w a u x=P x) :
    ∀ᵐ x, x ∈ Ioo l r →
      spectralSecondFlux ell R w a u x=spectralSecondClassicalFlux ell R hR w a u x := by
  filter_upwards [hflux] with x hx hxr
  rw [hx hxr]
  exact (spectralSecondClassicalFlux_eq ell R hR w a u P x (hl.trans hxr.1).ne'
    (hpos x hxr).ne' (spectralSecondFlux_hasDerivAt ell R l r hR hl hr w a u P
      hw ha hpos hP hflux x hxr)).symm

theorem spectralSecondClassicalFlux_ae (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hw : ContinuousOn w.density (Ioo 0 R)) (ha : ContinuousOn a.density (Ioo 0 R))
    (hpos : ∀ x ∈ Ioo 0 R, 0 < w.density x)
    (he : ∀ f : 𝓢(ℝ,ℂ),
      spectralHarmonicPairComplexForm ell R w u (spectralSecondTest ell R f)=
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ B
        (spectralHarmonicObservation ell R hR u)) (spectralSecondTest ell R f)) :
    ∀ᵐ x, x ∈ Ioo 0 R →
      spectralSecondFlux ell R w a u x=spectralSecondClassicalFlux ell R hR w a u x := by
  apply ae_of_mem_of_ae_of_mem_inter_Ioo
  intro l r hl hr hlr
  obtain ⟨P,hP,hflux⟩ := spectralSecondFlux_primitive ell R l r hR hl.1 hlr hr.2 w a u c ζ B hw ha he
  have hs : Ioo l r ⊆ Ioo 0 R := fun x hx => ⟨hl.1.trans hx.1,hx.2.trans hr.2⟩
  have hlocal := spectralLocalFlux_classical_ae ell R l r hR hl.1 hr.2.le w a u P
    (hw.mono hs) (ha.mono hs) (fun x hx => hpos x (hs hx))
    (fun x hx => (hP x hx).continuousAt.continuousWithinAt) hflux
  filter_upwards [hlocal] with x hx hxr
  exact hx hxr.2

theorem spectralFirstClassicalFlux_ae (ell : ℕ) (R l : ℝ) (hR : 0 < R) (hl : 0 < l)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hw : ContinuousOn w.density (Ioo 0 R)) (ha : ContinuousOn a.density (Ioo 0 R))
    (hpos : ∀ x ∈ Ioo 0 R, 0 < w.density x)
    (he : ∀ v : spectralHarmonicCoreSubspace ell R l,
      spectralHarmonicPairComplexForm ell R w u v=
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ B
        (spectralHarmonicObservation ell R hR u)) v) :
    ∀ᵐ x, x ∈ Ioo l R →
      spectralSecondFlux ell R w (spectralNegWeight a) (spectralSwapPair ell R u) x=
        spectralSecondClassicalFlux ell R hR w (spectralNegWeight a) (spectralSwapPair ell R u) x := by
  apply ae_of_mem_of_ae_of_mem_inter_Ioo
  intro α β hα hβ hαβ
  obtain ⟨P,hP,hflux⟩ := spectralFirstFlux_primitive ell R l α β hR hl hα.1 hαβ hβ.2 w a u c ζ B hw ha he
  have hs : Ioo α β ⊆ Ioo 0 R := fun x hx => ⟨(hl.trans hα.1).trans hx.1,hx.2.trans hβ.2⟩
  have hlocal := spectralLocalFlux_classical_ae ell R α β hR (hl.trans hα.1) hβ.2.le
    w (spectralNegWeight a) (spectralSwapPair ell R u) P
    (hw.mono hs) (ha.neg.mono hs) (fun x hx => hpos x (hs hx))
    (fun x hx => (hP x hx).continuousAt.continuousWithinAt) hflux
  filter_upwards [hlocal] with x hx hxr
  exact hx hxr.2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClosedFluxPrimitive
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Extend a classical flux to the endpoints using its continuous source. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralClosedFlux_primitive (a b : ℝ) (hab : a < b) (F G : ℝ → ℂ)
    (hG : ContinuousOn G (Icc a b))
    (hF : ∀ x ∈ Ioo a b, HasDerivAt F (G x) x) :
    ∃ P : ℝ → ℂ, Continuous P ∧
      (∀ x ∈ Icc a b, HasDerivAt P (G x) x) ∧ EqOn F P (Ioo a b) := by
  let m := (a+b)/2
  have hm : m ∈ Ioo a b := by dsimp only [m]; constructor <;> linarith
  let clamp := fun x : ℝ => max a (min b x)
  have hc (x : ℝ) : clamp x ∈ Icc a b :=
    ⟨le_max_left _ _,max_le hab.le (min_le_left _ _)⟩
  have hfix (x : ℝ) (hx : x ∈ Icc a b) : clamp x=x := by
    dsimp only [clamp]
    rw [min_eq_right hx.2,max_eq_right hx.1]
  let G₀ := fun x => G (clamp x)
  have hG₀ : Continuous G₀ := hG.comp_continuous (by fun_prop) hc
  let P := fun x => F m+∫ t in m..x, G₀ t
  have hP (x : ℝ) : HasDerivAt P (G₀ x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hG₀.intervalIntegrable m x)
      hG₀.aestronglyMeasurable.stronglyMeasurableAtFilter hG₀.continuousAt).const_add _
  refine ⟨P,continuous_iff_continuousAt.mpr (fun x => (hP x).continuousAt),?_,?_⟩
  · intro x hx
    simpa only [G₀,hfix x hx] using hP x
  · apply isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo a b).isPreconnected
      (fun x hx => (hF x hx).differentiableAt.differentiableWithinAt)
      (fun x _ => (hP x).differentiableAt.differentiableWithinAt) _ hm
    · simp only [P,intervalIntegral.integral_same,add_zero]
    · intro x hx
      rw [(hF x hx).deriv,(hP x).deriv]
      exact (congrArg G (hfix x ⟨hx.1.le,hx.2.le⟩)).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClosedC1
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A classical derivative continuous up to the endpoints gives a C¹ extension. -/

open Set
namespace DefocusingNLS

theorem spectralClosedC1_extension (a b : ℝ) (hab : a < b) (f g : ℝ → ℂ)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) :
    ∃ u : ℝ → ℂ, Continuous u ∧
      (∀ x ∈ Icc a b, HasDerivAt u (g x) x) ∧ EqOn u f (Icc a b) := by
  obtain ⟨u,hu,hdu,he⟩ := spectralClosedFlux_primitive a b hab f g hg hd
  refine ⟨u,hu,hdu,?_⟩
  apply he.symm.of_subset_closure hu.continuousOn hf Ioo_subset_Icc_self
  rw [closure_Ioo hab.ne]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClosedSource
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The source of the scalar flux equation is continuous through the finite endpoint. -/

open Set
namespace DefocusingNLS

theorem spectralHarmonicRepresentative_continuousOn_closed (ell : ℕ) (R a : ℝ)
    (hR : 0 < R) (ha : 0 < a) (u : SpectralHarmonicEnergy ell R) :
    ContinuousOn (spectralHarmonicRepresentative ell R hR u) (Icc a R) :=
  spectralRadialRepresentative_continuousOn R a hR ha (spectralHarmonicRadialForget ell R u)

theorem spectralSecondContinuousSource_closed (ell : ℕ) (R a : ℝ) (hR : 0 < R)
    (ha : 0 < a) (w : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R)
    (c ζ : ℂ) (hw : ContinuousOn w.density (Icc a R)) :
    ContinuousOn (spectralSecondContinuousSource ell R hR w u c ζ) (Icc a R) := by
  have hf := spectralHarmonicRepresentative_continuousOn_closed ell R a hR ha u.fst
  have hg := spectralHarmonicRepresentative_continuousOn_closed ell R a hR ha u.snd
  exact ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 9)).mul
    (hw.smul hg)).add
      ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 11)).mul (hw.smul hf))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClosedClassicalExtension
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A continuous weak flux supplies the derivative at the outer endpoint. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralSecond_closedExtension (ell : ℕ) (R δ : ℝ) (hR : 0 < R)
    (hδ : 0 < δ) (hδR : δ < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (P : ℝ → ℂ)
    (hP : Continuous P) (hw : ContinuousOn w.density (Icc δ R))
    (ha : ContinuousOn a.density (Icc δ R))
    (hpos : ∀ x ∈ Icc δ R, 0 < w.density x)
    (hflux : ∀ᵐ x, x ∈ Icc δ R → spectralSecondFlux ell R w a u x=P x) :
    ∃ U : ℝ → ℂ, Continuous U ∧
      (∀ x ∈ Icc δ R, HasDerivAt U (spectralSecondDerivativeValue ell R hR w a u P x) x) ∧
      EqOn U (spectralHarmonicRepresentative ell R hR u.snd) (Icc δ R) ∧
      (R : ℂ)^11*((w.density R : ℂ)*deriv U R+
        (a.density R : ℂ)*spectralHarmonicRepresentative ell R hR u.fst R)=P R := by
  have hs := Ioo_subset_Icc_self (a := δ) (b := R)
  have hD : ContinuousOn (spectralSecondDerivativeValue ell R hR w a u P) (Icc δ R) :=
    ((hP.continuousOn.div (Complex.continuous_ofReal.continuousOn.pow 11)
      (fun x hx => pow_ne_zero _ (by exact_mod_cast (hδ.trans_le hx.1).ne'))).sub
      ((Complex.continuous_ofReal.comp_continuousOn ha).mul
        (spectralHarmonicRepresentative_continuousOn_closed ell R δ hR hδ u.fst))).div
          (Complex.continuous_ofReal.comp_continuousOn hw)
          (fun x hx => by exact_mod_cast (hpos x hx).ne')
  have hder (x : ℝ) (hx : x ∈ Ioo δ R) :
      HasDerivAt (spectralHarmonicRepresentative ell R hR u.snd)
        (spectralSecondDerivativeValue ell R hR w a u P x) x := by
    apply spectralSecondFlux_hasDerivAt ell R δ R hR hδ le_rfl w a u P
      (hw.mono hs) (ha.mono hs) (fun x hx => hpos x (hs hx)) hP.continuousOn _ x hx
    filter_upwards [hflux] with x hx hxr
    exact hx (hs hxr)
  obtain ⟨U,hU,hd,heq⟩ := spectralClosedC1_extension δ R hδR
    (spectralHarmonicRepresentative ell R hR u.snd)
    (spectralSecondDerivativeValue ell R hR w a u P)
    (spectralHarmonicRepresentative_continuousOn_closed ell R δ hR hδ u.snd) hD hder
  refine ⟨U,hU,hd,heq,?_⟩
  rw [(hd R ⟨hδR.le,le_rfl⟩).deriv]
  dsimp only [spectralSecondDerivativeValue]
  have hn : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hm : (w.density R : ℂ) ≠ 0 := by exact_mod_cast (hpos R ⟨hδR.le,le_rfl⟩).ne'
  field_simp
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClosedExtensionRegularity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity of the endpoint derivatives supplied by the weak-flux extension. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralSecondDerivativeValue_continuousOn_closed (ell : ℕ) (R δ : ℝ) (hR : 0 < R)
    (hδ : 0 < δ) (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R)
    (P : ℝ → ℂ) (hP : Continuous P) (hw : ContinuousOn w.density (Icc δ R))
    (ha : ContinuousOn a.density (Icc δ R))
    (hpos : ∀ x ∈ Icc δ R, 0 < w.density x) :
    ContinuousOn (spectralSecondDerivativeValue ell R hR w a u P) (Icc δ R) :=
  ((hP.continuousOn.div (Complex.continuous_ofReal.continuousOn.pow 11)
    (fun x hx => pow_ne_zero _ (by exact_mod_cast (hδ.trans_le hx.1).ne'))).sub
    ((Complex.continuous_ofReal.comp_continuousOn ha).mul
      (spectralHarmonicRepresentative_continuousOn_closed ell R δ hR hδ u.fst))).div
        (Complex.continuous_ofReal.comp_continuousOn hw)
        (fun x hx => by exact_mod_cast (hpos x hx).ne')

theorem spectralSecond_closedExtension_C1 (ell : ℕ) (R δ : ℝ) (hR : 0 < R)
    (hδ : 0 < δ) (hδR : δ < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (P : ℝ → ℂ)
    (hP : Continuous P) (hw : ContinuousOn w.density (Icc δ R))
    (ha : ContinuousOn a.density (Icc δ R))
    (hpos : ∀ x ∈ Icc δ R, 0 < w.density x)
    (hflux : ∀ᵐ x, x ∈ Icc δ R → spectralSecondFlux ell R w a u x=P x) :
    ∃ U : ℝ → ℂ, Continuous U ∧ ContinuousOn (deriv U) (Icc δ R) ∧
      (∀ x ∈ Icc δ R, HasDerivAt U (spectralSecondDerivativeValue ell R hR w a u P x) x) ∧
      EqOn U (spectralHarmonicRepresentative ell R hR u.snd) (Icc δ R) ∧
      (R : ℂ)^11*((w.density R : ℂ)*deriv U R+
        (a.density R : ℂ)*spectralHarmonicRepresentative ell R hR u.fst R)=P R := by
  obtain ⟨U,hU,hd,he,hB⟩ := spectralSecond_closedExtension ell R δ hR hδ hδR
    w a u P hP hw ha hpos hflux
  refine ⟨U,hU,?_,hd,he,hB⟩
  apply (spectralSecondDerivativeValue_continuousOn_closed ell R δ hR hδ w a u P hP hw ha hpos).congr
  exact fun x hx => (hd x hx).deriv

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClosedFluxTrace
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Recover the flux trace from the weak equation, after its continuous extension. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralClosedFlux_ae_primitive (a b : ℝ) (hab : a < b) (F C G : ℝ → ℂ)
    (hG : ContinuousOn G (Icc a b))
    (hC : ∀ x ∈ Ioo a b, HasDerivAt C (G x) x)
    (hFC : ∀ᵐ x, x ∈ Ioo a b → F x=C x) :
    ∃ P : ℝ → ℂ, Continuous P ∧
      (∀ x ∈ Icc a b, HasDerivAt P (G x) x) ∧
      EqOn C P (Ioo a b) ∧ (∀ᵐ x, x ∈ Icc a b → F x=P x) := by
  obtain ⟨P,hP,hd,he⟩ := spectralClosedFlux_primitive a b hab C G hG hC
  refine ⟨P,hP,hd,he,?_⟩
  have hna : ∀ᵐ x : ℝ, x ≠ a := by
    simpa using (Set.countable_singleton a).ae_notMem (volume : Measure ℝ)
  have hnb : ∀ᵐ x : ℝ, x ≠ b := by
    simpa using (Set.countable_singleton b).ae_notMem (volume : Measure ℝ)
  filter_upwards [hFC,hna,hnb] with x hx hxa hxb hxab
  have hm : x ∈ Ioo a b := ⟨lt_of_le_of_ne hxab.1 hxa.symm,lt_of_le_of_ne hxab.2 hxb⟩
  exact (hx hm).trans (he hm)

theorem spectralClosedFlux_trace (a b : ℝ) (hab : a < b) (F G₀ P G : ℝ → ℂ)
    (hP : Continuous P) (hG : ContinuousOn G (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivAt P (G x) x)
    (hF : ∀ᵐ x, x ∈ Icc a b → F x=P x)
    (hG₀ : ∀ᵐ x, x ∈ Icc a b → G₀ x=G x)
    (f : 𝓢(ℝ,ℂ)) (hfa : f a=0) (hfb : f b=1) (β : ℂ)
    (hw : (∫ x in a..b, star (deriv f x)*F x)=
      β-(∫ x in a..b, star (f x)*G₀ x)) : P b=β := by
  have hFint : (∫ x in a..b, star (deriv f x)*F x)=
      ∫ x in a..b, star (deriv f x)*P x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hF] with x hx hxab
    rw [uIoc_of_le hab.le] at hxab
    rw [hx ⟨hxab.1.le,hxab.2⟩]
  have hGint : (∫ x in a..b, star (f x)*G₀ x)=
      ∫ x in a..b, star (f x)*G x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hG₀] with x hx hxab
    rw [uIoc_of_le hab.le] at hxab
    rw [hx ⟨hxab.1.le,hxab.2⟩]
  have hs : uIcc a b=Icc a b := uIcc_of_le hab.le
  have hi₁ : IntervalIntegrable (fun x => star (deriv f x)*P x) volume a b :=
    ((f.smooth 1).continuous_deriv_one.star.mul hP).intervalIntegrable a b
  have hi₂ : IntervalIntegrable (fun x => star (f x)*G x) volume a b :=
    ((f.continuous.star.continuousOn).mul hG).intervalIntegrable_of_Icc hab.le
  have hp := intervalIntegral.integral_deriv_mul_eq_sub
    (fun x _ => (f.differentiableAt (x := x)).hasDerivAt.star)
    (fun x hx => hd x (by rwa [hs] at hx))
    ((f.smooth 1).continuous_deriv_one.star.intervalIntegrable (μ := volume) a b)
    (hG.intervalIntegrable_of_Icc (μ := volume) hab.le)
  rw [intervalIntegral.integral_add hi₁ hi₂,hfa,hfb,star_zero,star_one,zero_mul,one_mul,sub_zero] at hp
  rw [hFint,hGint] at hw
  linear_combination hw-hp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCutoffFluxTrace
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A test supported away from the core reads the outer trace of a weak flux. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralIntegral_lowerCutoff (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (F : ℝ → ℂ) (hF : IntervalIntegrable F volume 0 b) (hz : ∀ x ≤ a, F x=0) :
    (∫ x in (0 : ℝ)..b, F x)=∫ x in a..b, F x := by
  have hm : a ∈ uIcc (0 : ℝ) b := by rw [uIcc_of_le (ha.trans hab)]; exact ⟨ha,hab⟩
  obtain ⟨h₁,h₂⟩ := (IntervalIntegrable.trans_iff hm).mp hF
  have hzero : (∫ x in (0 : ℝ)..a, F x)=0 := by
    apply intervalIntegral.integral_zero_ae
    exact Filter.Eventually.of_forall (fun x hx => hz x ((uIoc_of_le ha ▸ hx).2))
  have he := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  simpa only [hzero,zero_add] using he.symm

theorem spectralCutoffFlux_trace (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (F G₀ P G : ℝ → ℂ) (hP : Continuous P) (hG : ContinuousOn G (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivAt P (G x) x)
    (hF : ∀ᵐ x, x ∈ Icc a b → F x=P x)
    (hG₀ : ∀ᵐ x, x ∈ Icc a b → G₀ x=G x)
    (f : 𝓢(ℝ,ℂ)) (hfb : f b=1) (hf : ∀ x ≤ a, f x=0)
    (hdf : ∀ x ≤ a, deriv f x=0) (β : ℂ)
    (hw : (∫ x in (0 : ℝ)..b, star (deriv f x)*F x)=
      β-(∫ x in (0 : ℝ)..b, star (f x)*G₀ x)) : P b=β := by
  let clamp := fun x : ℝ => max a (min b x)
  have hc (x : ℝ) : clamp x ∈ Icc a b :=
    ⟨le_max_left _ _,max_le hab.le (min_le_left _ _)⟩
  have hfix (x : ℝ) (hx : x ∈ Icc a b) : clamp x=x := by
    dsimp only [clamp]
    rw [min_eq_right hx.2,max_eq_right hx.1]
  let G₁ := fun x => G (clamp x)
  have hG₁ : Continuous G₁ := hG.comp_continuous (by fun_prop) hc
  have heF : (∫ x in (0 : ℝ)..b, star (deriv f x)*F x)=
      ∫ x in (0 : ℝ)..b, star (deriv f x)*P x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hF] with x hx hxb
    by_cases hxa : x ≤ a
    · simp only [hdf x hxa,star_zero,zero_mul]
    · rw [uIoc_of_le (ha.trans hab.le)] at hxb
      rw [hx ⟨(lt_of_not_ge hxa).le,hxb.2⟩]
  have heG : (∫ x in (0 : ℝ)..b, star (f x)*G₀ x)=
      ∫ x in (0 : ℝ)..b, star (f x)*G₁ x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hG₀] with x hx hxb
    by_cases hxa : x ≤ a
    · simp only [hf x hxa,star_zero,zero_mul]
    · rw [uIoc_of_le (ha.trans hab.le)] at hxb
      have hm : x ∈ Icc a b := ⟨(lt_of_not_ge hxa).le,hxb.2⟩
      rw [hx hm]
      simp only [G₁,hfix x hm]
  rw [heF,heG] at hw
  rw [spectralIntegral_lowerCutoff a b ha hab.le (fun x => star (deriv f x)*P x)
    (((f.smooth 1).continuous_deriv_one.star.mul hP).intervalIntegrable 0 b)
    (fun x hx => by simp only [hdf x hx,star_zero,zero_mul]),
    spectralIntegral_lowerCutoff a b ha hab.le (fun x => star (f x)*G₁ x)
    ((f.continuous.star.mul hG₁).intervalIntegrable 0 b)
    (fun x hx => by simp only [hf x hx,star_zero,zero_mul])] at hw
  apply spectralClosedFlux_trace a b hab P G₁ P G hP hG hd
    (Filter.Eventually.of_forall (fun _ _ => rfl))
    (Filter.Eventually.of_forall (fun x hx => congrArg G (hfix x hx)))
    f (hf a le_rfl) hfb β hw

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralEndpointTest
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A smooth test equal to one at the outer endpoint and zero below an inner radius. -/

open Set
open scoped SchwartzMap ContDiff
namespace DefocusingNLS

theorem spectralEndpointTest (a b : ℝ) (hab : a < b) :
    ∃ f : 𝓢(ℝ,ℂ), f b=1 ∧ (∀ x ≤ a, f x=0) ∧ (∀ x ≤ a, deriv f x=0) := by
  let φ : ContDiffBump b :=
    { rIn := (b-a)/4
      rOut := (b-a)/2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  let f := spectralRealSchwartzTest φ φ.contDiff φ.hasCompactSupport
  have hz (x : ℝ) (hx : x < (a+b)/2) : φ x=0 := by
    apply φ.zero_of_le_dist
    rw [Real.dist_eq,abs_of_nonpos (by linarith : x-b ≤ 0)]
    dsimp only [φ]
    linarith
  refine ⟨f,?_,?_,?_⟩
  · have h1 : φ b=1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
    simp only [f,spectralRealSchwartzTest_apply,h1,Complex.ofReal_one]
  · intro x hx
    have hzero := hz x (by linarith)
    simp only [f,spectralRealSchwartzTest_apply,hzero,Complex.ofReal_zero]
  · intro x hx
    have heq : (φ : ℝ → ℝ) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (show x < (a+b)/2 by linarith)] with y hy
      exact hz y hy
    have hd : deriv φ x=0 := by rw [heq.deriv_eq]; exact deriv_const x 0
    simp only [f,spectralRealSchwartzTest_deriv,hd,Complex.ofReal_zero]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSecondClosedBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The second scalar weak equation gives its exact classical outer flux trace. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralSecond_closedBoundary (ell : ℕ) (R δ : ℝ) (hR : 0 < R)
    (hδ : 0 < δ) (hδR : δ < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hw : ContinuousOn w.density (Ioo 0 R)) (ha : ContinuousOn a.density (Ioo 0 R))
    (hwc : ContinuousOn w.density (Icc δ R))
    (hpos : ∀ x ∈ Ioo 0 R, 0 < w.density x)
    (he : ∀ f : 𝓢(ℝ,ℂ),
      spectralHarmonicPairComplexForm ell R w u (spectralSecondTest ell R f)=
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ B
        (spectralHarmonicObservation ell R hR u)) (spectralSecondTest ell R f)) :
    ∃ P : ℝ → ℂ, Continuous P ∧
      (∀ x ∈ Icc δ R, HasDerivAt P (spectralSecondContinuousSource ell R hR w u c ζ x) x) ∧
      EqOn (spectralSecondClassicalFlux ell R hR w a u) P (Ioo δ R) ∧
      (∀ᵐ x, x ∈ Icc δ R → spectralSecondFlux ell R w a u x=P x) ∧
      P R=(B (spectralHarmonicPairTraces ell R hR u)).2 := by
  have hs : Ioo δ R ⊆ Ioo 0 R := fun x hx => ⟨hδ.trans hx.1,hx.2⟩
  have hG := spectralSecondContinuousSource_closed ell R δ hR hδ w u c ζ hwc
  have hclass := (spectralSecond_classical ell R hR w a u c ζ B hw ha hpos he).2.2
  have hae := spectralSecondClassicalFlux_ae ell R hR w a u c ζ B hw ha hpos he
  obtain ⟨P,hP,hd,hEq,hFP⟩ := spectralClosedFlux_ae_primitive δ R hδR
    (spectralSecondFlux ell R w a u) (spectralSecondClassicalFlux ell R hR w a u)
    (spectralSecondContinuousSource ell R hR w u c ζ) hG
    (fun x hx => hclass x (hs hx)) (by
      filter_upwards [hae] with x hx hxr
      exact hx (hs hxr))
  refine ⟨P,hP,hd,hEq,hFP,?_⟩
  obtain ⟨f,hfR,hf,hdf⟩ := spectralEndpointTest δ R hδR
  apply spectralCutoffFlux_trace δ R hδ.le hδR
    (spectralSecondFlux ell R w a u) (spectralSecondSource ell R w u c ζ) P
    (spectralSecondContinuousSource ell R hR w u c ζ) hP hG hd hFP _ f hfR hf hdf
    (B (spectralHarmonicPairTraces ell R hR u)).2
  · simpa only [hfR,star_one,one_mul] using spectralSecond_boundaryFlux ell R hR w a u c ζ B f (he f)
  · have hsource := (ae_restrict_iff' measurableSet_Icc).mp (spectralSecondSource_ae ell R hR w u c ζ)
    filter_upwards [hsource] with x hx hxr
    exact hx ⟨hδ.le.trans hxr.1,hxr.2⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFirstClosedBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exterior first-component tests give the remaining outer flux trace. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralFirst_closedBoundary (ell : ℕ) (R l δ : ℝ) (hR : 0 < R)
    (hl : 0 < l) (hlδ : l < δ) (hδR : δ < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hw : ContinuousOn w.density (Ioo 0 R)) (ha : ContinuousOn a.density (Ioo 0 R))
    (hwc : ContinuousOn w.density (Icc δ R))
    (hpos : ∀ x ∈ Ioo 0 R, 0 < w.density x)
    (he : ∀ v : spectralHarmonicCoreSubspace ell R l,
      spectralHarmonicPairComplexForm ell R w u v=
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ B
        (spectralHarmonicObservation ell R hR u)) v) :
    ∃ P : ℝ → ℂ, Continuous P ∧
      (∀ x ∈ Icc δ R, HasDerivAt P
        (spectralSecondContinuousSource ell R hR w (spectralSwapPair ell R u) (-c) (-ζ) x) x) ∧
      EqOn (spectralSecondClassicalFlux ell R hR w (spectralNegWeight a) (spectralSwapPair ell R u)) P
        (Ioo δ R) ∧
      (∀ᵐ x, x ∈ Icc δ R →
        spectralSecondFlux ell R w (spectralNegWeight a) (spectralSwapPair ell R u) x=P x) ∧
      P R=(B (spectralHarmonicPairTraces ell R hR u)).1 := by
  have hs : Ioo δ R ⊆ Ioo l R := fun x hx => ⟨hlδ.trans hx.1,hx.2⟩
  have hG := spectralSecondContinuousSource_closed ell R δ hR (hl.trans hlδ)
    w (spectralSwapPair ell R u) (-c) (-ζ) hwc
  have hclass := (spectralFirst_classical ell R l hR hl w a u c ζ B hw ha hpos he).2.2
  have hae := spectralFirstClassicalFlux_ae ell R l hR hl w a u c ζ B hw ha hpos he
  obtain ⟨P,hP,hd,hEq,hFP⟩ := spectralClosedFlux_ae_primitive δ R hδR
    (spectralSecondFlux ell R w (spectralNegWeight a) (spectralSwapPair ell R u))
    (spectralSecondClassicalFlux ell R hR w (spectralNegWeight a) (spectralSwapPair ell R u))
    (spectralSecondContinuousSource ell R hR w (spectralSwapPair ell R u) (-c) (-ζ)) hG
    (fun x hx => hclass x (hs hx)) (by
      filter_upwards [hae] with x hx hxr
      exact hx (hs hxr))
  refine ⟨P,hP,hd,hEq,hFP,?_⟩
  obtain ⟨f,hfR,hf,hdf⟩ := spectralEndpointTest δ R hδR
  apply spectralCutoffFlux_trace δ R (hl.trans hlδ).le hδR
    (spectralSecondFlux ell R w (spectralNegWeight a) (spectralSwapPair ell R u))
    (spectralSecondSource ell R w (spectralSwapPair ell R u) (-c) (-ζ)) P
    (spectralSecondContinuousSource ell R hR w (spectralSwapPair ell R u) (-c) (-ζ))
    hP hG hd hFP _ f hfR hf hdf (B (spectralHarmonicPairTraces ell R hR u)).1
  · have ht := he ⟨spectralFirstTest ell R f,spectralFirstTest_core ell R l f
      (fun x hx => hf x (hx.trans hlδ.le))⟩
    simpa only [hfR,star_one,one_mul] using
      spectralFirstBoundaryBalance_to_flux ell R hR w a u c ζ B f ht
  · have hsource := (ae_restrict_iff' measurableSet_Icc).mp
      (spectralSecondSource_ae ell R hR w (spectralSwapPair ell R u) (-c) (-ζ))
    filter_upwards [hsource] with x hx hxr
    exact hx ⟨(hl.trans hlδ).le.trans hxr.1,hxr.2⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFluxRobin
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The boundary operator of the weak flux equation is the weighted Robin operator. -/

namespace DefocusingNLS

theorem spectralFluxBoundary_apply (R μ A : ℝ)
    (M : ℂ × ℂ →L[ℂ] ℂ × ℂ) (x : ℂ × ℂ) :
    spectralFluxBoundary R μ A M x=
      ((R : ℂ)^11*((μ : ℂ)*(M x).1-(A : ℂ)*x.2),
       (R : ℂ)^11*((μ : ℂ)*(M x).2+(A : ℂ)*x.1)) := by
  apply Prod.ext <;>
    simp [spectralFluxBoundary,spectralPairSkew,smul_eq_mul]

theorem spectralFluxBoundary_condition (R μ A : ℝ) (hR : R ≠ 0) (hμ : μ ≠ 0)
    (M : ℂ × ℂ →L[ℂ] ℂ × ℂ) (x dx : ℂ × ℂ) :
    ((R : ℂ)^11*((μ : ℂ)*dx.1-(A : ℂ)*x.2),
     (R : ℂ)^11*((μ : ℂ)*dx.2+(A : ℂ)*x.1))=spectralFluxBoundary R μ A M x ↔ dx=M x := by
  rw [spectralFluxBoundary_apply]
  have hr : (R : ℂ)^11 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hR)
  have hm : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ
  constructor
  · intro h
    have h₁ := mul_left_cancel₀ hr (congrArg Prod.fst h)
    have h₂ := mul_left_cancel₀ hr (congrArg Prod.snd h)
    apply Prod.ext
    · exact mul_left_cancel₀ hm (sub_left_inj.mp h₁)
    · exact mul_left_cancel₀ hm (add_right_cancel h₂)
  · rintro rfl
    rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRepresentativeTrace
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The positive-radius representative agrees with the completed outer trace. -/

namespace DefocusingNLS

theorem spectralRadialRepresentative_trace (R : ℝ) (hR : 0 < R)
    (u : SpectralRadialEnergy R) :
    spectralRadialRepresentative R hR u R=spectralRadialTrace R hR u := by
  have hnorm : ‖spectralPrimitiveKernel R R hR‖^2=0 := by
    simpa only [intervalIntegral.integral_same] using spectralPrimitiveKernel_norm_sq R R hR le_rfl
  have hz : spectralPrimitiveKernel R R hR=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  rw [spectralRadialRepresentative,dite_eq_left hR]
  change spectralRadialTrace R hR u-inner ℂ (spectralPrimitiveKernel R R hR)
    (spectralRadialDerivative R u)=spectralRadialTrace R hR u
  rw [hz,inner_zero_left,sub_zero]

theorem spectralHarmonicRepresentative_trace (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicPair ell R) :
    (spectralHarmonicRepresentative ell R hR u.fst R,
      spectralHarmonicRepresentative ell R hR u.snd R)=spectralHarmonicPairTraces ell R hR u := by
  change (spectralRadialRepresentative R hR (spectralHarmonicRadialForget ell R u.fst) R,
    spectralRadialRepresentative R hR (spectralHarmonicRadialForget ell R u.snd) R)=_
  rw [spectralRadialRepresentative_trace,spectralRadialRepresentative_trace]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeakRobinC1
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact variational equation gives a Robin extension with continuous endpoint derivatives. -/

open Set
namespace DefocusingNLS

theorem spectralWeakEquation_robin_C1_oai (ell : ℕ) (R l δ : ℝ) (hR : 0 < R)
    (hl : 0 < l) (hlδ : l < δ) (hδR : δ < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (M : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hw : ContinuousOn w.density (Ioo 0 R)) (ha : ContinuousOn a.density (Ioo 0 R))
    (hwc : ContinuousOn w.density (Icc δ R)) (hac : ContinuousOn a.density (Icc δ R))
    (hpos : ∀ x ∈ Ioo 0 R, 0 < w.density x) (hposc : ∀ x ∈ Icc δ R, 0 < w.density x)
    (he : ∀ v : spectralHarmonicCoreSubspace ell R l,
      spectralHarmonicPairComplexForm ell R w u v=
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ
        (spectralFluxBoundary R (w.density R) (a.density R) M)
        (spectralHarmonicObservation ell R hR u)) v) :
    ∃ f g : ℝ → ℂ, Continuous f ∧ Continuous g ∧
      ContinuousOn (deriv f) (Icc δ R) ∧ ContinuousOn (deriv g) (Icc δ R) ∧
      EqOn f (spectralHarmonicRepresentative ell R hR u.fst) (Icc δ R) ∧
      EqOn g (spectralHarmonicRepresentative ell R hR u.snd) (Icc δ R) ∧
      (deriv f R,deriv g R)=M (f R,g R) := by
  let B := spectralFluxBoundary R (w.density R) (a.density R) M
  obtain ⟨Pf,hPf,_,_,hfluxf,hPfR⟩ := spectralFirst_closedBoundary ell R l δ hR hl hlδ hδR
    w a u c ζ B hw ha hwc hpos he
  obtain ⟨Pg,hPg,_,_,hfluxg,hPgR⟩ := spectralSecond_closedBoundary ell R δ hR
    (hl.trans hlδ) hδR w a u c ζ B hw ha hwc hpos
    (fun t => he ⟨spectralSecondTest ell R t,spectralSecondTest_core ell R l t⟩)
  obtain ⟨f,hf,hdf,_,hef,hfR⟩ := spectralSecond_closedExtension_C1 ell R δ hR (hl.trans hlδ) hδR
    w (spectralNegWeight a) (spectralSwapPair ell R u) Pf hPf hwc hac.neg hposc hfluxf
  obtain ⟨g,hg,hdg,_,heg,hgR⟩ := spectralSecond_closedExtension_C1 ell R δ hR (hl.trans hlδ) hδR
    w a u Pg hPg hwc hac hposc hfluxg
  change EqOn f (spectralHarmonicRepresentative ell R hR u.fst) (Icc δ R) at hef
  have hsf : (spectralSwapPair ell R u).fst=u.snd := rfl
  rw [hsf] at hfR
  have hfr : f R=spectralHarmonicRepresentative ell R hR u.fst R := hef ⟨hδR.le,le_rfl⟩
  have hgr : g R=spectralHarmonicRepresentative ell R hR u.snd R := heg ⟨hδR.le,le_rfl⟩
  have htrace : (f R,g R)=spectralHarmonicPairTraces ell R hR u := by
    rw [hfr,hgr]
    exact spectralHarmonicRepresentative_trace ell R hR u
  refine ⟨f,g,hf,hg,hdf,hdg,hef,heg,?_⟩
  apply (spectralFluxBoundary_condition R (w.density R) (a.density R)
    hR.ne' (hposc R ⟨hδR.le,le_rfl⟩).ne' M (f R,g R) (deriv f R,deriv g R)).mp
  apply Prod.ext
  · change (R : ℂ)^11*((w.density R : ℂ)*deriv f R-(a.density R : ℂ)*g R)=
      (B (f R,g R)).1
    rw [htrace,← hPfR,hgr]
    convert hfR using 1
    all_goals try with_reducible_and_instances rfl
    simp only [spectralNegWeight,Complex.ofReal_neg,neg_mul,sub_eq_add_neg]
  · change (R : ℂ)^11*((w.density R : ℂ)*deriv g R+(a.density R : ℂ)*f R)=
      (B (f R,g R)).2
    rw [htrace,← hPgR,hfr]
    exact hgR

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.spectralWeakEquation_robin_C1_oai := @OAI.DefocusingNLS.spectralWeakEquation_robin_C1_oai
