-- Prove2me | solution 1 for OAI.DefocusingNLS.SpectralPenaltyFamily.penaltyComplexForm_first_classical
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:41:12.482297+00:00
-- url     : https://prove2.me/submissions/3e8ad3a0-9041-4fd4-a45f-bfe43983b3e2

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.RealDeriv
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
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecificLimits.Basic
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
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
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
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence
import Definitions.hex_6e.hex_47.Def_OAIQ533NLSB009
import Definitions.hex_d1.hex_a7.Def_OAIQ533NLSB010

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClassicalPairing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Classical representatives and their exact completed-space test pairings. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralHarmonicValue_classical_ae (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicEnergy ell R) (f : ℝ → ℂ)
    (hf : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u r=f r) :
    spectralHarmonicValue ell R u =ᵐ[radialPressureMeasure R] f := by
  filter_upwards [spectralRadialRepresentative_ae R hR (spectralHarmonicRadialForget ell R u),
    radialPressureMeasure_ae_positive R] with r he hr
  exact he.symm.trans (hf r hr)

theorem spectralHarmonicScalar_classical_pairing (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w : SpectralHarmonicWeight R) (u : SpectralHarmonicEnergy ell R) (f : ℝ → ℂ)
    (hf : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u r=f r)
    (hd : spectralHarmonicDerivative ell R u =ᵐ[radialPressureMeasure R] deriv f)
    (φ : 𝓢(ℝ,ℂ)) :
    star (spectralHarmonicComplexForm ell R w u (spectralHarmonicSmoothEmbedding ell R φ))=
      (∫ r, star (φ r)*(w.density r • f r) ∂radialPressureMeasure R)+
      (∫ r, star (deriv φ r)*(w.density r • deriv f r) ∂radialPressureMeasure R)+
      (((ell : ℝ)*(ell+10) : ℝ) : ℂ)*
        (∫ r, star (φ r)*(w.density r • f r) ∂spectralAngularMeasure R) := by
  rw [spectralHarmonicScalar_pairing]
  have hv := spectralHarmonicValue_classical_ae ell R hR u f hf
  have ha := (spectralAngularMeasure_absolutelyContinuous R).ae_le hv
  have hvI : (∫ r, star (φ r)*(w.density r • spectralHarmonicValue ell R u r)
      ∂radialPressureMeasure R)=(∫ r, star (φ r)*(w.density r • f r) ∂radialPressureMeasure R) := by
    apply integral_congr_ae
    filter_upwards [hv] with r hr
    rw [hr]
  have hdI : (∫ r, star (deriv φ r)*(w.density r • spectralHarmonicDerivative ell R u r)
      ∂radialPressureMeasure R)=(∫ r, star (deriv φ r)*(w.density r • deriv f r) ∂radialPressureMeasure R) := by
    apply integral_congr_ae
    filter_upwards [hd] with r hr
    rw [hr]
  have haI : (∫ r, star (φ r)*(w.density r • spectralHarmonicValue ell R u r)
      ∂spectralAngularMeasure R)=(∫ r, star (φ r)*(w.density r • f r) ∂spectralAngularMeasure R) := by
    apply integral_congr_ae
    filter_upwards [ha] with r hr
    rw [hr]
  rw [hvI,hdI,haI]

theorem spectralPressure_classical_pairing (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w : SpectralHarmonicWeight R) (p : ℝ → ℝ)
    (hpm : AEStronglyMeasurable p (radialPressureMeasure R))
    (hpb : ∀ᵐ r ∂radialPressureMeasure R, ‖p r‖ ≤ 1)
    (u : SpectralHarmonicEnergy ell R) (f : ℝ → ℂ)
    (hf : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u r=f r)
    (φ : 𝓢(ℝ,ℂ)) :
    inner ℂ (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R φ))
      (spectralWeightedPressure R w p hpm hpb (spectralHarmonicValue ell R u))=
        ∫ r, star (φ r)*((w.density r*p r) • f r) ∂radialPressureMeasure R := by
  have he := spectralL2ComplexMultiplier_pairing_test (radialPressureMeasure R)
    (fun r => w.density r*p r) (w.radial_measurable.mul hpm) w.bound
    (weightedPressure_bound R w p hpb) (spectralHarmonicValue ell R u)
    (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R φ))
    φ (spectralHarmonicValue_smooth_ae ell R φ)
  change inner ℂ (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R φ))
    (spectralWeightedPressure R w p hpm hpb (spectralHarmonicValue ell R u))=_ at he
  rw [he]
  apply integral_congr_ae
  filter_upwards [spectralHarmonicValue_classical_ae ell R hR u f hf] with r hr
  rw [hr]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClassicalTestForms
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact scalar test forms for classical representatives of energy vectors. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

namespace SpectralPenaltyFamily
variable {R l : ℝ}

theorem penaltyComplexForm_first_classical_oai (s : SpectralPenaltyFamily R l)
    (ell n : ℕ) (hR : 0 < R) (u : SpectralHarmonicPair ell R) (f : ℝ → ℂ)
    (hf : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.fst r=f r)
    (hd : spectralHarmonicDerivative ell R u.fst =ᵐ[radialPressureMeasure R] deriv f)
    (φ : 𝓢(ℝ,ℂ)) :
    star (s.penaltyComplexForm ell n u (spectralFirstTest ell R φ))=
      spectralClassicalRadialPairing R (s.weight n).density f φ+
      spectralClassicalRadialPairing R (s.weight n).density (deriv f) (deriv φ)+
      (((ell : ℝ)*(ell+10) : ℝ) : ℂ)*
        spectralClassicalAngularPairing R (s.weight n).density f φ+
      ((s.scale n)⁻¹ : ℝ)*spectralClassicalRadialPairing R
        (fun r => (s.weight n).density r*s.pressure n r) f φ := by
  have hz : spectralHarmonicComplexForm ell R (s.weight n) u.snd 0=0 := by
    simp only [spectralHarmonicComplexForm,map_zero,inner_zero_right,add_zero]
  change star (spectralHarmonicComplexForm ell R (s.weight n) u.fst
      (spectralHarmonicSmoothEmbedding ell R φ)+
      spectralHarmonicComplexForm ell R (s.weight n) u.snd 0+
      ((s.scale n)⁻¹ : ℝ)*inner ℂ
        (spectralWeightedPressure R (s.weight n) (s.pressure n)
          (s.pressure_measurable n) (s.pressure_bound n) (spectralHarmonicValue ell R u.fst))
        (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R φ)))=_
  have hreal : star (((s.scale n)⁻¹ : ℝ) : ℂ)=((s.scale n)⁻¹ : ℝ) := by simp
  rw [hz,add_zero,star_add,star_mul,hreal,spectral_star_inner,
    spectralHarmonicScalar_classical_pairing ell R hR _ _ _ hf hd,
    spectralPressure_classical_pairing ell R hR _ _ _ _ _ _ hf]
  dsimp only [spectralClassicalRadialPairing,spectralClassicalAngularPairing]
  ring

end SpectralPenaltyFamily

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.SpectralPenaltyFamily.penaltyComplexForm_first_classical_oai := @OAI.DefocusingNLS.SpectralPenaltyFamily.penaltyComplexForm_first_classical_oai
