-- Prove2me | solution 1 for OAI.DefocusingNLS.spectralLowerOrder_second_classical
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:42:45.017157+00:00
-- url     : https://prove2.me/submissions/c5ed4a61-fc56-4f91-ae19-5dd804d511df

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralObservationZero
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Vanishing positive-radius representatives annihilate the compact observation. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralHarmonicObservation_coordinates (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicPair ell R) :
    spectralHarmonicObservation ell R hR u=
      ((spectralHarmonicValue ell R u.fst,spectralHarmonicValue ell R u.snd),
        (spectralHarmonicRepresentative ell R hR u.fst R,
          spectralHarmonicRepresentative ell R hR u.snd R)) := by
  rw [spectralHarmonicRepresentative_trace]
  rfl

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

theorem spectralClassicalMultiplier_pairing (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w : SpectralHarmonicWeight R) (u : SpectralHarmonicEnergy ell R) (f : ℝ → ℂ)
    (hf : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u r=f r)
    (φ : ℝ → ℂ) (v : SpectralRadialL2 R)
    (hv : v =ᵐ[radialPressureMeasure R] φ) :
    inner ℂ v (spectralRadialWeightMultiplier R w (spectralHarmonicValue ell R u))=
      spectralClassicalRadialPairing R w.density f φ := by
  unfold spectralRadialWeightMultiplier
  rw [spectralL2ComplexMultiplier_pairing_test _ _ _ _ _ _ _ _ hv]
  apply integral_congr_ae
  filter_upwards [spectralHarmonicValue_classical_ae ell R hR u f hf] with r hr
  rw [hr]

theorem spectralLowerOrder_second_classical_oai (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (c ζ : ℂ) (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (u : SpectralHarmonicPair ell R) (f g : ℝ → ℂ)
    (hf : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.fst r=f r)
    (hg : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.snd r=g r)
    (φ : 𝓢(ℝ,ℂ)) :
    inner ℂ (spectralSecondTest ell R φ)
      (spectralLowerOrderOperator ell R hR (spectralRadialWeightMultiplier R w)
        (spectralRadialWeightMultiplier R a) c ζ B (spectralHarmonicObservation ell R hR u))=
      spectralClassicalRadialPairing R w.density g φ-
      (c-ζ)*spectralClassicalRadialPairing R w.density f φ-
      spectralClassicalRadialPairing R a.density f (deriv φ)+
      star (φ R)*(B (f R,g R)).2 := by
  rw [spectralLowerOrderOperator_inner]
  unfold spectralWeakPairing
  rw [spectralSecondTest_values,spectralSecondTest_derivatives,spectralSecondTest_traces,
    spectralHarmonicObservation_coordinates]
  simp only [inner_zero_left,zero_sub,zero_add,RCLike.inner_apply',starRingEnd_apply,
    star_zero,zero_mul]
  rw [spectralClassicalMultiplier_pairing ell R hR w u.snd g hg _ _
    (spectralHarmonicValue_smooth_ae ell R φ),
    spectralClassicalMultiplier_pairing ell R hR w u.fst f hf _ _
      (spectralHarmonicValue_smooth_ae ell R φ),
    spectralClassicalMultiplier_pairing ell R hR a u.fst f hf _ _
      (spectralHarmonicDerivative_smooth_ae ell R φ),
    hf R ⟨hR,le_rfl⟩,hg R ⟨hR,le_rfl⟩]
  ring

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.spectralLowerOrder_second_classical_oai := @OAI.DefocusingNLS.spectralLowerOrder_second_classical_oai
