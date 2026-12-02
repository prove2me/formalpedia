-- Prove2me | solution 1 for OAI.DefocusingNLS.SpectralPenaltyFamily.compactPencil_of_complex_tests
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:41:11.213185+00:00
-- url     : https://prove2.me/submissions/2ecb0904-393a-4513-8be3-027ea5bd06c9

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicComplexForm
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact complex form recovered by testing the real variational equation with v and i v. -/

namespace DefocusingNLS

private theorem compatible_re_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [InnerProductSpace ℝ E] (x y : E) :
    (inner ℂ x y).re=inner ℝ x y := by
  exact (re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
    (𝕜 := ℂ) x y).trans
      (real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two x y).symm

theorem spectralHarmonicComplexForm_re (ell : ℕ) (R : ℝ)
    (w : SpectralHarmonicWeight R) (u v : SpectralHarmonicEnergy ell R) :
    (spectralHarmonicComplexForm ell R w u v).re=spectralHarmonicForm ell R w u v := by
  simp only [spectralHarmonicComplexForm,Complex.add_re,compatible_re_inner]
  rfl

theorem spectralHarmonicPairComplexForm_re (ell : ℕ) (R : ℝ)
    (w : SpectralHarmonicWeight R) (u v : SpectralHarmonicPair ell R) :
    (spectralHarmonicPairComplexForm ell R w u v).re=spectralHarmonicPairForm ell R w u v := by
  simp only [spectralHarmonicPairComplexForm,Complex.add_re,spectralHarmonicComplexForm_re]
  rfl

theorem spectralHarmonicPairInner_re (ell : ℕ) (R : ℝ)
    (u v : SpectralHarmonicPair ell R) : (inner ℂ u v).re=inner ℝ u v :=
  compatible_re_inner u v

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPencilVariational
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The compact-pencil kernels are exactly the penalized and constrained weak
equations, with no regularity or eigenfunction identification assumed. -/

open InnerProductSpace
namespace DefocusingNLS.SpectralPenaltyFamily
variable {R l : ℝ}

theorem penaltyForm_coercive (s : SpectralPenaltyFamily R l) (ell n : ℕ) :
    IsCoercive (s.penaltyForm ell n) := by
  apply spectralCoercivePenaltyForm_coercive _ s.lower s.lower_pos
    (spectralHarmonicPairForm_lower ell R (s.weight n) s.lower
      (s.radial_lower n) (s.angular_lower n))
  · exact spectralWeightedPressure_nonneg R (s.weight n)
      ((s.radial_lower n).mono (fun _ h => s.lower_pos.le.trans h)) (s.pressure n)
      (s.pressure_measurable n) (s.pressure_bound n) (s.pressure_nonneg n)
  · exact s.scale_pos n

theorem inverse_equation (s : SpectralPenaltyFamily R l) (ell n : ℕ)
    (F : StrongDual ℝ (SpectralHarmonicPair ell R)) (v : SpectralHarmonicPair ell R) :
    s.penaltyForm ell n (s.inverse ell n F) v=F v :=
  spectralCoerciveInverse_equation (s.penaltyForm ell n) (s.penaltyForm_coercive ell n) F v

theorem inverse_unique (s : SpectralPenaltyFamily R l) (ell n : ℕ)
    (F : StrongDual ℝ (SpectralHarmonicPair ell R)) (u : SpectralHarmonicPair ell R)
    (hu : ∀ v, s.penaltyForm ell n u v=F v) : u=s.inverse ell n F :=
  spectralCoerciveInverse_unique (s.penaltyForm ell n) (s.penaltyForm_coercive ell n) F u hu

theorem compactPencil_variational (s : SpectralPenaltyFamily R l) (ell n : ℕ)
    (hR : 0 < R) (K : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R)
    (z : SpectralRadialObservationSpace R) :
    s.compactPencil ell hR n K z=z ↔
      ∃ u : SpectralHarmonicPair ell R, spectralHarmonicObservation ell R hR u=z ∧
        ∀ v, s.penaltyForm ell n u v=inner ℝ (K z) v := by
  let F := toDual ℝ (SpectralHarmonicPair ell R) (K z)
  have hobs : s.compactPencil ell hR n K z=
      spectralHarmonicObservation ell R hR (s.inverse ell n F) := rfl
  constructor
  · intro h
    refine ⟨s.inverse ell n F,hobs.symm.trans h,?_⟩
    exact fun v => s.inverse_equation ell n F v
  · rintro ⟨u,hu,hv⟩
    have he := s.inverse_unique ell n F u hv
    rw [hobs,← he]
    exact hu

end DefocusingNLS.SpectralPenaltyFamily

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSmoothPairTesting
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Schwartz tests in both coordinates determine the complete weak equation. -/

open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralPairFunctional_ext (ell : ℕ) (R : ℝ)
    (L M : SpectralHarmonicPair ell R →L[ℝ] ℝ)
    (hf : ∀ f : 𝓢(ℝ,ℂ), L (spectralFirstTest ell R f)=M (spectralFirstTest ell R f))
    (hg : ∀ f : 𝓢(ℝ,ℂ), L (spectralSecondTest ell R f)=M (spectralSecondTest ell R f)) :
    L=M := by
  let J := (WithLp.prodContinuousLinearEquiv 2 ℂ
    (SpectralHarmonicEnergy ell R) (SpectralHarmonicEnergy ell R)).symm
  have hfirst : (fun v : SpectralHarmonicEnergy ell R => L (J (v,0)))=
      (fun v : SpectralHarmonicEnergy ell R => M (J (v,0))) :=
    (spectralHarmonicSmooth_dense ell R).equalizer
      (L.continuous.comp (J.continuous.comp (continuous_id.prodMk continuous_const)))
      (M.continuous.comp (J.continuous.comp (continuous_id.prodMk continuous_const))) (funext hf)
  have hsecond : (fun v : SpectralHarmonicEnergy ell R => L (J (0,v)))=
      (fun v : SpectralHarmonicEnergy ell R => M (J (0,v))) :=
    (spectralHarmonicSmooth_dense ell R).equalizer
      (L.continuous.comp (J.continuous.comp (continuous_const.prodMk continuous_id)))
      (M.continuous.comp (J.continuous.comp (continuous_const.prodMk continuous_id))) (funext hg)
  apply DFunLike.ext
  intro v
  have hv : v=J (v.fst,0)+J (0,v.snd) := by
    change v=WithLp.toLp 2 (v.fst,0)+WithLp.toLp 2 (0,v.snd)
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ
      (SpectralHarmonicEnergy ell R) (SpectralHarmonicEnergy ell R)).injective
    change (v.fst,v.snd)=(v.fst+0,0+v.snd)
    simp
  rw [hv,map_add,map_add,congrFun hfirst,congrFun hsecond]

namespace SpectralPenaltyFamily
variable {R l : ℝ}

theorem compactPencil_of_smooth_tests (s : SpectralPenaltyFamily R l) (ell n : ℕ)
    (hR : 0 < R) (K : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R)
    (u : SpectralHarmonicPair ell R)
    (hf : ∀ f : 𝓢(ℝ,ℂ), s.penaltyForm ell n u (spectralFirstTest ell R f)=
      inner ℝ (K (spectralHarmonicObservation ell R hR u)) (spectralFirstTest ell R f))
    (hg : ∀ f : 𝓢(ℝ,ℂ), s.penaltyForm ell n u (spectralSecondTest ell R f)=
      inner ℝ (K (spectralHarmonicObservation ell R hR u)) (spectralSecondTest ell R f)) :
    s.compactPencil ell hR n K (spectralHarmonicObservation ell R hR u)=
      spectralHarmonicObservation ell R hR u := by
  apply (s.compactPencil_variational ell n hR K _).mpr
  refine ⟨u,rfl,?_⟩
  have he := spectralPairFunctional_ext ell R (s.penaltyForm ell n u)
    (InnerProductSpace.toDual ℝ (SpectralHarmonicPair ell R)
      (K (spectralHarmonicObservation ell R hR u))) hf hg
  exact fun v => DFunLike.congr_fun he v

end SpectralPenaltyFamily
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

private theorem realPart_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [InnerProductSpace ℝ E] (u v : E) :
    (inner ℂ u v).re=inner ℝ u v :=
  (re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (𝕜 := ℂ) u v).trans
    (real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two u v).symm

namespace SpectralPenaltyFamily
variable {R l : ℝ}

theorem penaltyComplexForm_re (s : SpectralPenaltyFamily R l) (ell n : ℕ)
    (u v : SpectralHarmonicPair ell R) :
    (s.penaltyComplexForm ell n u v).re=s.penaltyForm ell n u v := by
  simp only [penaltyComplexForm,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,spectralHarmonicPairComplexForm_re,realPart_inner]
  rfl

theorem compactPencil_of_complex_tests_oai (s : SpectralPenaltyFamily R l) (ell n : ℕ)
    (hR : 0 < R) (K : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R)
    (u : SpectralHarmonicPair ell R)
    (hf : ∀ φ : 𝓢(ℝ,ℂ), star (s.penaltyComplexForm ell n u (spectralFirstTest ell R φ))=
      inner ℂ (spectralFirstTest ell R φ) (K (spectralHarmonicObservation ell R hR u)))
    (hg : ∀ φ : 𝓢(ℝ,ℂ), star (s.penaltyComplexForm ell n u (spectralSecondTest ell R φ))=
      inner ℂ (spectralSecondTest ell R φ) (K (spectralHarmonicObservation ell R hR u))) :
    s.compactPencil ell hR n K (spectralHarmonicObservation ell R hR u)=
      spectralHarmonicObservation ell R hR u := by
  apply s.compactPencil_of_smooth_tests ell n hR K u
  · intro φ
    have h := congrArg Complex.re (hf φ)
    simpa only [Complex.star_def,Complex.conj_re,penaltyComplexForm_re,
      spectralHarmonicPairInner_re,real_inner_comm] using h
  · intro φ
    have h := congrArg Complex.re (hg φ)
    simpa only [Complex.star_def,Complex.conj_re,penaltyComplexForm_re,
      spectralHarmonicPairInner_re,real_inner_comm] using h

end SpectralPenaltyFamily
end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.SpectralPenaltyFamily.compactPencil_of_complex_tests_oai := @OAI.DefocusingNLS.SpectralPenaltyFamily.compactPencil_of_complex_tests_oai
