-- Prove2me | solution 1 for OAI.DefocusingNLS.radialMatchedWeak_physical_core
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:41:20.453099+00:00
-- url     : https://prove2.me/submissions/9bf3a8ac-f42f-439f-8023-774ae2caafe4

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Definitions.hex_92.hex_98.Def_DefocusingNLSTorus
import Definitions.hex_d1.hex_a7.Def_OAIQ533NLSB010
import Theorems.hex_46.hex_0b.Thm_OAI_DefocusingNLS_radialMatchedWeak_core

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_GaussianFourier
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Almost-sure Sobolev summability of the Gaussian Fourier coefficients

The underlying independent coefficients are constructed using Mathlib's
countable product measure. Their weighted square sum is almost surely finite
at the exact threshold `α > k + 6` from Corollary 1.2.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DefocusingNLS

instance instIsProbabilityMeasureForallSubtypeEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexFourierGaussianLaw : IsProbabilityMeasure fourierGaussianLaw := by
  unfold fourierGaussianLaw
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeSlowLogarithm
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The slow outgoing jet gives the actual physical logarithmic derivative. -/

namespace DefocusingNLS

theorem normalizedSlowFirst_cancel (q : ℂ) (x : ℂ) (hx : x ≠ 0) :
    -2*q*normalizedSlowSolution q 6 x+2*x*normalizedSlowFirst q 6 x=
      2*x*x^q*deriv (regularizedSlowSolution q 6) x := by
  have he : x^(q-1)*x=x^q := by
    calc
      _ = x^(q-1)*x^(1 : ℂ) := by rw [Complex.cpow_one]
      _ = x^((q-1)+1) := (Complex.cpow_add _ _ hx).symm
      _ = _ := by congr 1; ring
  unfold normalizedSlowSolution normalizedSlowFirst
  calc
    _ = 2*q*regularizedSlowSolution q 6 x*(x^(q-1)*x-x^q)+
        2*x*x^q*deriv (regularizedSlowSolution q 6) x := by ring
    _ = _ := by rw [he,sub_self,mul_zero,zero_add]

theorem radialFreeSlow_physical_log (b r : ℝ) (hr : 0 < r) (m : ℂ)
    (hv : (radialFreeSlowJet (-Complex.I*(b : ℂ)) m (Real.log r)).1 ≠ 0) :
    ((2*Complex.I*(b : ℂ))*(radialFreeSlowJet (-Complex.I*(b : ℂ)) m (Real.log r)).1+
      (radialFreeSlowJet (-Complex.I*(b : ℂ)) m (Real.log r)).2)/
        ((r : ℂ)*(radialFreeSlowJet (-Complex.I*(b : ℂ)) m (Real.log r)).1)=
      radialFreeLog b r := by
  let q := -Complex.I*(b : ℂ)
  let x := freeRadialArgument r
  have hx : x ≠ 0 := Complex.slitPlane_ne_zero (freeRadialArgument_mem_slit hr)
  have he : Real.exp (2*Real.log r)=r^2 := by
    rw [two_mul,Real.exp_add,Real.exp_log hr]
    ring
  have harg : radialFreeSlowArgument (Real.log r)=x := by
    simp only [radialFreeSlowArgument,x,freeRadialArgument,he]
  change m*normalizedSlowSolution q 6 (radialFreeSlowArgument (Real.log r)) ≠ 0 at hv
  rw [harg] at hv
  have hm : m ≠ 0 := (mul_ne_zero_iff.mp hv).1
  have hH : regularizedSlowSolution q 6 x ≠ 0 :=
    (mul_ne_zero_iff.mp (show x^q*regularizedSlowSolution q 6 x ≠ 0 from
      (mul_ne_zero_iff.mp hv).2)).2
  have hp : x^q ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hv).2).1
  have hnum : (2*Complex.I*(b : ℂ))*(m*normalizedSlowSolution q 6 x)+
      m*(2*x*normalizedSlowFirst q 6 x)=
      m*(2*x*x^q*deriv (regularizedSlowSolution q 6) x) := by
    calc
      _ = m*(-2*q*normalizedSlowSolution q 6 x+2*x*normalizedSlowFirst q 6 x) := by
        dsimp [q] <;> ring
      _ = _ := by rw [normalizedSlowFirst_cancel q x hx]
  have htan : 2*x=(r : ℂ)*freeRadialTangent r := by
    dsimp [x,freeRadialArgument,freeRadialTangent]
    push_cast
    ring
  change ((2*Complex.I*(b : ℂ))*radialFreeSlowValue q m (Real.log r)+
    radialFreeSlowVelocity q m (Real.log r))/((r : ℂ)*radialFreeSlowValue q m (Real.log r))=_
  unfold radialFreeSlowValue radialFreeSlowVelocity
  rw [harg,hnum]
  rw [radialFreeLog,(radialFreeRaw_hasDerivAt b r hr).deriv]
  change (m*(2*x*x^q*deriv (regularizedSlowSolution q 6) x))/
      ((r : ℂ)*(m*(x^q*regularizedSlowSolution q 6 x)))=
    freeRadialTangent r*deriv (regularizedSlowSolution q 6) x/regularizedSlowSolution q 6 x
  rw [htan]
  field_simp [hm,hp,hH,Complex.ofReal_ne_zero.mpr hr.ne']

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Returning a normalized circular spectral solution to the physical radial variable. -/

namespace DefocusingNLS

theorem spectralPhysicalJet_hasDerivAt (h ν η : ℂ) (Y : ℝ → ℂ × ℂ)
    (r : ℝ) (hr : 0 < r) (F : ℂ)
    (hY : HasDerivAt Y ((Y (Real.log r)).2,
      -(2*ν+10)*(Y (Real.log r)).2-(ν*(ν+10)-η)*(Y (Real.log r)).1-
        h*Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*(Y (Real.log r)).2+F) (Real.log r)) :
    HasDerivAt (spectralPhysicalJet ν Y)
      ((spectralPhysicalJet ν Y r).2,
        -(11/(r : ℂ)+h*Complex.I*(r : ℂ)/2)*(spectralPhysicalJet ν Y r).2-
          (-h*Complex.I*ν/2-η/(r : ℂ)^2)*(spectralPhysicalJet ν Y r).1+
          Complex.exp (ν*(Real.log r : ℂ))/(r : ℂ)^2*F) r := by
  let A := Complex.exp (ν*(Real.log r : ℂ))
  let f := (Y (Real.log r)).1
  let g := (Y (Real.log r)).2
  let g' := -(2*ν+10)*g-(ν*(ν+10)-η)*f-
    h*Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*g+F
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hlog := Real.hasDerivAt_log hr.ne'
  have hA := (hlog.ofReal_comp.const_mul ν).cexp
  have hf := hY.fst
  have hg := hY.snd
  change HasDerivAt (fun t => (Y t).1) g (Real.log r) at hf
  change HasDerivAt (fun t => (Y t).2) g' (Real.log r) at hg
  have hfr : HasDerivAt (fun t => (Y (Real.log t)).1) (g/(r : ℂ)) r := by
    simpa only [Function.comp_def,Complex.real_smul,div_eq_mul_inv,Complex.ofReal_inv,mul_comm] using
      hf.scomp r hlog
  have hgr : HasDerivAt (fun t => (Y (Real.log t)).2) (g'/(r : ℂ)) r := by
    simpa only [Function.comp_def,Complex.real_smul,div_eq_mul_inv,Complex.ofReal_inv,mul_comm] using
      hg.scomp r hlog
  have hfac : HasDerivAt (fun t : ℝ => Complex.exp (ν*(Real.log t : ℂ))/(t : ℂ))
      (A*(ν-1)/(r : ℂ)^2) r := by
    refine (hA.div (hasDerivAt_id r).ofReal_comp hrC).congr_deriv (Eq.symm ?_)
    · dsimp only [A,id_eq]
      push_cast
      field_simp
  have hvalue : HasDerivAt (fun t => Complex.exp (ν*(Real.log t : ℂ))*(Y (Real.log t)).1)
      (A/(r : ℂ)*(ν*f+g)) r := by
    apply (hA.mul hfr).congr_deriv
    change A*(ν*(r⁻¹ : ℝ))*f+A*(g/(r : ℂ)) = _
    push_cast
    field_simp
  have hh := hvalue.prodMk (hfac.mul ((hfr.const_mul ν).add hgr))
  apply hh.congr_deriv
  apply Prod.ext
  · rfl
  · have hexp : Real.exp (2*Real.log r)=r^2 := by
      rw [two_mul,Real.exp_add,Real.exp_log hr]
      ring
    change A*(ν-1)/(r : ℂ)^2*(ν*f+g)+(A/(r : ℂ))*(ν*(g/(r : ℂ))+g'/(r : ℂ)) = _
    dsimp only [spectralPhysicalJet]
    change _=-(11/(r : ℂ)+h*Complex.I*(r : ℂ)/2)*(A/(r : ℂ)*(ν*f+g))-
      (-h*Complex.I*ν/2-η/(r : ℂ)^2)*(A*f)+A/(r : ℂ)^2*F
    dsimp only [g']
    rw [hexp]
    push_cast
    field_simp
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreePhysicalEquation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual free H profile solves the stationary radial equation in physical radius. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialShootingFreeJet_fst (z : ProfileMatchingBall) (r : ℝ) :
    (radialShootingFreeJet z r).1=radialShootingFreeExterior z r := rfl

theorem radialShootingFreeJet_hasDerivAt (z : ProfileMatchingBall) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (radialShootingFreeJet z)
      ((radialShootingFreeJet z r).2,
       -radialFreeCoefficient r*(radialShootingFreeJet z r).2-
         (radialShootingB (profileMatchingParameter z) : ℂ)*(radialShootingFreeJet z r).1) r := by
  let q := radialShootingQ z
  let J := radialFreeSlowJet q (radialShootingM z)
  have hq : -1 < q.re := by simp [q,radialShootingQ]
  have hJ : HasDerivAt J ((J (Real.log r)).2,
      -(2*(-2*q)+10)*(J (Real.log r)).2-
      ((-2*q)*((-2*q)+10)-0)*(J (Real.log r)).1-
      1*Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*(J (Real.log r)).2+0) (Real.log r) := by
    apply (radialFreeSlowJet_hasDerivAt q (radialShootingM z) hq (Real.log r)).congr_deriv
    apply Prod.ext
    · simp [J,radialExteriorErrorMatrix]
    · simp only [Prod.snd_add,radialExteriorErrorMatrix,ContinuousLinearMap.prod_apply,
        neg_apply,add_apply,smul_apply,ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd',smul_eq_mul]
      dsimp only [J]
      ring
  apply (spectralPhysicalJet_hasDerivAt 1 (-2*q) 0 J r hr 0 hJ).congr_deriv
  apply Prod.ext
  · rfl
  · dsimp only [radialFreeCoefficient,radialShootingFreeJet,J,q,radialShootingQ]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring

theorem radialShootingFreeExterior_hasDerivAt (z : ProfileMatchingBall) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (radialShootingFreeExterior z) (radialShootingFreeJet z r).2 r :=
  (radialShootingFreeJet_hasDerivAt z r hr).fst

theorem radialShootingFreeExterior_hasDerivAt_deriv (z : ProfileMatchingBall) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (deriv (radialShootingFreeExterior z))
      (-radialFreeCoefficient r*deriv (radialShootingFreeExterior z) r-
        (radialShootingB (profileMatchingParameter z) : ℂ)*radialShootingFreeExterior z r) r := by
  have he : deriv (radialShootingFreeExterior z) =ᶠ[nhds r] fun x => (radialShootingFreeJet z x).2 := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact (radialShootingFreeExterior_hasDerivAt z x hx).deriv
  have hd₀ : HasDerivAt (fun x => (radialShootingFreeJet z x).2)
      (-radialFreeCoefficient r*(radialShootingFreeJet z r).2-
        (radialShootingB (profileMatchingParameter z) : ℂ)*(radialShootingFreeJet z r).1) r :=
    (radialShootingFreeJet_hasDerivAt z r hr).snd
  have hd := hd₀.congr_of_eventuallyEq he
  simpa only [(radialShootingFreeExterior_hasDerivAt z r hr).deriv,radialShootingFreeJet_fst] using hd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreePhysicalLog
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Nonvanishing and the exact logarithmic derivative of the physical free profile. -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialShootingFreeSlowValue_ne_zero (z : ProfileMatchingBall) (r : ℝ)
    (hr : radialShootingR (profileMatchingParameter z) ≤ r) :
    (radialFreeSlowJet (radialShootingQ z) (radialShootingM z) (Real.log r)).1 ≠ 0 := by
  have hr0 : 0 < r := lt_of_lt_of_le (by linarith [(radialShooting_geometry (profileMatchingParameter z)).2.1]) hr
  have he : Real.exp (2*Real.log r)=r^2 := by rw [two_mul,Real.exp_add,Real.exp_log hr0]; ring
  have harg : radialFreeSlowArgument (Real.log r)=freeRadialArgument r := by
    simp only [radialFreeSlowArgument,freeRadialArgument,he]
  have hx : freeRadialArgument r ≠ 0 := Complex.slitPlane_ne_zero (freeRadialArgument_mem_slit hr0)
  change radialShootingM z*(radialFreeSlowArgument (Real.log r)^radialShootingQ z*
    regularizedSlowSolution (radialShootingQ z) 6 (radialFreeSlowArgument (Real.log r))) ≠ 0
  rw [harg]
  exact mul_ne_zero (radialShootingM_ne_zero z)
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hx))
      (radialShootingRaw_ne_zero (profileMatchingParameter z) r hr))

theorem radialShootingFreeExterior_ne_zero (z : ProfileMatchingBall) (r : ℝ)
    (hr : radialShootingR (profileMatchingParameter z) ≤ r) :
    radialShootingFreeExterior z r ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (radialShootingFreeSlowValue_ne_zero z r hr)

theorem radialShootingFreeExterior_log (z : ProfileMatchingBall) (r : ℝ)
    (hr : radialShootingR (profileMatchingParameter z) ≤ r) :
    deriv (radialShootingFreeExterior z) r/radialShootingFreeExterior z r=
      radialFreeLog (radialShootingB (profileMatchingParameter z)) r := by
  have hr0 : 0 < r := lt_of_lt_of_le (by linarith [(radialShooting_geometry (profileMatchingParameter z)).2.1]) hr
  have hj := radialFreeSlow_physical_log (radialShootingB (profileMatchingParameter z)) r hr0
    (radialShootingM z) (radialShootingFreeSlowValue_ne_zero z r hr)
  rw [(radialShootingFreeExterior_hasDerivAt z r hr0).deriv]
  unfold radialShootingFreeJet spectralPhysicalJet radialShootingFreeExterior
  have hn := radialShootingFreeSlowValue_ne_zero z r hr
  have hexp := Complex.exp_ne_zero ((-2*radialShootingQ z)*(Real.log r : ℂ))
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  rw [← hj]
  change (Complex.exp _/(r : ℂ)*((-2*radialShootingQ z)*_+_))/(Complex.exp _*_)=_
  unfold radialShootingQ
  field_simp

theorem radialShooting_radius_square (w : RadialShootingDisk) :
    (radialShootingR w)^2/4=radialShootingZ w := by
  have hZ : 0 ≤ radialShootingZ w := by
    have hh := (ProfileCertificate.disk_coordinates w).2
    dsimp [radialShootingZ]
    norm_num [ProfileCertificate.centerZ,ProfileCertificate.radius] at hh ⊢
    linarith [(abs_le.mp hh).1]
  exact freeProfileRadius_sq hZ

theorem radialShootingFreeExterior_neumann (z : ProfileMatchingBall)
    (hz : diskProfile (profileMatchingParameter z)=0) :
    deriv (radialShootingFreeExterior z) (radialShootingR (profileMatchingParameter z))=0 := by
  let L := radialShootingR (profileMatchingParameter z)
  have hL : 0 < L := by dsimp only [L] <;> linarith [(radialShooting_geometry (profileMatchingParameter z)).2.1]
  have h := radialShootingFreeExterior_log z L le_rfl
  rw [radialFreeLog_eq_j _ _ hL,radialShooting_radius_square] at h
  change freeProfileJ (radialShootingB (profileMatchingParameter z))
    (radialShootingZ (profileMatchingParameter z))=0 at hz
  rw [hz,mul_zero] at h
  exact (div_eq_iff (radialShootingFreeExterior_ne_zero z L le_rfl)).mp h |>.trans (zero_mul _)

theorem radialShootingFreeExterior_boundary (z : ProfileMatchingBall) (hz : z.val.1=0) :
    radialShootingFreeExterior z innerBoundaryRadius=
      (radialFreeInnerJet (profileMatchingParameter z) innerBoundaryRadius).1 := by
  have he : -2*radialShootingQ z=2*Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ) := by
    unfold radialShootingQ
    ring
  unfold radialShootingFreeExterior
  rw [he]
  change Complex.exp _*radialFreeSlowValue _ _ _=_
  rw [radialShooting_free_value]
  simp only [radialShootingValue,hz,zero_div,add_zero]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeMatchedIdentification
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! At a limiting matching zero, the inner IVP and the outgoing H profile coincide. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialFreeInner_physical (z : ProfileMatchingBall)
    (hz : diskProfile (profileMatchingParameter z)=0) :
    let L := radialShootingR (profileMatchingParameter z)
    EqOn (fun r => (radialFreeInnerJet (profileMatchingParameter z) r).1)
      (fun r => radialShootingFreeExterior z r/radialShootingFreeExterior z L)
      (Icc L innerBoundaryRadius) := by
  intro L
  let Q := radialShootingFreeExterior z
  let F := fun r => Q (max L r)/Q L
  let G := fun r => deriv Q (max L r)/Q L
  have hL : 0 < L := by dsimp only [L] <;> linarith [(radialShooting_geometry (profileMatchingParameter z)).2.1]
  have hQ (r : ℝ) (hr : 0 < r) := radialShootingFreeExterior_hasDerivAt z r hr
  have hD (r : ℝ) (hr : 0 < r) := radialShootingFreeExterior_hasDerivAt_deriv z r hr
  have hQc : ContinuousOn Q (Ioi 0) := fun r hr => (hQ r hr).continuousAt.continuousWithinAt
  have hDc : ContinuousOn (deriv Q) (Ioi 0) := fun r hr => (hD r hr).continuousAt.continuousWithinAt
  have hF : Continuous F :=
    (hQc.comp_continuous (continuous_const.max continuous_id)
      (fun r => hL.trans_le (le_max_left L r))).div_const _
  have hG : Continuous G :=
    (hDc.comp_continuous (continuous_const.max continuous_id)
      (fun r => hL.trans_le (le_max_left L r))).div_const _
  have hne : Q L ≠ 0 := radialShootingFreeExterior_ne_zero z L le_rfl
  have hF₀ : F L=1 := by simp only [F,max_self,div_self hne]
  have hG₀ : G L=0 := by
    dsimp only [G]
    rw [max_self]
    change deriv (radialShootingFreeExterior z) L/radialShootingFreeExterior z L=0
    rw [radialShootingFreeExterior_neumann z hz,zero_div]
  have hDE (r : ℝ) (hr : r ∈ Ioo L innerBoundaryRadius) :
      HasDerivAt F (G r) r ∧ HasDerivAt G
        (-radialFreeCoefficient r*G r-(radialShootingB (profileMatchingParameter z) : ℂ)*F r) r := by
    have heF : F =ᶠ[nhds r] fun t => Q t/Q L := by
      filter_upwards [Ioi_mem_nhds hr.1] with t ht
      change L < t at ht
      simp only [F,max_eq_right ht.le]
    have heG : G =ᶠ[nhds r] fun t => deriv Q t/Q L := by
      filter_upwards [Ioi_mem_nhds hr.1] with t ht
      change L < t at ht
      simp only [G,max_eq_right ht.le]
    have hQd : deriv Q r=(radialShootingFreeJet z r).2 := (hQ r (hL.trans hr.1)).deriv
    constructor
    · simpa only [G,max_eq_right hr.1.le,hQd] using
        ((hQ r (hL.trans hr.1)).div_const (Q L)).congr_of_eventuallyEq heF
    · apply (((hD r (hL.trans hr.1)).div_const (Q L)).congr_of_eventuallyEq heG).congr_deriv
      dsimp only [F,G]
      rw [max_eq_right hr.1.le]
      ring
  obtain ⟨hFI,hGI⟩ := radial_free_integral_of_derivatives
    (radialShootingB (profileMatchingParameter z)) L innerBoundaryRadius hL F G hF hG hF₀ hG₀ hDE
  have hS := radial_free_components_state (radialShootingB (profileMatchingParameter z))
    L innerBoundaryRadius hL F G hF hG 1 0 hFI (by simpa only [zero_add] using hGI)
  obtain ⟨hJ,hJI,hJD,_⟩ := radialFreeInnerJet_spec (profileMatchingParameter z)
  have hT := radial_free_components_state (radialShootingB (profileMatchingParameter z))
    L innerBoundaryRadius hL _ _ hJ.fst hJ.snd 1 0 hJI (by simpa only [zero_add] using hJD)
  have hp := radialShooting_geometry (profileMatchingParameter z)
  have he := radial_free_integral_unique (radialShootingB (profileMatchingParameter z))
    L innerBoundaryRadius hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
    (radialFreeInnerJet (profileMatchingParameter z)) (fun r => (F r,G r)) hJ (hF.prodMk hG) hT hS
  intro r hr
  have hv := congrArg Prod.fst (he hr)
  simpa only [F,max_eq_right hr.1] using hv

theorem radialShootingFreeExterior_core_value (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0) :
    radialShootingFreeExterior z (radialShootingR (profileMatchingParameter z))=1 := by
  have hp := radialShooting_geometry (profileMatchingParameter z)
  have he := radialFreeInner_physical z hz ⟨hp.2.2.2.1,le_rfl⟩
  dsimp only at he
  rw [radialShootingFreeExterior_boundary z hz₁] at he
  have hne := radialFreeInner_boundary_ne_zero (profileMatchingParameter z)
  have hq := radialShootingFreeExterior_ne_zero z (radialShootingR (profileMatchingParameter z)) le_rfl
  have hmul := (eq_div_iff hq).mp he
  apply mul_left_cancel₀ hne
  simpa only [mul_one] using hmul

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

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeCoreLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The regular-core conditions pass to a continuous free physical solution. -/

open Set
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralPhysicalGaugePair_core_of_open_eq (ell : ℕ) (L R : ℝ) (hLR : L < R)
    (Q f g : ℝ → ℂ) (X : ℝ → E₄)
    (hQ : ContinuousOn Q (Ico L R)) (hDQ : ContinuousOn (deriv Q) (Ico L R))
    (hf : ContinuousOn f (Ico L R)) (hg : ContinuousOn g (Ico L R))
    (hDg : ContinuousOn (deriv g) (Ico L R)) (hX : ContinuousOn X (Ico L R))
    (he : EqOn X (spectralPhysicalGaugePair Q f g) (Ioo L R))
    (hQL : Q L=1) (hDQL : deriv Q L=0) (hfL : f L=0)
    (hgL : deriv g L=(ell : ℂ)/(L : ℂ)*g L) :
    spectralFreeCoreBoundary ell L (X L)=0 := by
  have hcl : Ico L R ⊆ closure (Ioo L R) := by
    rw [closure_Ioo hLR.ne]
    exact Ico_subset_Icc_self
  have hp : EqOn (fun r => (X r).1.1) (fun r => Q r*(f r+Complex.I*g r)) (Ioo L R) := by
    intro r hr
    exact congrArg (fun v : E₄ => v.1.1) (he hr)
  have hm : EqOn (fun r => (X r).2.1) (fun r => star (Q r)*(f r-Complex.I*g r)) (Ioo L R) := by
    intro r hr
    exact congrArg (fun v : E₄ => v.2.1) (he hr)
  have hdc : EqOn (fun r => star (Q r)*(X r).1.2-Q r*(X r).2.2)
      (fun r => star (Q r)*deriv Q r*(f r+Complex.I*g r)-
        Q r*star (deriv Q r)*(f r-Complex.I*g r)+
        2*Complex.I*star (Q r)*Q r*deriv g r) (Ioo L R) := by
    intro r hr
    dsimp only
    rw [he hr]
    dsimp [spectralPhysicalGaugePair]
    ring
  have hpL := (hp.of_subset_closure hX.fst.fst
    (hQ.mul (hf.add (continuousOn_const.mul hg))) Ioo_subset_Ico_self hcl) ⟨le_rfl,hLR⟩
  have hmL := (hm.of_subset_closure hX.snd.fst
    (hQ.star.mul (hf.sub (continuousOn_const.mul hg))) Ioo_subset_Ico_self hcl) ⟨le_rfl,hLR⟩
  have hdL := (hdc.of_subset_closure
    ((hQ.star.mul hX.fst.snd).sub (hQ.mul hX.snd.snd))
    ((((hQ.star.mul hDQ).mul (hf.add (continuousOn_const.mul hg))).sub
      ((hQ.mul hDQ.star).mul (hf.sub (continuousOn_const.mul hg)))).add
      ((((continuousOn_const.mul hQ.star).mul hQ).mul hDg)))
    Ioo_subset_Ico_self hcl) ⟨le_rfl,hLR⟩
  simp only [hQL,hDQL,star_one,star_zero,one_mul,mul_one,zero_mul,mul_zero,
    sub_zero,zero_add] at hpL hmL hdL
  funext j
  fin_cases j
  · dsimp [spectralFreeCoreBoundary]
    rw [hpL,hmL,hfL]
    ring
  · dsimp [spectralFreeCoreBoundary]
    rw [hdL,hpL,hmL,hgL]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedWeakCoreLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual weak core imposes the free matching boundary form. -/

open Set
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem radialMatchedWeak_physical_core_oai (ell : ℕ) (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ)
    (hLR : radialShootingR (profileMatchingParameter z) < R)
    (w : SpectralHarmonicWeight R) (hw : w.density=radialMatchedFreeMassFunction z)
    (ζ : ℂ) (B : ℂ × ℂ →L[ℂ] ℂ × ℂ) (u : SpectralHarmonicPair ell R)
    (hu : u ∈ spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)))
    (he : let hR := (radialMatchedCore_radius_pos z).trans hLR
      ∀ v : spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)),
        spectralHarmonicPairComplexForm ell R w u v=
          inner ℂ (radialMatchedLimitWeakOperator ell z hc R hR ζ B
            (spectralHarmonicObservation ell R hR u)) v)
    (X : ℝ → E₄)
    (hX : ContinuousOn X (Ico (radialShootingR (profileMatchingParameter z)) R))
    (hXe : let hR := (radialMatchedCore_radius_pos z).trans hLR
      EqOn X (spectralPhysicalGaugePair (radialShootingFreeExterior z)
        (spectralHarmonicRepresentative ell R hR u.fst)
        (spectralHarmonicRepresentative ell R hR u.snd))
        (Ioo (radialShootingR (profileMatchingParameter z)) R)) :
    spectralFreeCoreBoundary ell (radialShootingR (profileMatchingParameter z))
      (X (radialShootingR (profileMatchingParameter z)))=0 := by
  let L := radialShootingR (profileMatchingParameter z)
  have hL : 0 < L := radialMatchedCore_radius_pos z
  let hR := hL.trans hLR
  let Q := radialShootingFreeExterior z
  let f := spectralHarmonicRepresentative ell R hR u.fst
  let g := spectralHarmonicRepresentative ell R hR u.snd
  obtain ⟨hf,hdg,C,hC,hg⟩ := radialMatchedWeak_core ell z hc R hLR w hw ζ B u hu he
  have hsub : Ico L R ⊆ Ioo 0 R := fun r hr => ⟨hL.trans_le hr.1,hr.2⟩
  have hQc : ContinuousOn Q (Ico L R) := fun r hr =>
    (radialShootingFreeExterior_hasDerivAt z r (hL.trans_le hr.1)).continuousAt.continuousWithinAt
  have hDQ : ContinuousOn (deriv Q) (Ico L R) := fun r hr =>
    (radialShootingFreeExterior_hasDerivAt_deriv z r (hL.trans_le hr.1)).continuousAt.continuousWithinAt
  apply spectralPhysicalGaugePair_core_of_open_eq ell L R hLR Q f g X hQc hDQ
    ((spectralHarmonicRepresentative_continuousOn ell R hR u.fst).mono hsub)
    ((spectralHarmonicRepresentative_continuousOn ell R hR u.snd).mono hsub)
    (hdg.mono hsub) hX hXe
  · exact radialShootingFreeExterior_core_value z hz₁ hz
  · exact radialShootingFreeExterior_neumann z hz
  · exact hf L ⟨hL,le_rfl⟩
  · simpa only [div_mul_eq_mul_div] using hg

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.radialMatchedWeak_physical_core_oai := @OAI.DefocusingNLS.radialMatchedWeak_physical_core_oai
