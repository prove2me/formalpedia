-- Prove2me | solution 1 for OAI.DefocusingNLS.spectralWeakChain_robin_C1_at_core
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:43:13.439919+00:00
-- url     : https://prove2.me/submissions/d81fa456-5727-4def-8892-c9a11cc440f6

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
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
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
import Theorems.hex_4b.hex_a1.Thm_OAI_DefocusingNLS_spectralFirstChain_closedBoundary_at_core
import Theorems.hex_53.hex_4c.Thm_OAI_DefocusingNLS_spectralSecondChain_closedBoundary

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

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFluxBoundaryDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The parameter derivative of the weighted Robin boundary operator. -/

namespace DefocusingNLS

theorem spectralFluxBoundary_chain_condition (R μ A : ℝ) (hR : R ≠ 0) (hμ : μ ≠ 0)
    (M M' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (x₀ x₁ dx₁ : ℂ × ℂ) :
    ((R : ℂ)^11*((μ : ℂ)*dx₁.1-(A : ℂ)*x₁.2),
      (R : ℂ)^11*((μ : ℂ)*dx₁.2+(A : ℂ)*x₁.1)) =
      spectralFluxBoundary R μ A M x₁ + spectralFluxBoundarySlope R μ M' x₀ ↔
    dx₁ = M x₁ + M' x₀ := by
  rw [spectralFluxBoundary_apply]
  have hr : (R : ℂ)^11 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hR)
  have hm : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ
  have hS : spectralFluxBoundarySlope R μ M' x₀ =
      ((R : ℂ)^11*((μ : ℂ)*(M' x₀).1), (R : ℂ)^11*((μ : ℂ)*(M' x₀).2)) := by
    rfl
  rw [hS]
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change _ = _ + _ at h₁ h₂
    apply Prod.ext
    · apply mul_left_cancel₀ hm
      apply mul_left_cancel₀ hr
      change _ = (R : ℂ)^11 * ((μ : ℂ)*((M x₁).1+(M' x₀).1))
      linear_combination h₁
    · apply mul_left_cancel₀ hm
      apply mul_left_cancel₀ hr
      change _ = (R : ℂ)^11 * ((μ : ℂ)*((M x₁).2+(M' x₀).2))
      linear_combination h₂
  · intro h
    rw [h]
    apply Prod.ext <;> change _ = _ + _ <;> dsimp only [Prod.fst_add,Prod.snd_add] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralChainCoreC1
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact variational equation gives a Robin extension with continuous endpoint derivatives. -/

open Set
namespace DefocusingNLS

theorem spectralWeakChain_robin_C1_at_core_oai (ell : ℕ) (R l : ℝ) (hR : 0 < R)
    (hl : 0 < l) (hlR : l < R)
    (w a : SpectralHarmonicWeight R) (u₀ u₁ : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (M M' : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hw : ContinuousOn w.density (Ioo 0 R)) (ha : ContinuousOn a.density (Ioo 0 R))
    (hwc : ContinuousOn w.density (Icc l R)) (hac : ContinuousOn a.density (Icc l R))
    (hpos : ∀ x ∈ Ioo 0 R, 0 < w.density x) (hposc : ∀ x ∈ Icc l R, 0 < w.density x)
    (he : ∀ v : spectralHarmonicCoreSubspace ell R l,
      spectralHarmonicPairComplexForm ell R w u₁ v=
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ
        (spectralFluxBoundary R (w.density R) (a.density R) M)
        (spectralHarmonicObservation ell R hR u₁) +
        spectralLowerOrderSlope ell R hR (spectralRadialWeightMultiplier R w)
          (spectralFluxBoundarySlope R (w.density R) M')
          (spectralHarmonicObservation ell R hR u₀)) v) :
    ∃ f g : ℝ → ℂ, Continuous f ∧ Continuous g ∧
      ContinuousOn (deriv f) (Icc l R) ∧ ContinuousOn (deriv g) (Icc l R) ∧
      EqOn f (spectralHarmonicRepresentative ell R hR u₁.fst) (Icc l R) ∧
      EqOn g (spectralHarmonicRepresentative ell R hR u₁.snd) (Icc l R) ∧
      DifferentiableAt ℝ g l ∧
      (deriv f R,deriv g R)=M (f R,g R) + M' (spectralHarmonicPairTraces ell R hR u₀) := by
  let B := spectralFluxBoundary R (w.density R) (a.density R) M
  let B' := spectralFluxBoundarySlope R (w.density R) M'
  obtain ⟨Pf,hPf,_,_,hfluxf,hPfR⟩ := spectralFirstChain_closedBoundary_at_core ell l R hR hl hlR
    w a u₀ u₁ c ζ B B' hw ha hwc hpos he
  obtain ⟨Pg,hPg,_,_,hfluxg,hPgR⟩ := spectralSecondChain_closedBoundary ell R l hR
    hl hlR w a u₀ u₁ c ζ B B' hw ha hwc hpos
    (fun t => he ⟨spectralSecondTest ell R t,spectralSecondTest_core ell R l t⟩)
  obtain ⟨f,hf,hdf,_,hef,hfR⟩ := spectralSecond_closedExtension_C1 ell R l hR hl hlR
    w (spectralNegWeight a) (spectralSwapPair ell R u₁) Pf hPf hwc hac.neg hposc hfluxf
  obtain ⟨g,hg,hdg,hdgAll,heg,hgR⟩ := spectralSecond_closedExtension_C1 ell R l hR hl hlR
    w a u₁ Pg hPg hwc hac hposc hfluxg
  change EqOn f (spectralHarmonicRepresentative ell R hR u₁.fst) (Icc l R) at hef
  have hsf : (spectralSwapPair ell R u₁).fst=u₁.snd := rfl
  rw [hsf] at hfR
  have hfr : f R=spectralHarmonicRepresentative ell R hR u₁.fst R := hef ⟨hlR.le,le_rfl⟩
  have hgr : g R=spectralHarmonicRepresentative ell R hR u₁.snd R := heg ⟨hlR.le,le_rfl⟩
  have htrace : (f R,g R)=spectralHarmonicPairTraces ell R hR u₁ := by
    rw [hfr,hgr]
    exact spectralHarmonicRepresentative_trace ell R hR u₁
  refine ⟨f,g,hf,hg,hdf,hdg,hef,heg,(hdgAll l ⟨le_rfl,hlR.le⟩).differentiableAt,?_⟩
  apply (spectralFluxBoundary_chain_condition R (w.density R) (a.density R)
    hR.ne' (hposc R ⟨hlR.le,le_rfl⟩).ne' M M' (spectralHarmonicPairTraces ell R hR u₀) (f R,g R) (deriv f R,deriv g R)).mp
  apply Prod.ext
  · change (R : ℂ)^11*((w.density R : ℂ)*deriv f R-(a.density R : ℂ)*g R)=
      (B (f R,g R)).1 + (B' (spectralHarmonicPairTraces ell R hR u₀)).1
    rw [htrace,← hPfR,hgr]
    convert hfR using 1
    all_goals try with_reducible_and_instances rfl
    simp only [spectralNegWeight,Complex.ofReal_neg,neg_mul,sub_eq_add_neg]
  · change (R : ℂ)^11*((w.density R : ℂ)*deriv g R+(a.density R : ℂ)*f R)=
      (B (f R,g R)).2 + (B' (spectralHarmonicPairTraces ell R hR u₀)).2
    rw [htrace,← hPgR,hfr]
    exact hgR

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.spectralWeakChain_robin_C1_at_core_oai := @OAI.DefocusingNLS.spectralWeakChain_robin_C1_at_core_oai
