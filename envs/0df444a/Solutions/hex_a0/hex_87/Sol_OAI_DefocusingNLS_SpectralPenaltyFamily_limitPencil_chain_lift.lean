-- Prove2me | solution 1 for OAI.DefocusingNLS.SpectralPenaltyFamily.limitPencil_chain_lift
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:43:14.386617+00:00
-- url     : https://prove2.me/submissions/1de6839f-aea2-497d-91f4-a8ed4eb57bf4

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
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.NormedSpace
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
import Definitions.hex_d6.hex_66.Def_OAIQ533NLSB011

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoerciveRestriction
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Restricting a coercive form and its input to a complete closed subspace. -/

open InnerProductSpace
namespace DefocusingNLS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (S : Submodule ℝ E) [CompleteSpace S]

theorem spectralRestrictedInverse_mem (B : E →L[ℝ] E →L[ℝ] ℝ)
    (c : ℝ) (hc : 0 < c) (hB : ∀ u, c*‖u‖^2 ≤ B u u) (F : StrongDual ℝ E) :
    spectralRestrictedInverse S B c hc hB F ∈ S :=
  (spectralCoerciveInverse (spectralRestrictedForm B S)
    (spectralRestrictedForm_coercive B S c hc hB) (spectralRestrictedInput S F)).property

theorem spectralRestrictedInverse_equation (B : E →L[ℝ] E →L[ℝ] ℝ)
    (c : ℝ) (hc : 0 < c) (hB : ∀ u, c*‖u‖^2 ≤ B u u)
    (F : StrongDual ℝ E) (v : S) : B (spectralRestrictedInverse S B c hc hB F) v=F v :=
  spectralCoerciveInverse_equation (spectralRestrictedForm B S)
    (spectralRestrictedForm_coercive B S c hc hB) (spectralRestrictedInput S F) v

end DefocusingNLS

end OAI
end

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

theorem spectralHarmonicComplexForm_smul_right (ell : ℕ) (R : ℝ)
    (w : SpectralHarmonicWeight R) (u v : SpectralHarmonicEnergy ell R) (c : ℂ) :
    spectralHarmonicComplexForm ell R w u (c • v)=c*spectralHarmonicComplexForm ell R w u v := by
  simp only [spectralHarmonicComplexForm,map_smul,inner_smul_right]
  ring

theorem spectralHarmonicPairComplexForm_smul_right (ell : ℕ) (R : ℝ)
    (w : SpectralHarmonicWeight R) (u v : SpectralHarmonicPair ell R) (c : ℂ) :
    spectralHarmonicPairComplexForm ell R w u (c • v)=c*spectralHarmonicPairComplexForm ell R w u v := by
  change spectralHarmonicComplexForm ell R w u.fst (c • v.fst)+
    spectralHarmonicComplexForm ell R w u.snd (c • v.snd)=_
  rw [spectralHarmonicComplexForm_smul_right,spectralHarmonicComplexForm_smul_right]
  exact (mul_add _ _ _).symm

theorem spectralHarmonicPairComplexForm_of_real (ell : ℕ) (R : ℝ)
    (w : SpectralHarmonicWeight R) (u v F : SpectralHarmonicPair ell R)
    (h : spectralHarmonicPairForm ell R w u v=inner ℝ F v)
    (hi : spectralHarmonicPairForm ell R w u (Complex.I • v)=inner ℝ F (Complex.I • v)) :
    spectralHarmonicPairComplexForm ell R w u v=inner ℂ F v := by
  apply Complex.ext
  · rw [spectralHarmonicPairComplexForm_re,compatible_re_inner]
    exact h
  · rw [← spectralHarmonicPairComplexForm_re,spectralHarmonicPairComplexForm_smul_right] at hi
    change (Complex.I*spectralHarmonicPairComplexForm ell R w u v).re=
      (inner ℂ F (Complex.I • v)).re at hi
    have hip : inner ℂ F (Complex.I • v)=Complex.I*inner ℂ F v :=
      inner_smul_right F v Complex.I
    rw [hip] at hi
    simpa only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,
      neg_inj] using hi

theorem spectralHarmonicPairInner_re (ell : ℕ) (R : ℝ)
    (u v : SpectralHarmonicPair ell R) : (inner ℂ u v).re=inner ℝ u v :=
  compatible_re_inner u v

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicCoreInverse
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The limiting weighted inverse on the closed core domain. -/

open InnerProductSpace MeasureTheory
namespace DefocusingNLS

theorem spectralHarmonicCoreInverse_mem (ell : ℕ) (R l : ℝ)
    (w : SpectralHarmonicWeight R) (c : ℝ) (hc : 0 < c)
    (hcr : ∀ᵐ r ∂radialPressureMeasure R, c ≤ w.density r)
    (hca : ∀ᵐ r ∂spectralAngularMeasure R, c ≤ w.density r)
    (F : StrongDual ℝ (SpectralHarmonicPair ell R)) :
    spectralHarmonicCoreInverse ell R l w c hc hcr hca F ∈ spectralHarmonicCoreSubspace ell R l :=
  spectralRestrictedInverse_mem (spectralHarmonicCoreSubspace ell R l)
    (spectralHarmonicPairForm ell R w) c hc (spectralHarmonicPairForm_lower ell R w c hcr hca) F

theorem spectralHarmonicCoreInverse_equation (ell : ℕ) (R l : ℝ)
    (w : SpectralHarmonicWeight R) (c : ℝ) (hc : 0 < c)
    (hcr : ∀ᵐ r ∂radialPressureMeasure R, c ≤ w.density r)
    (hca : ∀ᵐ r ∂spectralAngularMeasure R, c ≤ w.density r)
    (F : StrongDual ℝ (SpectralHarmonicPair ell R)) (v : SpectralHarmonicCore ell R l) :
    spectralHarmonicPairForm ell R w (spectralHarmonicCoreInverse ell R l w c hc hcr hca F) v=F v :=
  spectralRestrictedInverse_equation (spectralHarmonicCoreSubspace ell R l)
    (spectralHarmonicPairForm ell R w) c hc (spectralHarmonicPairForm_lower ell R w c hcr hca) F v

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

theorem limitPencil_variational (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hl : 0 < l) (hlR : l < R)
    (K : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R)
    (z : SpectralRadialObservationSpace R) :
    s.limitPencil ell hl hlR K z=z ↔
      ∃ u : SpectralHarmonicPair ell R, u ∈ spectralHarmonicCoreSubspace ell R l ∧
        spectralHarmonicObservation ell R (hl.trans hlR) u=z ∧
        ∀ v : SpectralHarmonicCore ell R l,
          spectralHarmonicPairForm ell R s.limitWeight u v=inner ℝ (K z) v := by
  let F := toDual ℝ (SpectralHarmonicPair ell R) (K z)
  have hobs : s.limitPencil ell hl hlR K z=
      spectralHarmonicObservation ell R (hl.trans hlR) (s.limitInverse ell F) := rfl
  constructor
  · intro h
    refine ⟨s.limitInverse ell F,?_,hobs.symm.trans h,?_⟩
    · exact spectralHarmonicCoreInverse_mem ell R l s.limitWeight s.lower s.lower_pos
        s.limit_radial_lower s.limit_angular_lower F
    · exact fun v => spectralHarmonicCoreInverse_equation ell R l s.limitWeight
        s.lower s.lower_pos s.limit_radial_lower s.limit_angular_lower F v
  · rintro ⟨u,hcore,hu,hv⟩
    have he : u=s.limitInverse ell F :=
      spectralHarmonicCoreInverse_unique ell R l s.limitWeight s.lower s.lower_pos
        s.limit_radial_lower s.limit_angular_lower F u hcore hv
    rw [hobs,← he]
    exact hu

end DefocusingNLS.SpectralPenaltyFamily

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPencilComplexEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The limiting compact-pencil equation supplies the full complex weak equation. -/

open MeasureTheory
namespace DefocusingNLS

theorem spectralHarmonicCore_smul_mem (ell : ℕ) (R l : ℝ)
    (u : SpectralHarmonicPair ell R) (hu : u ∈ spectralHarmonicCoreSubspace ell R l)
    (c : ℂ) : c • u ∈ spectralHarmonicCoreSubspace ell R l := by
  rw [spectralHarmonicCore_mem] at hu ⊢
  let V : SpectralHarmonicPair ell R →L[ℂ] SpectralRadialL2 R :=
    ((spectralRadialValue R).comp (spectralHarmonicRadialForget ell R)).comp
      (WithLp.fstL 2 ℂ (SpectralHarmonicEnergy ell R) (SpectralHarmonicEnergy ell R))
  change (fun r => V (c • u) r) =ᵐ[(radialPressureMeasure R).restrict (Set.Iic l)] 0
  rw [map_smul]
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (V u)),hu] with r hs hr
  rw [hs,Pi.smul_apply]
  change V u r=0 at hr
  rw [hr,smul_zero]
  rfl

namespace SpectralPenaltyFamily
variable {R l : ℝ}

theorem limitPencil_complex_variational (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hl : 0 < l) (hlR : l < R)
    (K : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R)
    (z : SpectralRadialObservationSpace R) :
    s.limitPencil ell hl hlR K z=z ↔
      ∃ u : SpectralHarmonicPair ell R, u ∈ spectralHarmonicCoreSubspace ell R l ∧
        spectralHarmonicObservation ell R (hl.trans hlR) u=z ∧
        ∀ v : SpectralHarmonicCore ell R l,
          spectralHarmonicPairComplexForm ell R s.limitWeight u v=inner ℂ (K z) v := by
  rw [s.limitPencil_variational ell hl hlR K z]
  constructor
  · rintro ⟨u,hu,hobs,hweak⟩
    refine ⟨u,hu,hobs,fun v => ?_⟩
    apply spectralHarmonicPairComplexForm_of_real
    · exact hweak v
    · exact hweak ⟨Complex.I • (v : SpectralHarmonicPair ell R),
        spectralHarmonicCore_smul_mem ell R l v v.property Complex.I⟩
  · rintro ⟨u,hu,hobs,hweak⟩
    refine ⟨u,hu,hobs,fun v => ?_⟩
    have h := congrArg Complex.re (hweak v)
    simpa only [spectralHarmonicPairComplexForm_re,spectralHarmonicPairInner_re] using h

end SpectralPenaltyFamily
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCompactChainLift
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A first-order chain for the actual compact pencil lifts to the constrained
weak equations, with both the volume and boundary derivative load retained. -/

namespace DefocusingNLS.SpectralPenaltyFamily
variable {R l : ℝ}

theorem limitInverse_complex_load (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hl : 0 < l) (hlR : l < R) (F : SpectralHarmonicPair ell R) :
    let u := s.limitInverse ell (InnerProductSpace.toDual ℝ (SpectralHarmonicPair ell R) F)
    u ∈ spectralHarmonicCoreSubspace ell R l ∧
      spectralHarmonicObservation ell R (hl.trans hlR) u = s.observedComplexLimit ell hl hlR F ∧
      ∀ v : SpectralHarmonicCore ell R l,
        spectralHarmonicPairComplexForm ell R s.limitWeight u v = inner ℂ F v := by
  let u := s.limitInverse ell (InnerProductSpace.toDual ℝ (SpectralHarmonicPair ell R) F)
  have hreal (v : SpectralHarmonicCore ell R l) :
      spectralHarmonicPairForm ell R s.limitWeight u v = inner ℝ F v :=
    spectralHarmonicCoreInverse_equation ell R l s.limitWeight s.lower s.lower_pos
      s.limit_radial_lower s.limit_angular_lower _ v
  refine ⟨spectralHarmonicCoreInverse_mem ell R l s.limitWeight s.lower s.lower_pos
    s.limit_radial_lower s.limit_angular_lower _, rfl, ?_⟩
  intro v
  apply spectralHarmonicPairComplexForm_of_real
  · exact hreal v
  · exact hreal ⟨Complex.I • (v : SpectralHarmonicPair ell R),
      spectralHarmonicCore_smul_mem ell R l v v.property Complex.I⟩

theorem limitPencil_chain_lift_oai (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hl : 0 < l) (hlR : l < R)
    (K D : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R)
    (z₀ z₁ : SpectralRadialObservationSpace R)
    (h₀ : s.limitPencil ell hl hlR K z₀ = z₀)
    (h₁ : z₁ - s.limitPencil ell hl hlR K z₁ = s.limitPencil ell hl hlR D z₀) :
    ∃ u₀ u₁ : SpectralHarmonicPair ell R,
      u₀ ∈ spectralHarmonicCoreSubspace ell R l ∧
      u₁ ∈ spectralHarmonicCoreSubspace ell R l ∧
      spectralHarmonicObservation ell R (hl.trans hlR) u₀ = z₀ ∧
      spectralHarmonicObservation ell R (hl.trans hlR) u₁ = z₁ ∧
      (∀ v : SpectralHarmonicCore ell R l,
        spectralHarmonicPairComplexForm ell R s.limitWeight u₀ v = inner ℂ (K z₀) v) ∧
      ∀ v : SpectralHarmonicCore ell R l,
        spectralHarmonicPairComplexForm ell R s.limitWeight u₁ v = inner ℂ (K z₁ + D z₀) v := by
  obtain ⟨u₀, hu₀, ho₀, he₀⟩ := (s.limitPencil_complex_variational ell hl hlR K z₀).mp h₀
  let u₁ := s.limitInverse ell
    (InnerProductSpace.toDual ℝ (SpectralHarmonicPair ell R) (K z₁ + D z₀))
  obtain ⟨hu₁, ho₁, he₁⟩ := s.limitInverse_complex_load ell hl hlR (K z₁ + D z₀)
  refine ⟨u₀, u₁, hu₀, hu₁, ho₀, ?_, he₀, he₁⟩
  rw [ho₁, map_add]
  change s.limitPencil ell hl hlR K z₁ + s.limitPencil ell hl hlR D z₀ = z₁
  rw [← h₁]
  abel

end DefocusingNLS.SpectralPenaltyFamily

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.SpectralPenaltyFamily.limitPencil_chain_lift_oai := @OAI.DefocusingNLS.SpectralPenaltyFamily.limitPencil_chain_lift_oai
