-- Prove2me | solution 1 for OAI.NumberTheory.Beal.NeutralSubstitution.cooled_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:57:02.915109+00:00
-- url     : https://prove2.me/submissions/98eefbba-e58e-45f1-9178-c0584b6f12aa

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Defs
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
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.WithTop
import Definitions.hex_02.hex_b5.Def_OAIQ852BL010
import Theorems.hex_85.hex_13.Thm_OAI_NumberTheory_Beal_NeutralSubstitution_prime_log_pos_q852
import Theorems.hex_84.hex_08.Thm_OAI_NumberTheory_Beal_NeutralSubstitution_tapped_conj_q852
import Theorems.hex_40.hex_77.Thm_OAI_NumberTheory_Beal_ProbeCalculus_World_sees_finset_sup_q852
import Theorems.hex_54.hex_25.Thm_OAI_NumberTheory_Beal_ScaledModel_RealizesProfile_congr_q852
import Theorems.hex_13.hex_3a.Thm_OAI_NumberTheory_Beal_ScaledModel_RealizesProfile_up_of_exact_q852
import Theorems.hex_ec.hex_bc.Thm_OAI_NumberTheory_Beal_WindowPrice_System_C_transfer_q852
import Theorems.hex_9f.hex_83.Thm_OAI_NumberTheory_Beal_WindowPrice_Tap_sees_read_q852
import Theorems.hex_35.hex_3a.Thm_OAI_NumberTheory_Beal_WindowPrice_Test_Taps_pure_q852

section
-- module Solutions.OAIQ852BL.Beal_Asymptotic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prices modulo vanishing errors

The ordered real vector space `OAI.NumberTheory.Beal.Asymptotic u` treats inequalities between
possibly divergent quantities up to errors going to zero along the ultrafilter
`u`. All elements between real constants are real constants.
-/

section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Beal

variable {ι : Type*} (u : Ultrafilter ι)

namespace Asymptotic

variable {u} {f g : ι → ℝ} {a b : ℝ}

variable {x y : Asymptotic u}

theorem const_mul (a b : ℝ) : const u (a*b) = a • const u b :=
  map_smul (const u) a b

end Asymptotic

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_PrimeEstimate_ErrorTerm
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open Real Filter
open scoped Classical

namespace OAI.NumberTheory.Beal.PrimeEstimate

lemma mem_primes {x : ℝ} {p : Nat.Primes} :
    p ∈ primes x ↔ log p.val ≤ x := by
  simp [primes]

end OAI.NumberTheory.Beal.PrimeEstimate
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Denominators
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real Filter
open scoped Topology

variable {I D : Band} {p : Nat.Primes}

lemma mem_denominators :
    p ∈ denominators I D ↔
      p.val * I.lo ≤ D.lo ∧ D.hi < p.val * I.hi := by
  simp [denominators, PrimeEstimate.mem_primes, log_le_log_iff (prime_pos _) (div_pos D.pos I.pos),
    log_le_log_iff (prime_pos _) (div_pos D.hi_pos I.hi_pos),
    le_div_iff₀ I.pos, le_div_iff₀ I.hi_pos]

lemma denominators_band (hp : p ∈ denominators I D) : D ≤ I.scale _ (prime_pos p) :=
  Band.le_iff.mpr ⟨(mem_denominators.mp hp).1, (mem_denominators.mp hp).2.le⟩

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Cooling
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open Spectral Gauge

variable {I D : Band} {δ : ℝ} {p : Nat.Primes}

lemma cooling_pos (hδ : 0 < δ) : 0 < cooling I δ p :=
  mul_pos (div_pos zero_lt_two (mul_pos I.pos hδ))
    (div_pos (prime_log_pos_q852 _) (prime_pos _))

lemma cooling_budget (hδ : 0 < δ) (hp : p ∈ denominators I D) {u : ℝ} (hu : u ∈ D) :
    2 * log p.val / u ≤ cooling I δ p * δ := by
  have hlo := I.pos
  have hpp := prime_pos p
  calc
    _ ≤ 2 * log p.val / (p.val * I.lo) :=
      div_le_div_of_nonneg_left (mul_nonneg zero_le_two (prime_log_pos_q852 p).le)
        (by positivity) ((mem_denominators.mp hp).1.trans hu.1)
    _ = _ := by unfold cooling; field_simp

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_SaturationAssignments
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation

namespace World

variable [Costs]

theorem At.cool_on (hx : W.At a x) (hi : W.Typed I x)
    (h : ∀ r ∈ I, temp r b ≤ temp r a) :
    W.At b x :=
  AtSeq.cool_on hx hi (.of_forall fun _ => h)

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeRestriction
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Probe
open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World
variable {P Q : Probe L I X}

variable [Costs]

theorem res_shift (P : Probe L I X) (a : Plane) (h : J ≤ I) :
    (P.shift a).res J = (P.res J).shift a := res_shiftSeq P _ h

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeFocus
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

theorem shift_focus (P : Probe L J X) (a b : Plane) (h : J ≤ I) :
    (P.focus I a).shift b = (P.shift b).focus I (a+b) := by
  apply eq_focus h
  · rw [res_shift _ _ h, res_focus _ _ h]
  · intro K k ha
    rw [res_shift _ _ k, res_focus_apart _ _ h k ha, shift_tap]

/-! ## Masks -/

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadInterpolation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

theorem Ctx.price_shift_mix [Costs] (Γ : Ctx L D)
    {t : ℝ} (h : c = (1-t) • a + t • b) :
    (Γ.shift (fun _ => c)).price =
      (1-t) • (Γ.shift (fun _ => a)).price + t • (Γ.shift (fun _ => b)).price := by
  simp only [price_shift, h, Costs.drift_mix, Asymptotic.mk_add, Asymptotic.mk_const_mul, smul_add]
  rw [add_add_add_comm ((1-t) • Γ.price), mix_eq]

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R₀ R₁ Rm S₀ S₁ Sm : Read L A} {t : ℝ}

variable [Costs] {x : ∀ i, D i → X i}

theorem Interp.mono (h : Interp t R₀ R₁ Rm)
    (h₀ : R₀ ≤ S₀) (h₁ : R₁ ≤ S₁) (hm : Sm ≤ Rm) :
    Interp t S₀ S₁ Sm := by
  intro ε hε
  obtain ⟨_,_,_,k,k₀,k₁,km⟩ := h ε hε
  exact ⟨_,_,_, k, k₀.mono le_rfl h₀, k₁.mono le_rfl h₁, km.mono hm le_rfl⟩

theorem interp_ticket_shift (p : ProbeRequest L X) (h : c = (1 - t) • a + t • b) :
    Interp t (mk A (p.shift (fun _ => a))) (mk A (p.shift (fun _ => b)))
      (mk A (p.shift (fun _ => c))) := by
  refine Blend.interp ⟨_, _, _, _, _, models_ticket _, models_ticket _, models_ticket _, ?_, ?_⟩
  · subst c
    exact .of_forall fun i => ((Body.Slide.refl (p.P.b i)).shift a b).comap _
  · simp only [Rig.ticket_fee, ProbeRequest.shift, Raw.seed_shift]
    exact Ctx.price_shift_mix _ h

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadBridge
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

section

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem Probe.read_mk (p : Raw L Y) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    (mk I p).read f = Read.mk A ⟨_,p,f⟩ :=
  Read.ext fun _ _ hx => by
    rw [World.sees_read hf, World.has_mk, World.sees_mk, and_iff_right (hx.typed hf)]

end

variable [Costs]

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {t : ℝ}

theorem interp_read_shift [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (P : Probe L I Y) (h : c = (1 - t) • a + t • b) :
    Interp t ((P.shift a).read f : Read L A)
      ((P.shift b).read f) ((P.shift c).read f) := by
  simp only [Probe.shift, Probe.shiftSeq, Probe.read_mk _ hf]
  exact interp_ticket_shift ⟨_,P.rep,f⟩ h

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadingLaws
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The reading calculus (API)

-/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
attribute [local instance] Cone.costs

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}

/-! ## Worlds, typing, tap supply -/

namespace World

theorem At.cool_on (hx : W.At a x) (hi : W.Typed I x)
    (h : ∀ r ∈ I, temp r b ≤ temp r a) :
    W.At b x :=
  Internal.World.At.cool_on hx hi h

theorem typed_const (W : World L) (I : Sector) (f : ∀ i, X i) :
    W.Typed I (fun i _ => f i) :=
  Internal.World.typed_const W I f

theorem Typed.of_factors (hx : W.Typed I x)
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.Typed I y :=
  Internal.World.Typed.of_factors hx h

@[simp] theorem typed_zero [∀ i, Zero (X i)] : W.Typed I (0 : W.Val X) :=
  W.typed_const _ (fun _ => 0)

end World

/-! ## Worlds and probe logic -/

/-! ## Length, lattice, defect -/

namespace Probe

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q R : Probe L I X}

/-! ## Pull and transfer -/

/-! ## Sector restrictions -/

/-! ## Focus -/

theorem shift_focus (P : Probe L J X) (a b : Plane) (h : J ≤ I) :
    (P.focus I a).shift b = (P.shift b).focus I (a+b) :=
  Internal.Probe.shift_focus P a b h

/-! ## Masks -/

end Probe

/-! ## Reading order and logic -/

/-! ## Read bounds -/

/-! ## Reading comparison by defect -/

/-! ## Joint convexity -/

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R₀ R₁ Rm S₀ S₁ Sm : Read L A} {t : ℝ}

theorem Interp.mono (h : Interp t R₀ R₁ Rm)
    (h₀ : R₀ ≤ S₀) (h₁ : R₁ ≤ S₁) (hm : Sm ≤ Rm) :
    Interp t S₀ S₁ Sm :=
  Internal.Read.Interp.mono h h₀ h₁ hm

theorem interp_read_shift [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (P : Probe L I Y) (h : c = (1 - t) • a + t • b) :
    Interp t ((P.shift a).read f : Read L A)
      ((P.shift b).read f) ((P.shift c).read f) :=
  Internal.Read.interp_read_shift hf P h

end Read

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ScaledModel
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open NumberField OAI.NumberTheory.Transcendence.Arith Filter Topology

namespace OAI.NumberTheory.Beal

variable {K : Type} [Field K] [NumberField K]

namespace ScaledModel

variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

include L in
theorem nonneg : 0 ≤ κ :=
  ge_of_tendsto' L.tendsto_bt fun i => (mul_pos (L.b_pos i) (L.t_pos i)).le

end ScaledModel
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Syntax
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open NumberField OAI.NumberTheory.Transcendence.Arith Cone WindowPrice

namespace Signals

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J : Type} (Y : Signals K A J) (s : Spectral.Input K)

variable [Fintype J]

lemma only_taps (d : ℝ) : (Y.taps d).Taps := by simp [Test.Taps, taps]

end Signals
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Laws
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} [WindowLaws Z] {W : World Z.series}
variable {I J : Sector} {c : Cut} {S T V : Shape}
variable {a b t : ℝ} {f g h : ℝ → ℝ}

lemma has_view_scale (hf : Radial a f) {x d} (hx : Z.Val x d) {y}
    (hy : W.Has (Z.view c S a (fun r => max a (f r - d / r))) y) :
    W.Has (Z.view c S a f) (fun j ω => S.scale (x j) (y j ω)) :=
  (World.has_pull.mp (hy.mono (view_pull_scale hf hx).le)).2

/-! ## Capacity and defect -/

end OAI.NumberTheory.Beal.ScaledModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_Basic
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.World

open Cone Filter NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {K : Type} [Field K]
variable {c : Cut} {d e : ℝ} {m n : ℕ}
variable {x y : W.Val (fun _ => 𝓞 K)}

theorem hasTapMod_const (W : World L) (c : Cut) (d : ℝ) (m : ℕ) (x : ι → 𝓞 K) :
    W.HasTapMod c d m (fun i _ => x i) where
  typed := typed_const ..
  floor := at_const ..
  send _ _ := has_const ..

@[simp] theorem hasTapMod_zero : W.HasTapMod c d m (0 : W.Val (fun _ => 𝓞 K)) :=
  hasTapMod_const _ _ _ _ 0

theorem HasTapMod.map {K' : Type} [Field K']
    (hx : W.HasTapMod c d m x) (f : ι → (𝓞 K →+ 𝓞 K')) :
    W.HasTapMod c d m (fun i w => f i (x i w)) where
  typed := hx.typed.map _
  floor := hx.floor.map _
  send φ hφ := hx.send (fun i => (φ i).comp (f i)) (by
    intro i z
    rw [AddMonoidHom.comp_apply, map_nsmul, hφ])

theorem HasTapMod.mul_left (hx : W.HasTapMod c d m x) (a : 𝓞 K) :
    W.HasTapMod c d m (fun i w => a * x i w) :=
  hx.map fun _ => AddMonoidHom.mulLeft a

theorem hasTapMod_sum {κ : Type*} {x : κ → W.Val (fun _ => 𝓞 K)} {s : Finset κ}
    (h : ∀ j ∈ s, W.HasTapMod c d m (x j)) :
    W.HasTapMod c d m (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj hs =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add <| hs (fun k hk => h k (by simp [hk]))

theorem hasTapMod_pointwise_sum {κ : Type*} {x : κ → W.Val (fun _ => 𝓞 K)} {s : Finset κ}
    (h : ∀ j ∈ s, W.HasTapMod c d m (x j)) :
    W.HasTapMod c d m (fun i w => ∑ j ∈ s, x j i w) := by
  simpa only [← Finset.sum_apply] using hasTapMod_sum h

/-- Changing the exterior tap of a focus when the new tap is known. -/
theorem Has.change_focus
    {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x : W.Val G} {I J : Sector} {a b : Plane} {P : Probe L J G}
    (hx : W.Has (P.focus I a) x) (h : J ≤ I) (hb : W.At b x) :
    W.Has (P.focus I b) x := by
  refine (has_sup.mpr ⟨hx, has_tap.mpr ⟨hx.typed, hb⟩⟩).mono ?_
  rw [Probe.focus_le_iff h le_sup_right, Probe.res_sup _ _ h, Probe.res_focus _ _ h]
  exact le_sup_left

end OAI.NumberTheory.Beal.ProbeCalculus.World
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ScaledModel_ProfileClosure
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
open Filter

namespace ScaledModel.RealizesProfile
variable {L} {W : World L.series} {c : Cut}
variable {x y : W.Val (fun _ => 𝓞 K)} {f g : ℝ → ℝ}

theorem const (a : L.ι → 𝓞 K) : L.RealizesProfile W c f (fun j _ => a j) :=
  ⟨W.typed_const _ _, W.at_const _ _, W.has_const _ _⟩

@[simp] theorem zero : L.RealizesProfile W c f 0 := const _

theorem add (hx : L.RealizesProfile W c f x) (hy : L.RealizesProfile W c f y) :
    L.RealizesProfile W c f (x+y) :=
  ⟨hx.typed.add hy.typed, hx.floor.add hy.floor,
    by simpa only [Pi.add_apply, map_add] using! hx.has.add hy.has⟩

theorem sum {ι : Type*} {s : Finset ι} {x : ι → W.Val (fun _ => 𝓞 K)}
    (hx : ∀ i ∈ s, L.RealizesProfile W c f (x i)) : L.RealizesProfile W c f (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert i s h ih =>
    rw [Finset.sum_insert h]
    exact (hx _ (by simp)).add (ih fun _ hj => hx _ (by simp [hj]))

variable [WindowLaws L]

/-- Change of scalar, exact including descent. -/
theorem smul_iff (hf : Radial 0 f) {a : 𝓞 K} (ha : a ≠ 0) :
    L.RealizesProfile W c f (a • x) ↔
      L.RealizesProfile W c (fun r => max 0 (f r - (κ * -Real.log (v.abv a)) / r)) x := by
  constructor
  · rintro ⟨tx, fx, px⟩
    have e : ∀ᶠ j in L.U, ∀ i k, (a • x) j i = (a • x) j k → x j i = x j k :=
      Eventually.of_forall fun _ _ _ => mul_left_cancel₀ ha
    have t := tx.of_factors e
    have u := fx.of_factors e
    refine ⟨t, u, ?_⟩
    rw [← view_pull_scale hf (L.val_glob ha), up_zero, World.has_pull, World.has_tap]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul] at px
    exact ⟨⟨t.map _, u.map _⟩, px⟩
  · rintro ⟨tx, fx, px⟩
    refine ⟨tx.map (fun _ z => a*z), fx.map (fun _ z => a*z), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact has_view_scale hf (L.val_glob ha) px

theorem smul_boost (hx : L.RealizesProfile W c f x) (hf : Radial 0 f) (hg : Radial 0 g)
    {a : 𝓞 K} (h : a ≠ 0 → ∀ r, 0 < r → 0 < g r →
      g r ≤ f r + (κ * -Real.log (v.abv a)) / r) :
    L.RealizesProfile W c g (a • x) := by
  by_cases ha : a = 0
  · simp [ha]
  rw [smul_iff hg ha]
  have hd := (L.val_glob ha).nonneg
  refine hx.mono hf (hg.tilt hd)
    fun r hr => max_le (hf.le hr) (sub_le_iff_le_add.mpr ?_)
  rcases le_or_gt (g r) 0 with hn | hp
  · exact hn.trans (add_nonneg (hf.le hr) (div_nonneg hd hr.le))
  · exact h ha r hr hp

/-- Boost over the existing profile, without introducing new positive support. -/
private theorem boost (hg : Radial 0 g) {d : ℝ} (hd : 0 ≤ d) :
    ∃ h, Radial 0 h ∧ ∀ r, 0 < r → h r = if 0 < g r then g r + d / r else 0 := by
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
  · exact Measurable.ite (measurableSet_lt measurable_const hg.measurable)
      (hg.measurable.add (measurable_const.div measurable_id')) measurable_const
  · intro r hr
    split
    · exact add_nonneg (hg.le hr) (div_nonneg hd hr.le)
    · exact le_rfl
  · obtain ⟨l, hl, hl'⟩ := hg.lower
    obtain ⟨M, hM⟩ := hg.bdd
    refine ⟨M + d/l, fun r hr => ?_⟩
    split
    · next hp =>
        exact add_le_add (hM _ hr) (div_le_div_of_nonneg_left hd hl
          (le_of_not_gt fun h => hp.ne' (hl' _ hr h)))
    · exact add_nonneg ((hg.le hr).trans (hM _ hr)) (div_nonneg hd hl.le)
  · exact hg.near.mono fun r hr => by simp [hr]

/-- Windows propagate through `K`-linear combinations, whenever on the
support of the target profile each input profile, shifted by the valuation
of its nonzero coefficient, dominates the target.
No separate typing hypothesis on the output is needed. -/
theorem linearCombination {ι : Type*} (s : Finset ι) (a : ι → K)
    {x : ι → W.Val (fun _ => 𝓞 K)} {f : ι → ℝ → ℝ}
    (hx : ∀ i ∈ s, L.RealizesProfile W c (f i) (x i))
    (hy : ∀ j ω, (y j ω : K) = ∑ i ∈ s, a i * x i j ω)
    (hf : ∀ i ∈ s, Radial 0 (f i)) (hg : Radial 0 g)
    (h : ∀ i ∈ s, a i ≠ 0 → ∀ r, 0 < r → 0 < g r →
      g r ≤ f i r + (κ * -Real.log (v.abv (a i))) / r) :
    L.RealizesProfile W c g y := by
  obtain ⟨⟨b, hb⟩, hb'⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (𝓞 K)) s a
  have b_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have b_ne' : (b : K) ≠ 0 := by simpa
  have hnum : ∀ i ∈ s, ∃ n : 𝓞 K, (n : K) = b * a i := hb'
  choose! n hn using hnum
  have e : b • y = ∑ i ∈ s, n i • x i := by
    funext j ω
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    apply RingOfIntegers.ext
    push_cast
    change (b : K) * (y j ω : K) = ∑ i ∈ s, (n i : K) * (x i j ω : K)
    rw [hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [hn _ hi, mul_assoc]
  have hd := (L.val_glob b_ne).nonneg
  obtain ⟨f', hf', ef'⟩ := boost hg hd
  suffices hs : L.RealizesProfile W c f' (b • y) by
    rw [smul_iff hf' b_ne] at hs
    refine hs.mono (hf'.tilt hd) hg fun r hr => ?_
    rcases le_or_gt (g r) 0 with hn | hp
    · exact le_max_of_le_left hn
    · apply le_max_of_le_right; rw [ef' r hr, ite_eq_left hp, add_sub_cancel_right]
  rw [e]
  refine sum fun i hi => (hx i hi).smul_boost (hf i hi) hf' ?_
  intro hn_ne r hr hp
  have ai_ne : a i ≠ 0 := by
    intro hz
    exact hn_ne (by simpa [hz] using hn _ hi)
  rw [ef' r hr] at hp ⊢
  split
  · next pos =>
      rw [hn _ hi, map_mul, Real.log_mul ((v.abv.pos b_ne').ne') ((v.abv.pos ai_ne).ne'),
        neg_add, mul_add, add_div, add_comm ((κ * _) / r), ← add_assoc]
      exact add_le_add_left (h i hi ai_ne r hr pos) _
  · next hn => simp [hn] at hp

end ScaledModel.RealizesProfile
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_RowRealization
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut}

private lemma clear_eq (χ : Row K) (y : Fin 2 → 𝓞 K) :
    ((∑ i, (clearRow χ).num i * y i : 𝓞 K) : K) = (clearRow χ).d * ∑ i, χ i * y i := by
  simp [Cleared.eqn, mul_add, mul_assoc]

variable {y : Fin 2 → W.Val (fun _ => 𝓞 K)} {D : Band} {t : ℝ} {χ : Row K}
variable [L.WindowLaws]

lemma RealizesRow.of_linearCombination {ι : Type} [Fintype ι] (x : ι → W.Val (fun _ => 𝓞 K))
    (a : ι → K) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Window 0 (f i))
    (hx : ∀ i, L.RealizesProfile W c (f i) (x i))
    (hy : ∀ j ω, ∑ k, χ k * y k j ω = ∑ i, a i * x i j ω)
    (hle : ∀ i, a i ≠ 0 → ∀ r ∈ D, t * r + κ * log (v.abv (a i)) ≤ f i r * r) :
    RealizesRow W c D t χ y := by
  let d := (clearRow χ).d
  refine ScaledModel.RealizesProfile.linearCombination Finset.univ (fun i => d * a i) (fun i _ => hx i)
    ?_ (fun i _ => (hf i).toRadial) (D.window_lid ..).toRadial ?_
  · intro j ω
    rw [clear_eq, hy, Finset.mul_sum]
    simp only [d, mul_assoc]
  intro i _ hai r hr h
  obtain ⟨hd, ha⟩ := mul_ne_zero_iff.mp hai
  by_cases hD : r ∈ D
  · rw [D.lid_of_mem _ _ _ hD] at h ⊢
    rw [max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le,
      map_mul, log_mul (v.abv.pos hd).ne' (v.abv.pos ha).ne']
    field_simp
    linarith [hle i ha r hD]
  rw [D.lid_of_notMem _ _ _ hD] at h
  exact False.elim (lt_irrefl _ h)

lemma RealizesRow.of_taps (σ : Gal(K/ℚ)) (hy : ∀ k, W.HasTapMod c t 0 (y k))
    (h : κ = 0 ∨ ∀ i, v.abv (χ i) ≤ 1) :
    RealizesRow W c D t χ (σ • y) := by
  refine RealizesRow.of_linearCombination (σ • y) χ (fun _ => D.up 0 t)
    (fun _ => D.window_up ..) (fun i => ScaledModel.RealizesProfile.up_of_exact_q852 (tapped_conj_q852 σ (hy i)) _)
    (fun _ _ => rfl) ?_
  intro i _ r hr
  rw [D.up_of_mem _ _ hr]
  have h' : κ * log (v.abv (χ i)) ≤ 0 := by
    rcases h with h | h
    · simp [h]
    exact mul_nonpos_of_nonneg_of_nonpos L.nonneg (log_nonpos (v.abv.nonneg _) (h i))
  exact (add_le_of_nonpos_right h').trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (D.pos.le.trans hr.1))

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_DenominatorCost
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Calibration.Tree.Frame.slots_erase _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {c : Cut} {s : Input K} {D : Band}

/-- Shift a two-layer feed up the Frobenius ladder; obtain a boost
worth two denominators. -/
private lemma two_layer [IsGalois ℚ K] [JetAPI K]
    (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {I : Band} (hp : v.resPrime ∈ denominators I D)
    {a t δ : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (ha : a = cooling I δ v.resPrime)
    {τ : Gal(K/ℚ)} {x : W.Val (fun _ => 𝓞 K)}
    (hx : L.Feeds W c ⟨τ, I.scale κ hk⟩ (a*(t + δ)) x)
    (hb : W.HasTapMod c (a*t) 0 x) :
    L.RealizesProfile W c ((D.scale κ hk).lid 0 (a*t) (κ * (2 * log v.resPrime.val)))
      (frob v • τ⁻¹ • x) := by
  have ha0 : 0 < a := ha ▸ cooling_pos hδ
  have ht0 := mul_nonneg ha0.le ht
  have hp0 := prime_pos v.resPrime
  have hlow := mul_pos hk (mul_pos zero_lt_two (prime_log_pos_q852 v.resPrime))
  refine JetAPI.feeds_frob hk hu ((D.scale κ hk).window_lid ..) ht0
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ.le) ha0.le) ?_ ?_ hx hb
  · intro r hr
    by_cases h : r ∈ D.scale κ hk
    · rw [Band.lid_of_mem _ _ _ _ h, max_eq_right (add_nonneg ht0 (div_nonneg hlow.le hr.le)),
        add_sub_cancel_left, mul_div_cancel₀ _ hr.ne']
    · rw [Band.lid_of_notMem _ _ _ _ h]
      exact (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr ht0)).trans hlow.le
  · intro r hr
    change _ ≤ (I.scale κ hk).up _ _ _
    by_cases h : (v.resPrime.val : ℝ) * r ∈ D.scale κ hk
    · have hm := (Band.mem_scale ..).mp h
      have hm' : r ∈ I.scale κ hk := by
        rw [Band.mem_scale, ← Band.mul_mem_scale _ _ hp0]
        exact denominators_band hp (by rwa [← mul_div_assoc])
      rw [Band.lid_of_mem _ _ _ _ h, Band.up_of_mem _ _ _ hm', mul_add]
      refine max_le_max ht0 (add_le_add le_rfl ?_)
      rw [ha]
      exact le_trans (by field_simp; exact le_rfl) (cooling_budget hδ hp hm)
    · rw [Band.lid_of_notMem _ _ _ _ h]
      exact ht0.trans (((I.scale κ hk).window_up ..).le hr)

lemma RealizesRow.of_loose [IsGalois ℚ K] [JetAPI K] [L.WindowLaws]
    (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hp : v.resPrime ∈ denominators s.band D)
    {a t δ : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (ha : a = cooling s.band δ v.resPrime)
    (σ : Gal(K/ℚ)) {y : Fin 2 → W.Val (fun _ => 𝓞 K)}
    (hy : ∀ k, W.HasTapMod c (a*t) 0 (y k))
    (hx : ∀ τ, L.Feeds W c ⟨τ, s.band.scale κ hk⟩ (a*(t + δ))
      (fun j ω => ∑ i, s.L (s.slot τ) i * y i j ω))
    {χ : Row K} (h : Loose s frob v χ) :
    RealizesRow W c (D.scale κ hk) (a*t) χ (σ • y) := by
  let x : W.Val (fun _ => 𝓞 K) :=
    fun j ω => ∑ i, s.L (s.slot (frob v)) i * (σ • y) i j ω
  let g := (D.scale κ hk).lid 0 (a*t) (κ * (2 * log v.resPrime.val))
  have hwin : L.RealizesProfile W c g x := by
    let τ := σ⁻¹ * frob v
    have e : frob v * τ⁻¹ = σ := by simp [τ]
    have el (i) : σ • s.L (s.slot τ) i = s.L (s.slot (frob v)) i := by
      apply RingOfIntegers.ext
      change σ (s.L (s.slot τ) i) = _
      rw [s.slot_eq, s.slot_eq]
      simp [τ]
    have hgot := two_layer hk hu hp hδ ht ha (hx τ)
      (World.hasTapMod_pointwise_sum (fun i _ => (hy i).mul_left _))
    rw [← mul_smul, e] at hgot
    exact hgot.congr_q852 (.of_forall (fun j => funext (fun ω => by simp [x, el])))
  obtain ⟨b, e, hb, he, heq⟩ := h
  refine RealizesRow.of_linearCombination (ι := Option (Fin 2))
    (fun i => i.elim x (σ • y)) (fun i => i.elim b e)
    (fun i => i.elim g (fun _ => (D.scale κ hk).up 0 (a*t))) ?_ ?_ ?_ ?_
  · rintro (_ | i)
    · exact Band.window_lid ..
    · exact Band.window_up ..
  · rintro (_ | i)
    · exact hwin
    · exact ScaledModel.RealizesProfile.up_of_exact_q852 (tapped_conj_q852 σ (hy i)) _
  · intro j ω
    rw [Fintype.sum_option]
    simp [x, heq]
    ring!
  · rintro (_ | i) hi r hr
    · change _ + κ * log (v.abv b) ≤ g r * r
      have hr0 := (D.scale κ hk).pos.trans_le hr.1
      dsimp [g]
      rw [Band.lid_of_mem _ _ _ _ hr]
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) hr0.le)
      rw [add_mul, div_mul_cancel₀ _ hr0.ne']
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((log_le_iff_le_exp (v.abv.pos hi)).mpr hb) hk.le)
    · simp only [Option.elim, Band.up_of_mem _ _ _ hr]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hk.le
        (log_nonpos (v.abv.nonneg _) (he i)))).trans
        (by gcongr; exact (D.scale κ hk).pos.le.trans hr.1; exact le_max_right ..)

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_Exact
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus

open Cone Filter NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {K : Type} [Field K]
variable {c : Cut} {d : ℝ}

variable [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}

variable [Fact (¬ CountableInterFilter u.toFilter)] {m : ℕ}

namespace Read

theorem tapMod_mono (hf : A.Typed c.I f) {d' : ℝ} (hd : d ≤ d') :
    (tapMod c d m f : Read L (fun _ => A)) ≤ tapMod c d' m f := by
  refine le_iff.mpr fun W x => ?_
  rw [World.sees_tapMod hf, World.sees_tapMod hf]
  exact fun ⟨ha,h⟩ => ⟨ha,h.mono hd⟩

omit [Fact (¬ CountableInterFilter u.toFilter)] in
theorem tapMod_nonpos (hf : A.Typed c.I f) (hd : d ≤ 0) :
    (tapMod c d m f : Read L (fun _ => A)) = ⊥ := by
  refine le_bot_iff.mp <| le_iff.mpr fun W x hx => ?_
  exact World.sees_tapMod_of hf hx.assigns (World.hasTapMod_of_nonpos
    (hx.assigns.typed (.of_forall fun _ => hf)) (hx.assigns.zero.map _) hd)

end Read
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_Interpolation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.RealizesProfile.zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Read

open Cone Filter NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {t : ℝ}

section

variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {I J : Sector} {f : ∀ i, X i → Y i}
variable (hf : ∀ᶠ i in u, (A i).Typed I (f i)) (hle : J ≤ I)
include hf hle

theorem read_shift_focus (P : Probe L J Y) (a b : Plane)
    (h : ∀ r ∈ I, temp r (b+a) ≤ 0) :
    (((P.focus I b).shift a).read f : Read L A) = ((P.shift a).focus I 0).read f := by
  rw [Probe.shift_focus _ _ _ hle]
  refine Read.ext fun W x hx => ?_
  rw [World.sees_read hf, World.sees_read hf]
  have h0 := hx.zero.map f
  have h1 := h0.cool_on (hx.typed hf) (b := b+a) (by simpa using h)
  exact ⟨fun ⟨_,h⟩ => ⟨hx,h.change_focus hle h0⟩,
    fun ⟨_,h⟩ => ⟨hx,h.change_focus hle h1⟩⟩

theorem interp_read_focus_shift (P : Probe L J Y) {a b c : Plane}
    (h : c = (1 - t) • a + t • b) :
    Interp t (((P.shift a).focus I 0).read f : Read L A)
      (((P.shift b).focus I 0).read f) (((P.shift c).focus I 0).read f) := by
  let g (r : ℝ) := max (temp r a) (max (temp r b) (temp r c))
  have hg : Continuous g := by unfold g temp; fun_prop
  obtain ⟨M,hM⟩ := ((show IsCompact (I : Set ℝ) from isCompact_Icc).image hg).bddAbove
  have hm (r) (hr : r ∈ I) : temp r a ≤ M ∧ temp r b ≤ M ∧ temp r c ≤ M := by
    simpa [g] using hM (Set.mem_image_of_mem g hr)
  have k := interp_read_shift hf (P.focus I (up (-M))) h
  rw [read_shift_focus hf hle, read_shift_focus hf hle, read_shift_focus hf hle] at k
  · exact k
  all_goals
    intro r hr
    obtain ⟨ha,hb,hc⟩ := hm r hr
    rw [temp_add, temp_up]
    linarith

theorem interp_read_mask {a b c : Plane}
    (h : c = (1 - t) • a + t • b) :
    Interp t ((Probe.mask (I := I) J 0 a).read f : Read L A)
      ((Probe.mask (I := I) J 0 b).read f) ((Probe.mask (I := I) J 0 c).read f) := by
  simpa [Probe.mask, Probe.shift_tap] using
    interp_read_focus_shift (L := L) hf hle (Probe.tap 0) h

end

variable {K X : Type} [Field K] [NumberField K]
variable [Finite X] [Nonempty X] {A : Env X} {c : Cut} {f : X → 𝓞 K}

theorem interp_tapMod (hf : A.Typed c.I f) {d₀ d₁ d : ℝ} {m : ℕ}
    (h : d = (1-t) * d₀ + t * d₁) :
    Interp t (tapMod c d₀ m f : Read L (fun _ => A)) (tapMod c d₁ m f) (tapMod c d m f) := by
  have hd : up d = (1-t) • up d₀ + t • up d₁ := by rw [h, up_add, up_mul, up_mul]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [tapMod_exact, tapMod_exact, tapMod_exact]
    exact interp_read_mask (by exact .of_forall fun _ => hf.post _) c.le hd
  · have : NeZero m := ⟨hm⟩
    rw [tapMod_ne_zero, tapMod_ne_zero, tapMod_ne_zero]
    exact interp_read_mask (by exact .of_forall fun _ => hf.post _) c.le hd

end OAI.NumberTheory.Beal.ProbeCalculus.Read
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Local
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

namespace WindowPrice.Win
open Filter

variable [L.WindowLaws] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable (w : Win K A) {D E : Band} {h s h' s' : ℝ}

open MeasureTheory

theorem interp_read_top {t H S : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hle : ∀ r ∈ D, H + S/r ≤ (1-t) * (h + s/r) + t * (h' + s'/r)) :
    Read.Interp t (w.read L D h s) (w.read L D h' s') (w.read L D H S) := by
  refine L.interp_view (D.window_lid ..).toRadial (D.window_lid ..).toRadial
    (D.window_lid ..).toRadial ht ?_ w.glob_typed
  intro r _
  by_cases hr : r ∈ D
  · simp only [D.lid_of_mem _ _ _ hr]
    have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    exact max_le
      (add_nonneg (mul_nonneg ht' (le_max_left ..)) (mul_nonneg ht.1 (le_max_left ..)))
      ((hle r hr).trans (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_right ..) ht')
        (mul_le_mul_of_nonneg_left (le_max_right ..) ht.1)))
  · simp [D.lid_of_notMem _ _ _ hr]

theorem interp_read {t H : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hle : H ≤ (1-t)*h + t*h') :
    Read.Interp t (w.read L D h s) (w.read L D h' s) (w.read L D H s) :=
  w.interp_read_top L ht fun _ _ => (add_le_add_left hle _).trans_eq (by ring)

end WindowPrice.Win

namespace WindowPrice
open Filter

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

theorem Tap.read_mono (t : Tap K A) {h h' : ℝ} (hh : h ≤ h') :
    t.read L h ≤ t.read L h' :=
  Read.tapMod_mono t.typed hh

theorem Tap.read_bot (t : Tap K A) {h : ℝ} (hh : h ≤ 0) :
    t.read L h = ⊥ :=
  Read.tapMod_nonpos t.typed hh

@[simp] theorem Tap.read_zero (t : Tap K A) : t.read L 0 = ⊥ :=
  t.read_bot L le_rfl

variable {Y : Type} [Finite Y] [Nonempty Y] {E : Env Y} {f : Y → X} (hf : E.Local A f)

theorem Tap.interp_read (x : Tap K A) {t h h' H : ℝ} (hle : H ≤ (1-t)*h + t*h') :
    Read.Interp t (x.read L h) (x.read L h') (x.read L H) :=
  (Read.interp_tapMod x.typed rfl).mono le_rfl le_rfl (x.read_mono L hle)

variable [L.WindowLaws]

theorem Cmd.interp_read (c : Cmd K A) {t h h' H : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hle : H ≤ (1-t)*h + t*h') :
    Read.Interp t (c.read L h) (c.read L h') (c.read L H) := by
  cases c with
  | tap x => exact x.interp_read L hle
  | win w D => exact w.interp_read L ht hle

end WindowPrice
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Standard
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

namespace ScaledModel
open WindowPrice

variable [L.WindowLaws] {X : Type} [Finite X] [Nonempty X] {A : Env X}

omit [L.WindowLaws] in
theorem testPrice_congr {t t' : Test K A} (h : t.read L = t'.read L) :
    L.testPrice.cost t = L.testPrice.cost t' :=
  congrArg (fun r => Asymptotic.st (Read.cost r)) h

end ScaledModel
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_CostReduction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tactic `reduce_test_cost`

Convert a goal about prices in a zoom lab to one about reading costs.
-/

namespace OAI.NumberTheory.Beal.WindowPrice.Unbill

-- Helpers: a certificate for a subexpression is just an equality.
section

variable {ι : Type} {u : Ultrafilter ι}
variable {x y : ℝ} {a b : Asymptotic u}

theorem le (h : Asymptotic.const u x = a) (k : Asymptotic.const u y = b) :
    a ≤ b → x ≤ y := by rw [← h, ← k, Asymptotic.const_le]; exact id

theorem add (h : Asymptotic.const u x = a) (k : Asymptotic.const u y = b) :
    Asymptotic.const u (x + y) = a + b := by rw [map_add, h, k]

theorem left (c : ℝ) (h : Asymptotic.const u x = a) :
    Asymptotic.const u (c * x) = c • a := by rw [Asymptotic.const_mul, h]

end

end OAI.NumberTheory.Beal.WindowPrice.Unbill
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Price
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
namespace WindowPrice
open Filter

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

namespace TestPrice.At

variable {b : TestPrice K} (hb : b.At v κ)
include hb

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem cost_congr {t t' : Test K A}
    (h : ∀ L : ScaledModel v κ, t.read L = t'.read L) :
    b.cost t = b.cost t' := by
  exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3; exact (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.transferEq K ec_h0 b (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) (fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) hb (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle X ec_h2 ec_h3 A t) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle X ec_h2 ec_h3 A t') (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 X ec_h2 ec_h3 A t) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 X ec_h2 ec_h3 A t') fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice_congr K ec_h0 ec_h1 v κ L X ec_h2 ec_h3 A t t' (h L)))

variable [pr : Profiles]
include pr

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem cost_interp {t₀ t₁ t : Test K A} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ L : ScaledModel v κ, Read.Interp s (t₀.read L) (t₁.read L) (t.read L)) :
    b.cost t ≤ (1-s)*b.cost t₀ + s*b.cost t₁ := by
  exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3; exact (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.transferLE K ec_h0 b (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) (fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) hb (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle X ec_h2 ec_h3 A t) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle X ec_h2 ec_h3 A t₀)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) s (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle X ec_h2 ec_h3 A t₁))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 X ec_h2 ec_h3 A t) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.add K ec_h0 (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A t₀)) (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HMul.hMul Real Real Real
    (@instHMul Real Real.instMul) s (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A t₁)) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A t₀)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.const_mul K ec_h0 (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s) (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A t₀) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A t₀) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 X ec_h2 ec_h3 A t₀)))) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) s (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A t₁)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.const_mul K ec_h0 s (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A t₁)
    (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A t₁) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 X ec_h2 ec_h3 A t₁))))) fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @OAI.NumberTheory.Beal.WindowPrice.Unbill.le (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t₀)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) s (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t₁))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X)
    (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 t)) (@HAdd.hAdd (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@instHAdd (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommMagma.toAdd (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommSemigroup.toAddCommMagma (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommMonoid.toAddCommSemigroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))
    (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))))) (@HSMul.hSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@instHSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SMulZeroClass.toSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddZero.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)))))))) (@DistribSMul.toSMulZeroClass Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))
    (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)))))) (@DistribMulAction.toDistribSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) Real.instMonoid (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))) (@Module.toDistribMulAction Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) Real.semiring (@AddCommGroup.toAddCommMonoid
    (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))) (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 t₀))) (@HSMul.hSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@instHSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SMulZeroClass.toSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddZero.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)))))))) (@DistribSMul.toSMulZeroClass Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)))))) (@DistribMulAction.toDistribSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) Real.instMonoid (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))) (@Module.toDistribMulAction Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) Real.semiring (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))) (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))))) s (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L)
    (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 t₁)))) (@OAI.NumberTheory.Beal.ScaledModel.const_testPrice K ec_h0 ec_h1 v κ L (@OAI.NumberTheory.Beal.Profiles.laws pr K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t) (@OAI.NumberTheory.Beal.WindowPrice.Unbill.add (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t₀)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) s (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t₁)) (@HSMul.hSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@instHSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SMulZeroClass.toSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddZero.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)))))))) (@DistribSMul.toSMulZeroClass Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)))))) (@DistribMulAction.toDistribSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) Real.instMonoid (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))) (@Module.toDistribMulAction Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) Real.semiring (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))) (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 t₀))) (@HSMul.hSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@instHSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SMulZeroClass.toSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddZero.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))
    (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)))))))) (@DistribSMul.toSMulZeroClass Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)))))) (@DistribMulAction.toDistribSMul Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) Real.instMonoid (@SubNegMonoid.toAddMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddGroup.toSubNegMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@AddCommGroup.toAddGroup (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))) (@Module.toDistribMulAction Real (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) Real.semiring (@AddCommGroup.toAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))) (@OAI.NumberTheory.Beal.Asymptotic.instModuleReal (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L))))))) s (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 t₁))) (@OAI.NumberTheory.Beal.WindowPrice.Unbill.left (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t₀)
    (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 t₀)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s) (@OAI.NumberTheory.Beal.ScaledModel.const_testPrice K ec_h0 ec_h1 v κ L (@OAI.NumberTheory.Beal.Profiles.laws pr K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t₀)) (@OAI.NumberTheory.Beal.WindowPrice.Unbill.left (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t₁) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X)
    (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 t₁)) s (@OAI.NumberTheory.Beal.ScaledModel.const_testPrice K ec_h0 ec_h1 v κ L (@OAI.NumberTheory.Beal.Profiles.laws pr K ec_h0 ec_h1 v κ L) X ec_h2 ec_h3 A t₁))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.Interp.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 v κ L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 v κ L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 t₀) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 t₁) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 v κ L X A ec_h2 ec_h3 t) s (h L) hs)))

end TestPrice.At

end WindowPrice
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Mix
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
namespace WindowPrice
open Filter

variable {X : Type} {A : Env X}

namespace Test

namespace Mix
omit [NumberField K]

variable {a b : ℝ}

theorem scale (x : Test K A) {r s t : ℝ} (h : t = a*r + b*s) :
    Mix a b (x.scale r) (x.scale s) (x.scale t) := by
  induction x using Test.induct with
  | zero => simpa using (Mix.zero (K := K) (A := A) (a := a) (b := b))
  | run =>
    simp only [scale_run, h]
    exact .run (le_of_eq (by ring))
  | add x y hx hy => simpa using hx.add hy

variable {x y z : Test K A}

theorem rescale (h : Mix a b x y z) {a' b' i j : ℝ} (hi : a = a'*i) (hj : b = b'*j) :
    Mix a' b' (x.scale i) (y.scale j) z := by
  induction h with
  | zero => simp only [map_zero]; exact .zero
  | run h => simp only [scale_run]; exact .run (by rw [← mul_assoc, ← hi, ← mul_assoc, ← hj]; exact h)
  | add _ _ hx hy => simp only [map_add]; exact hx.add hy

end Mix
end Test

variable [Finite X] [Nonempty X] {x y z : Test K A} {a s : ℝ}

theorem Test.Mix.interp [L.WindowLaws] (h : Test.Mix (1-s) s x y z)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Read.Interp s (x.read L) (y.read L) (z.read L) := by
  induction h with
  | zero => exact Read.interp_refl _ _
  | run h =>
    rw [Test.read_run, Test.read_run, Test.read_run]
    exact Cmd.interp_read L _ hs h
  | add _ _ hx hy => simpa using hx.sup hy

namespace TestPrice.At
variable [Profiles] {b : TestPrice K} (hb : b.At v κ)
include hb

theorem mix (hs : s ∈ Set.Icc (0 : ℝ) 1) (h : Test.Mix (1-s) s x y z) :
    b.cost z ≤ (1-s)*b.cost x + s*b.cost y :=
  hb.cost_interp hs fun L => h.interp L hs

end TestPrice.At

theorem Test.read_scale_zero_of [L.WindowLaws]
    (hx : x.All (fun w => w.slope v κ = 0)) :
    (x.scale 0).read L = ⊥ := by
  induction x using Test.induct2 <;> simp_all

theorem Test.read_scale_zero (L : ScaledModel v 0) [L.WindowLaws] (x : Test K A) :
    (x.scale 0).read L = ⊥ :=
  Test.read_scale_zero_of L fun _ _ _ _ => Win.slope_zero _

namespace System

variable [Profiles] (P : System K)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem C_scale_nonneg (ha : 0 ≤ a) (x : Test K A) :
    P.C.cost (x.scale a) = a * P.C.cost x := by
  exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4; exact (@Or.casesOn (@Eq Real (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a) (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real Real.partialOrder)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a) (fun (x_1 : Or (@Eq Real (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a) (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real Real.partialOrder)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a)) ↦ @Eq Real (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 P) X ec_h2 ec_h3 A (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A a) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a
    (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 P) X ec_h2 ec_h3 A x))) (@LE.le.eq_or_lt Real Real.partialOrder (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a ha) (fun (h : @Eq Real (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a) ↦ @Eq.ndrec Real (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (fun {a : Real} ↦ @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a → @Eq Real (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 P) X ec_h2 ec_h3 A (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A a) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a
    (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 P) X ec_h2 ec_h3 A x))) (fun (ha : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.transferEq K ec_h0 (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 P) (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.System.C_transfer_q852 K ec_h0 ec_h1 P) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle X ec_h2 ec_h3 A (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x)) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle X ec_h2 ec_h3 A x)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 X ec_h2 ec_h3 A (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))))
    (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.const_mul K ec_h0 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A x) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b X ec_h2 ec_h3 A x) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 X ec_h2 ec_h3 A x))) fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @Eq.mpr (@Eq Real (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid
    (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A x))) (@Eq Real (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real Real.semiring))))) (@id (@Eq Prop (@Eq Real (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass
    (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))))
    (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A x))) (@Eq Real (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real Real.semiring)))))) (@congrArg Real Prop (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@instMulZeroClassOfSemiring Real Real.semiring))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real Real.semiring)))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A x)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real Real.semiring)))) (fun (_a : Real) ↦ @Eq Real (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid
    (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x)) _a) (@MulZeroClass.zero_mul Real (@instMulZeroClassOfSemiring Real Real.semiring) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A x)))) (@OAI.NumberTheory.Beal.WindowPrice.Unbill.eq (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 (@OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A
    (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid
    (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)
    (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L X A ec_h2 ec_h3 (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid
    (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid
    (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))))))))) (@OAI.NumberTheory.Beal.ScaledModel.const_testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L (@OAI.NumberTheory.Beal.Profiles.laws ec_h4 K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) X ec_h2 ec_h3 A (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x)) (@OAI.NumberTheory.Beal.WindowPrice.Unbill.zero (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@Eq.mpr (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L X A ec_h2 ec_h3 (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero
    (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid
    (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))
    (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)))))))))) (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0)
    (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@Bot.bot (@OAI.NumberTheory.Beal.ProbeCalculus.Read
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OrderBot.toBot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@Preorder.toLE (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@PartialOrder.toPreorder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@SemilatticeSup.toPartialOrder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)
    (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun
    (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)))))))))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0)
    (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L X A ec_h2 ec_h3 (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0
    (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))))))))))
    (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@Bot.bot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun
    (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OrderBot.toBot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@Preorder.toLE (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)
    (@PartialOrder.toPreorder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@SemilatticeSup.toPartialOrder (@OAI.NumberTheory.Beal.ProbeCalculus.Read
    (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))))))))))) (@congrArg (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) Prop
    (@OAI.NumberTheory.Beal.WindowPrice.Test.read K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L X A ec_h2 ec_h3 (@DFunLike.coe (@AddMonoidHom (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (fun (x : @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) ↦ @OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoidHom.instFunLike (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A)
    (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real)))))) (@AddZeroClass.toAddZero (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddMonoid.toAddZeroClass (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCommMonoid.toAddMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@AddCancelCommMonoid.toAddCommMonoid (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 X A) (@Multiset.instAddCancelCommMonoid (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 X A) Real))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.scale K ec_h0 X A (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) x)) (@Bot.bot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OrderBot.toBot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)
    (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@Preorder.toLE (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@PartialOrder.toPreorder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X)
    (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@SemilatticeSup.toPartialOrder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3))) (fun (_a : @OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) ↦ @Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) _a) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)))))))))) (@OAI.NumberTheory.Beal.WindowPrice.Test.read_scale_zero K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) X A ec_h2 ec_h3 L (@OAI.NumberTheory.Beal.Profiles.laws ec_h4 K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) x))) (@Eq.mpr (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@Bot.bot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OrderBot.toBot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@Preorder.toLE
    (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@PartialOrder.toPreorder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@SemilatticeSup.toPartialOrder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0)
    (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)))))))))) (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))))))))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)))))))))) (@id (@Eq Prop (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2)
    (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@Bot.bot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OrderBot.toBot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)
    (@Preorder.toLE (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@PartialOrder.toPreorder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@SemilatticeSup.toPartialOrder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0)
    (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)))))))))) (@Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))))))))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))))))))))) (@congrArg (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) Prop (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2)
    (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@Bot.bot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OrderBot.toBot (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)
    (@Preorder.toLE (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@PartialOrder.toPreorder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@SemilatticeSup.toPartialOrder (@OAI.NumberTheory.Beal.ProbeCalculus.Read (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)
    (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3)))) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0)
    (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L))))))))) (fun (_a : @OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) ↦ @Eq (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) _a (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real
    (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)))))))))) (@OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.series K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ X) (fun (x : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ A) (fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h2) fun (i : @OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) ↦ ec_h3))) (@Eq.refl (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OfNat.ofNat (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (nat_lit 0) (@Zero.toOfNat0 (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@NegZeroClass.toZero (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubNegZeroMonoid.toNegZeroClass (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionMonoid.toSubNegZeroMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@SubtractionCommMonoid.toSubtractionMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@AddCommGroup.toDivisionAddCommMonoid (@OAI.NumberTheory.Beal.Asymptotic (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1
    (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)) (@OAI.NumberTheory.Beal.Asymptotic.instAddCommGroup (@OAI.NumberTheory.Beal.ScaledModel.ι K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.ScaledModel.U K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L)))))))))))))) a h ha) fun (h : @LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real Real.partialOrder)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) a) ↦ @OAI.NumberTheory.Beal.WindowPrice.System.C_scale K ec_h0 ec_h1 P X ec_h2 ec_h3 A a h x))

/-- Positive sublinearity on tops. -/
theorem C_mix (ha : 0 ≤ a) (hs : 0 ≤ s) (h : Test.Mix a s x y z) :
    P.C.cost z ≤ a*P.C.cost x + s*P.C.cost y := by
  have h' := P.C_transfer_q852.mix (s := 1/2) (by constructor <;> norm_num)
    (h.rescale (i := 2*a) (j := 2*s) (by ring) (by ring))
  rw [P.C_scale_nonneg (by positivity), P.C_scale_nonneg (by positivity)] at h'
  exact h'.trans_eq (by ring)

end System
end WindowPrice
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Recession
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
namespace WindowPrice
open Filter

variable {X : Type} {A : Env X}

/-! ## Dropping denominators -/

namespace Test

theorem Mix.premium {a b : ℝ} {x y z : Test K A} (h : Mix a b x y z)
    (v : FinPlace K) (κ : ℝ) :
    z.premium v κ = x.premium v κ := by
  induction h <;> simp_all

variable [Finite X] [Nonempty X]

theorem read_strip (L : ScaledModel v 0) (x : Test K A) :
    read L x.strip = read L x := by
  induction x using Test.induct2 <;> simp_all
  rfl

theorem read_ub_strip [L.WindowLaws] (x : Test K A) :
    (x.read L).UB (read L x.strip) (Asymptotic.const L.U (x.premium v κ)) := by
  induction x using Test.induct2 with
  | zero =>
    simp only [map_zero]; exact Read.ub_refl _
  | tap =>
    simp; exact Read.ub_refl _
  | win w D h =>
    have hn : 0 ≤ w.slope v κ := (L.val_glob w.ne).nonneg
    have h' := w.read_ub_excess L (h := h) (h' := h) (s := w.slope v κ) (s' := 0)
      (a := 0) (b := w.slope v κ) (D := D)
      (fun _ hr => add_nonneg le_rfl (div_nonneg hn (D.mem_pos hr).le)) (by simp)
    simpa using! h'
  | add _ _ hx hy => simpa using hx.sup hy

end Test

/-! ## Recession -/

omit [NumberField K] in
private theorem extrapolate {x y z : Test K A} (h : Test.Mix 1 1 x y z)
    {t : ℝ} (ht : 0 < t) :
    ∃ r, Test.Mix (1-t) t x r z ∧ Test.Mix 1 t⁻¹ x y r := by
  induction h with
  | zero => exact ⟨0, .zero, .zero⟩
  | run h =>
    refine ⟨_, .run (h.trans ?_), .run le_rfl⟩
    rw [mul_add, mul_inv_cancel_left₀ ht.ne']
    exact le_of_eq (by ring)
  | add _ _ hr hr' =>
    obtain ⟨r, h, hh⟩ := hr
    obtain ⟨r', h', hh'⟩ := hr'
    exact ⟨r+r', h.add h', hh.add hh'⟩

namespace System

variable [Finite X] [Nonempty X]

theorem C_strip (P : System K) (x : Test K A) :
    P.C.cost x.strip = P.C.cost x :=
  P.C_transfer_q852.cost_congr (fun _ => x.read_strip _)

variable [Profiles] (P : System K) (v : FinPlace K) (hκ : 0 < κ)
include hκ

theorem dom_premium (x : Test K A) :
    (P.W v κ).cost x ≤ P.C.cost x + x.premium v κ :=
  ((P.W_transfer v hκ).cost_le_of_ub (fun _ => x.read_ub_strip _)).trans
    (add_le_add_left ((P.dom v hκ x.pure_strip).trans_eq (P.C_strip x)) _)

open scoped Topology in
theorem recession {x y z : Test K A} (h : Test.Mix 1 1 x y z) :
    (P.W v κ).cost z ≤ (P.W v κ).cost x + P.C.cost y := by
  let f (t : ℝ) := (1-t)*(P.W v κ).cost x + P.C.cost y +
    t*(P.C.cost x + x.premium v κ)
  have hf : Continuous f := by unfold f; fun_prop
  have e : f 0 = (P.W v κ).cost x + P.C.cost y := by simp [f]
  rw [← e]
  apply ge_of_tendsto (hf.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
  obtain ⟨r, hz, hr⟩ := extrapolate h ht.1
  have er : (P.W v κ).cost r ≤ 1 * P.C.cost x + t⁻¹ * P.C.cost y + x.premium v κ :=
    (P.dom_premium v hκ r).trans (add_le_add
      (P.C_mix zero_le_one (inv_nonneg.mpr ht.1.le) hr) (hr.premium v κ).le)
  refine ((P.W_transfer v hκ).mix ⟨ht.1.le, ht.2⟩ hz).trans ?_
  refine (add_le_add_right (mul_le_mul_of_nonneg_left er ht.1.le) _).trans_eq ?_
  unfold f
  rw [mul_add t, mul_add t, mul_inv_cancel_left₀ ht.1.ne']
  ring

theorem recession_scale {s : ℝ} (hs : s ≤ 1) (t : Test K A) :
    (P.W v κ).cost t ≤ (P.W v κ).cost (t.scale s) + (1-s)*P.C.cost t := by
  rw [← P.C_scale_nonneg (sub_nonneg.mpr hs)]
  apply P.recession v hκ
  simpa using (Test.Mix.scale (r := s) (s := 1-s) (t := 1) (a := 1) (b := 1) t (by ring))

end System
end WindowPrice
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_NeutralSubstitution_Transmission
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J : Type} [Fintype J] (Y : Signals K A J)

variable {s : Input K} {S : Finset (FinPlace K)} {d : ℝ} {p : Nat.Primes} {m : ℕ}
  (a : Aux s frob S d p m) (hd : 0 ≤ d) {κ : ℝ} (hk : 0 < κ)
  {v : FinPlace K}

section
variable {κ₀ : ℝ} {L : ScaledModel v κ₀} {W : World L.series} {x : W.Val (fun _ => X)}

private lemma sees_taps (ha : W.Assigns (fun _ => A) x) (d : ℝ) :
    W.Sees ((Y.taps d).read L) x ↔
      ∀ j k, W.HasTapMod Y.cut (Y.t j - d) 0 (signal Y x j k) := by
  simp only [Signals.taps, Test.read_sum, World.sees_finset_sup_q852, Test.read_tap, Tap.sees_read_q852,
    ha, true_and, Finset.mem_univ, forall_true_left]
  rfl

private lemma sees_taps_scale (ha : W.Assigns (fun _ => A) x) (r : ℝ) :
    W.Sees (((Y.taps 0).scale r).read L) x ↔
      ∀ j k, W.HasTapMod Y.cut (r * Y.t j) 0 (signal Y x j k) := by
  simp only [Signals.taps, map_sum, Test.tap, Test.scale_run, sub_zero, Test.read_sum,
    World.sees_finset_sup_q852, Test.read_run, Cmd.read, Tap.sees_read_q852,
    ha, true_and, Finset.mem_univ, forall_true_left]
  rfl

private lemma sees_aux (ha : W.Assigns (fun _ => A) x) (t : J → ℝ) :
    W.Sees ((∑ i, ∑ k, ∑ j, ∑ σ, Test.win (Y.auxWin a hd i k j σ)
      ((a.D i).scale κ hk) (t j)).read L) x ↔
      ∀ i k j σ, RealizesRow W Y.cut ((a.D i).scale κ hk) (t j) (a.χ i k)
        ((σ : Gal(K/ℚ)) • signal Y x j) := by
  simp only [Test.read_sum, World.sees_finset_sup_q852, Test.read_win, Win.sees_read, ha,
    true_and, Finset.mem_univ, forall_true_left]
  rfl

end

variable [Profiles] (P : System K) (T : Test K A)

lemma cooled_q852_oai [IsGalois ℚ K] [JetAPI K]
    (hv : v ∉ S) (ht : ∀ j, 0 ≤ Y.t j) (hT : T.Pure)
    {δ r : ℝ} (hδ : 0 < δ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ i, v.resPrime ∈ denominators s.band (a.D i) →
      (v.abv (discr K) = 1 ∧ Supply s Y T hk δ v) ∧ r = cooling s.band δ v.resPrime) :
    (P.W v κ).cost (T + Y.star a hd hk) ≤ r * P.C.cost (T + Y.taps 0) +
      (1-r) * P.C.cost (T + Y.star a hd hk) := by
  apply (P.recession_scale v hk hr.2 _).trans
  rw [← P.C_scale_nonneg hr.1]
  refine add_le_add ?_ le_rfl
  have hp : ((T + Y.taps 0).scale r).Pure := by
    rw [Test.Pure, Test.all_scale, Test.all_add]
    exact ⟨hT, (Y.only_taps 0).pure_q852⟩
  apply le_trans _ (P.dom v hk hp)
  refine (P.W_transfer v hk).cost_le fun L => Read.le_iff.mpr fun W x hx => ?_
  have h := hx
  rw [map_add, Test.read_add, World.sees_sup] at h
  obtain ⟨h₁, h₂⟩ := h
  rw [map_add, Test.read_add]
  refine World.sees_sup.mpr ⟨h₁, ?_⟩
  simp only [Signals.star, map_sum, Test.win, Test.scale_run]
  refine (sees_aux Y a hd hk hx.assigns (fun j => r * Y.t j)).mpr fun i k j σ => ?_
  have hy := (sees_taps_scale Y hx.assigns r).mp h₂ j
  have hfin := (a.admits i k).fin v
  by_cases hi : v.resPrime ∈ denominators s.band (a.D i)
  · obtain ⟨⟨hu, hsupp⟩, he⟩ := hs i hi
    exact RealizesRow.of_loose hk hu hi hδ (ht j) he σ hy
      (hsupp r (he ▸ cooling_pos hδ) hr.2 L W x hx j) (hfin.loose hv)
  exact RealizesRow.of_taps σ hy (.inr (hfin.integral hv hi))

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.NeutralSubstitution.cooled_q852_oai := @OAI.NumberTheory.Beal.NeutralSubstitution.cooled_q852_oai
