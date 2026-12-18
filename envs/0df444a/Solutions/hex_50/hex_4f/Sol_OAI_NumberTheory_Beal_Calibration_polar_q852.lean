-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Calibration.polar_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:56:56.997025+00:00
-- url     : https://prove2.me/submissions/2e59826c-3b0b-4b24-a341-39887a8d1aca

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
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
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.WithTop
import Definitions.hex_02.hex_b5.Def_OAIQ852BL010
import Theorems.hex_6d.hex_25.Thm_OAI_NumberTheory_Beal_Calibration_State_denom_pos_q852
import Theorems.hex_12.hex_52.Thm_OAI_NumberTheory_Beal_ProbeCalculus_Read_UB_sup_left_q852
import Theorems.hex_08.hex_80.Thm_OAI_NumberTheory_Beal_ProbeCalculus_World_HasTapMod_sub_q852
import Theorems.hex_40.hex_77.Thm_OAI_NumberTheory_Beal_ProbeCalculus_World_sees_finset_sup_q852
import Theorems.hex_ec.hex_bc.Thm_OAI_NumberTheory_Beal_WindowPrice_System_C_transfer_q852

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
-- module Solutions.OAIQ852BL.Beal_WindowPrice_TestPrice
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Price oracles

The price of a test is a single number. Note: although tests add, their price
is emphatically *not* additive. One pays a marginal cost.

`TestPrice.Transfer` packages transfer of affine inequalities: if they hold for
certain oracles (typically obtained by evaluating in individual laboratories),
they hold for this oracle too. It lets us hide averaging.
-/

section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone

namespace TestPrice
variable {K : Type} [Field K] {b b' : TestPrice K}

variable {f g : TestPrice K → ℝ}

theorem Aff.neg (hf : Aff f) : Aff (fun b => -f b) := by
  simpa only [neg_one_mul] using hf.const_mul (-1)

theorem Aff.sub (hf : Aff f) (hg : Aff g) : Aff (fun b => f b - g b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Aff.mul_const (hf : Aff f) (c : ℝ) : Aff (fun b => f b * c) := by
  simpa only [mul_comm c] using hf.const_mul c

theorem Aff.div_const (hf : Aff f) (c : ℝ) : Aff (fun b => f b / c) := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

end TestPrice
end OAI.NumberTheory.Beal.WindowPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_Calibrated
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice Spectral
open NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {s : Input K}

namespace State

variable {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

-- q852 port: named copy of Lean's auxiliary `cost._proof_3` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 :
    ∀ {K : Type} [inst : Field.{0} K] [inst_1 : @NumberField.{0} K inst]
      {s : @OAI.NumberTheory.Beal.Spectral.Input K inst inst_1} {q : Nat} {A : Type}
      (S : @OAI.NumberTheory.Beal.Calibration.State K inst inst_1 s q A),
      Nonempty.{1}
        ((a :
            Prod.{0, 0} A
              (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K inst inst_1 s))) →
          Bool →
            @OAI.NumberTheory.Beal.Leaf.α K inst q
              (@OAI.NumberTheory.Beal.Packet.leaf K inst q
                (Prod.{0, 0} A
                  (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K inst inst_1 s)))
                (@OAI.NumberTheory.Beal.Calibration.State.P K inst inst_1 s q A S) a)) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `cost._proof_2` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 :
    ∀ {K : Type} [inst : Field.{0} K] [inst_1 : @NumberField.{0} K inst]
      {s : @OAI.NumberTheory.Beal.Spectral.Input K inst inst_1} {q : Nat} {A : Type} [Fintype.{0} A]
      (S : @OAI.NumberTheory.Beal.Calibration.State K inst inst_1 s q A),
      Finite.{1}
        ((a :
            Prod.{0, 0} A
              (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K inst inst_1 s))) →
          Bool →
            @OAI.NumberTheory.Beal.Leaf.α K inst q
              (@OAI.NumberTheory.Beal.Packet.leaf K inst q
                (Prod.{0, 0} A
                  (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K inst inst_1 s)))
                (@OAI.NumberTheory.Beal.Calibration.State.P K inst inst_1 s q A S) a)) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `cost._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 :
    ∀ {K : Type} [inst : Field.{0} K] [inst_1 : @NumberField.{0} K inst]
      {s : @OAI.NumberTheory.Beal.Spectral.Input K inst inst_1} {A : Type} [Fintype.{0} A],
      Finite.{1}
        (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K inst inst_1 s))) := by
  intros; first | exact inferInstance | exact le_rfl

end State

end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_MoveBounds
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open Matrix NumberField Real
open Spectral OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

open Filter Module

variable (s : Input K) (U t : ℝ) (v : FinPlace K) (T : Trans s)

namespace Act

lemma neg_h (i : Letter s.m) :
    (Act.neg s U t T).h i = -(Act.pure s U t).h i := by
  rcases i with ((i|i)|i)
  · rfl
  · rfl
  · exact (neg_zero).symm

lemma pure_h_mem {t U : ℝ} (ht : 0 ≤ t) (htu : t ≤ U) (i : Letter s.m) :
    (Act.pure s U t).h i ∈ Set.Icc 0 U := by
  rcases i with ((i|i)|i)
  · exact ⟨ht.trans htu, le_rfl⟩
  · exact ⟨ht, htu⟩
  · exact ⟨le_rfl, ht.trans htu⟩

end Act

end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_Polar
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open Matrix NumberField Real
open Spectral OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]
open WindowPrice

-- q852 port: named copy of Lean's auxiliary `resNet._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 :
    ∀ {K : Type} [inst : Field.{0} K] [inst_1 : @NumberField.{0} K inst]
      {s : @OAI.NumberTheory.Beal.Spectral.Input K inst inst_1} {A : Type} [Fintype.{0} A],
      Finite.{1}
        (Prod.{0, 0} A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K inst inst_1 s))) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `Polar._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Calibration.Polar.q852aux_1 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

end OAI.NumberTheory.Beal.Calibration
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
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadBounds
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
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

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

namespace Read

variable [Costs]

theorem ub_finset_sup {κ : Type*} {d : Finset κ} {R S : κ → Read L A} {e : κ → Asymptotic u}
    (h : ∀ j ∈ d, (R j).UB (S j) (e j)) :
    (d.sup R).UB (d.sup S) (d.sum e) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using ub_refl (⊥ : Read L A)
  | @insert j d hj ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hj]
    exact (h j (by simp)).sup (ih fun k hk => h k (by simp [hk]))

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadInterpolation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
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

theorem interp_finset_sup {κ : Type*} {d : Finset κ} {R₀ R₁ Rm : κ → Read L A}
    (h : ∀ j ∈ d, Interp t (R₀ j) (R₁ j) (Rm j)) :
    Interp t (d.sup R₀) (d.sup R₁) (d.sup Rm) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using interp_refl t (⊥ : Read L A)
  | @insert j d hj ih =>
    simp only [Finset.sup_insert]
    exact (h j (by simp)).sup (ih fun k hk => h k (by simp [hk]))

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

theorem res_pull (Q : Probe L I Y) (a : Plane) (f : ∀ i, X i →+ Y i) (h : J ≤ I) :
    (Q.pull a f).res J = (Q.res J).pull a f :=
  Internal.Probe.res_pull Q a f h

/-! ## Focus -/

theorem shift_focus (P : Probe L J X) (a b : Plane) (h : J ≤ I) :
    (P.focus I a).shift b = (P.shift b).focus I (a+b) :=
  Internal.Probe.shift_focus P a b h

/-! ## Masks -/

end Probe

/-! ## Reading order and logic -/

/-! ## Read bounds -/

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}

theorem UB.trans (h : R.UB S d) (k : S.UB T e) : R.UB T (d+e) :=
  Internal.Read.UB.trans h k

theorem UB.sup_right (h : R.UB S d) (T : Read L A) :
    (R ⊔ T).UB (S ⊔ T) d :=
  Internal.Read.UB.sup_right h T

theorem ub_finset_sup {κ : Type*} {d : Finset κ} {R S : κ → Read L A} {e : κ → Asymptotic u}
    (h : ∀ j ∈ d, (R j).UB (S j) (e j)) :
    (d.sup R).UB (d.sup S) (d.sum e) :=
  Internal.Read.ub_finset_sup h

/-! ## Basic costs -/

/-! ## Substitution -/

/-! ## Products, decoupling and fresh variables -/

end Read

/-! ## Reading comparison by defect -/

/-! ## Joint convexity -/

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R₀ R₁ Rm S₀ S₁ Sm : Read L A} {t : ℝ}

theorem Interp.mono (h : Interp t R₀ R₁ Rm)
    (h₀ : R₀ ≤ S₀) (h₁ : R₁ ≤ S₁) (hm : Sm ≤ Rm) :
    Interp t S₀ S₁ Sm :=
  Internal.Read.Interp.mono h h₀ h₁ hm

theorem interp_finset_sup {κ : Type*} {d : Finset κ} {R₀ R₁ Rm : κ → Read L A}
    (h : ∀ j ∈ d, Interp t (R₀ j) (R₁ j) (Rm j)) :
    Interp t (d.sup R₀) (d.sup R₁) (d.sup Rm) :=
  Internal.Read.interp_finset_sup h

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
-- module Solutions.OAIQ852BL.Beal_SectorTap_Basic
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero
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

theorem HasTapMod.dvd (hx : W.HasTapMod c d m x) (h : n ∣ m) :
    W.HasTapMod c d n x where
  typed := hx.typed
  floor := hx.floor
  send φ hφ := hx.send φ <| by
    obtain ⟨k, rfl⟩ := h
    intro i z
    rw [mul_smul, hφ]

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

/-- Exact sector taps allow division by any nonzero scalar.
To recover a finite image, choose an auxiliary quotient in which the scaled
residue distinguishes that image. -/
theorem HasTapMod.of_mul [NumberField K] {a : 𝓞 K}
    (hx : W.HasTapMod c d 0 (fun i w => a * x i w)) (ha : a ≠ 0) :
    W.HasTapMod c d 0 x where
  typed := hx.typed.of_factors <| .of_forall fun _ _ _ => mul_left_cancel₀ ha
  floor := hx.floor.of_factors <| .of_forall fun _ _ _ => mul_left_cancel₀ ha
  send {G} _ _ φ _ := by
    let p (i : ι) := Ideal.span {a * Nat.card (G i)}
    have (i : ι) : Finite (𝓞 K ⧸ p i) :=
      Ideal.finiteQuotientOfFreeOfNeBot _ (by simp [p, ha, Nat.card_pos.ne'])
    let q (i : ι) := (Ideal.Quotient.mk (p i)).toAddMonoidHom
    refine has_mask_of_ker_le c.le
      (fun i => (q i).comp (AddMonoidHom.mulLeft a)) φ ?_ (hx.send_exact q)
    intro i z hz
    have : a * Nat.card (G i) ∣ a * z :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    obtain ⟨t, rfl⟩ := (mul_dvd_mul_iff_left ha).mp this
    rw [← nsmul_eq_mul, map_nsmul, card_nsmul_eq_zero']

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
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ResidueBound
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.down_modO _root_.OAI.NumberTheory.Beal.Jets.reduce_modO _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus

open Probe Cone Real NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}

section

variable {X Y : ι → Type}
  [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
  {I J : Sector} {W : World L}
  {p a : Plane}

/-- Pulling with a sector-local floor: sufficiency (when the
corresponding exterior floor is supplied everywhere). -/
lemma World.has_focus_pull_of (h : J ≤ I) (f : ∀ i, X i →+ Y i)
    {Q : Probe L J Y} {x : W.Val X}
    (hf : W.Has (tap p : Probe L I X) x)
    (hx : W.Has (mask J p a : Probe L I X) x)
    (hy : W.Has (Q.focus I p) (fun i w => f i (x i w))) :
    W.Has ((Q.pull a f).focus I p) x := by
  refine (World.has_sup.mpr ⟨hx, (World.has_pull (f := f)).mpr ⟨hf, hy⟩⟩).mono ?_
  rw [focus_le_iff h (le_sup_of_le_right (tap_le_pull _ _ _)), res_sup _ _ h,
      res_mask _ _ h, res_pull _ _ _ h, res_focus _ _ h]
  refine Probe.le_iff.mpr ?_
  intro W z hz
  obtain ⟨h₁, h₂⟩ := World.has_sup.mp hz
  exact World.has_pull.mpr ⟨h₁, (World.has_pull.mp h₂).2⟩

variable {b : Plane}
  {Z : ι → Type} [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)] {A : ∀ i, Env (Z i)}
  {g : ∀ i, Z i → X i}

open Filter

/-- Upgrade ambient-sector floor to a ceiling. If an auxiliary
quotient of the signal is already read by a probe `Q` in the interval,
then the cost is reduced by the capacity of `Q`. -/
lemma Probe.mask_upgrade (h : J ≤ I) (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (hab : ∀ r ∈ J, temp r a ≤ temp r b)
    (f : ∀ i, X i →+ Y i) (hf : ∀ᶠ i in u, Function.Surjective (f i))
    {Q : Probe L J Y} (h₀ : tap a ≤ Q) (h₁ : Q ≤ tap b) :
    ((mask (I := I) J 0 b).read g : Read L A).UB
      ((mask (I := I) J 0 a).read g ⊔
       (Q.focus I 0).read (fun i z => f i (g i z)))
      ((tap b : Probe L J X).cap a - Q.cap a) := by
  have hle : Q.pull a f ≤ tap b := by
    apply (pull_mono _ h₁).trans
    exact sup_le_iff.mp (by rw [← pull_raise _ _ hab, pull_tap]) |>.1
  have hu := read_ub hg (mask J 0 b) ((Q.pull a f).focus I 0)
  rw [← cap_pull_of_surjective f Q h₀ hf, cap, cap, sub_sub_sub_cancel_right]
  rw [mask, defect_focus _ _ _ h, defect_of_ge hle] at hu
  refine hu.mono le_rfl (Read.le_iff.mpr fun W z => ?_)
  rw [World.sees_sup, World.sees_read hg, World.sees_read hg,
    World.sees_read (by exact hg.mono fun i hi => hi.post _)]
  rintro ⟨⟨ha, hx⟩, -, hy⟩
  exact ⟨ha, World.has_focus_pull_of h f
    (World.has_tap.mpr ⟨hx.typed, ha.zero.map _⟩) hx hy⟩

end

variable {K : Type} [Field K] [NumberField K]
  {c : Cut} {Z : Type} [Finite Z] [Nonempty Z] {A : Env Z}
  {g : Z → 𝓞 K} {a b : ℝ} {M m : ℕ}

open Module

lemma Probe.cap_modO (I : Sector) (M : ℕ) [NeZero M] (a b : ℝ) :
    (Probe.tap (up b) : Probe L I (fun _ => ModO K M)).cap (up a) =
      Asymptotic.const u (I.mass * (b - a) * (finrank ℚ K * log M)) := by
  rw [cap, len_tap, len_tap, Asymptotic.mk_const, Asymptotic.mk_const, ← map_sub,
      ModO.card, Nat.cast_pow, Real.log_pow, I.dot_up, I.dot_up]
  congr 1
  ring

open Read (tapMod) in
/-- Cost to upgrade residue height, given auxiliary quotient precision. -/
lemma Read.tapMod_upgrade_probe (hg : A.Typed c.I g) (hab : a ≤ b)
    (hM : M ≠ 0) (hm : m ∣ M) [NeZero m]
    {Q : Probe L c.J (fun _ => ModO K m)}
    (h₀ : Probe.tap (up a) ≤ Q) (h₁ : Q ≤ Probe.tap (up b)) :
    (tapMod c b M g : Read L (fun _ => A)).UB
      (tapMod c a M g ⊔ (Q.focus c.I 0).read (fun _ z => modO m (g z)))
      (Asymptotic.const u (c.J.mass * (b - a) * (finrank ℚ K * log M)) - Q.cap (up a)) := by
  let : NeZero M := ⟨hM⟩
  have hk (y : ModO K m) : M • y = 0 := by
    obtain ⟨k, ek⟩ := hm
    rw [ek, mul_smul, ModO.smul_self]
  let f := ModO.liftAdd (modO m).toAddMonoidHom hk
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := modO_surjective y
    exact ⟨modO M x, ModO.liftAdd_modO ..⟩
  rw [Read.tapMod_ne_zero, Read.tapMod_ne_zero]
  simpa only [cap_modO, f, Function.comp_apply, ModO.liftAdd_modO] using!
    (mask_upgrade (A := fun _ => A) c.le
      (.of_forall fun _ => hg.post (modO M)) (by simp [hab])
      (fun _ => f) (.of_forall fun _ => hs) h₀ h₁)

namespace Read

/-- Cost of raising residue height when a coarser precision is supplied. -/
lemma tapMod_upgrade (hg : A.Typed c.I g) (hab : a ≤ b) (hM : M ≠ 0) (hm : m ∣ M) :
    (tapMod c b M g : Read L (fun _ => A)).UB
      (tapMod c a M g ⊔ tapMod c b m g)
      (Asymptotic.const u (c.J.mass * (b - a) * (finrank ℚ K * (log M - log m)))) := by
  let : NeZero m := ⟨ne_zero_of_dvd_ne_zero hM hm⟩
  rw [mul_sub _ (log M), mul_sub, map_sub, tapMod_ne_zero c b m, ← cap_modO c.J m]
  exact tapMod_upgrade_probe hg hab hM hm (Probe.tap_mono (by simp [hab])) le_rfl

/-- Cost of raising residue height. -/
lemma tapMod_grow (hg : A.Typed c.I g) (hab : a ≤ b) (hM : M ≠ 0) :
    (tapMod c b M g : Read L (fun _ => A)).UB
      (tapMod c a M g)
      (Asymptotic.const u (c.J.mass * (b - a) * (finrank ℚ K * log M))) := by
  let : NeZero M := ⟨hM⟩
  have h := tapMod_upgrade_probe (L := L) hg hab hM dvd_rfl le_rfl
    (Probe.tap_mono (by simp [hab]))
  rw [cap_modO, sub_self, mul_zero, zero_mul, map_zero, sub_zero,
      ← mask, ← tapMod_ne_zero, sup_idem] at h
  exact h

end Read

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_TapMatrix
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.World

open NumberField Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {K : Type} [Field K] {c : Cut} {d : ℝ} {m : ℕ}

/-- Multiplication scaling the modulus too. -/
lemma HasTapMod.natCast_mul {x : W.Val (fun _ => 𝓞 K)}
    (h : W.HasTapMod c d m x) (n : ℕ) :
    W.HasTapMod c d (m * n) (fun i w => (n : 𝓞 K) * x i w) where
  typed := h.typed.map _
  floor := h.floor.map _
  send φ hφ := h.send (fun i => (φ i).comp (AddMonoidHom.mulLeft n)) (by
    intro i z
    change φ i ((n : 𝓞 K) * _) = 0
    rw [← nsmul_eq_mul, ← mul_smul, mul_comm n, hφ])

variable {A B : Type} [Fintype B] {x : W.Val (fun _ => B → 𝓞 K)}

lemma hasTapMod_mulVec (M : Matrix A B (𝓞 K))
    (h : ∀ j, W.HasTapMod c d m (fun i w => x i w j)) (k : A) :
    W.HasTapMod c d m (fun i w => (M *ᵥ x i w) k) := by
  unfold mulVec dotProduct
  exact hasTapMod_pointwise_sum fun j _ => (h j).mul_left _

lemma hasTapMod_mulVec_iff [DecidableEq B] {M : Matrix B B (𝓞 K)} (hM : IsUnit M) :
    (∀ j, W.HasTapMod c d m (fun i w => (M *ᵥ x i w) j)) ↔
      ∀ j, W.HasTapMod c d m (fun i w => x i w j) := by
  refine ⟨?_, hasTapMod_mulVec M⟩
  obtain ⟨M, rfl⟩ := hM
  intro h
  simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using hasTapMod_mulVec (A := B) ↑M⁻¹ h

end OAI.NumberTheory.Beal.ProbeCalculus.World
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_Interpolation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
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
-- module Solutions.OAIQ852BL.Beal_Calibration_PolarRow
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.PolarAux
open ProbeCalculus Cone Spectral
open Matrix NumberField Real Module

variable {K : Type} [Field K] [NumberField K] {s : Input K}
  {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X : Type} {A : Env X}

namespace Row

variable (r : Row s A)

lemma trans_eq (x : X) (i : Fin 2) :
    r.ans r.bwd x (.inl (.inr i)) =
      r.T.N * r.ans r.fwd x (.inl (.inr i)) +
        ∑ j, r.T.A i j * r.ans r.fwd x (.inl (.inl j)) := by
  simp only [ans, bwd, fwd, Act.pure, Act.neg, Act.xOnly,
    fromBlocks_mulVec, zero_mulVec, add_zero, Sum.elim_inl]
  simp only [mulVec, r.T.row, add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]

lemma z_eq (x : X) (i : Coord s.m) :
    r.ans r.fwd x (.inr i) = r.ans r.bwd x (.inr i) := by
  simp only [ans, bwd, fwd, Act.pure, Act.neg, Act.xOnly,
    fromBlocks_mulVec, Sum.elim_inr]

lemma fwd_unit : IsUnit r.fwd.mat := Act.pure_unit ..
lemma bwd_unit : IsUnit r.bwd.mat := Act.neg_unit ..

lemma typed_ans (a : Act K s.m) (i : Letter s.m) :
    A.Typed r.c.I (fun x => r.ans a x i) :=
  r.typed.post (fun v => (a.mat *ᵥ v) i)

lemma typed_hybrid (i : Letter s.m) :
    A.Typed r.c.I (fun x => r.hybrid x i) := by
  rcases i with ((i | i) | i) <;> exact r.typed_ans _ _

lemma mult_dvd (i : Letter s.m) : r.mult i ∣ r.T.N := by
  rcases i with ((i | i) | i) <;> simp [mult]

lemma bwd_h (i : Letter s.m) : r.bwd.h i = -r.fwd.h i := Act.neg_h ..

lemma fwd_h (i : Letter s.m) : r.fwd.h i ∈ Set.Icc 0 r.U :=
  Act.pure_h_mem _ r.ht r.hU _

section

open World

variable {W : World L} {x : W.Val (fun _ => X)}

/-- The key transverse residue/tap supply. -/
lemma has_trans (i : Fin 2) {t : ℝ} {m : ℕ}
    (hy : W.HasTapMod r.c t m
      (fun k w => r.ans r.fwd (x k w) (.inl (.inr i))))
    (hc : ∀ j, W.HasTapMod r.c t 0
      (fun k w => r.ans r.fwd (x k w) (.inl (.inl j)))) :
    W.HasTapMod r.c t (m * r.T.N) (fun k w => r.ans r.bwd (x k w) (.inl (.inr i))) := by
  simp only [r.trans_eq]
  exact (hy.natCast_mul _).add
    (hasTapMod_pointwise_sum fun j _ => ((hc j).dvd (dvd_zero _)).mul_left _)

lemma basis_change {a : Act K s.m} (ha : IsUnit a.mat) {t : ℝ} {m : ℕ}
    (h : ∀ i, W.HasTapMod r.c t m (fun k w => r.ans a (x k w) i))
    (b : Act K s.m) (i : Letter s.m) :
    W.HasTapMod r.c t m (fun k w => r.ans b (x k w) i) :=
  hasTapMod_mulVec b.mat ((hasTapMod_mulVec_iff ha).mp h) i

/-- Hybrid recoverability at any exact depth. -/
lemma recover {t : ℝ}
    (h : ∀ i, W.HasTapMod r.c t 0 (fun k w => r.hybrid (x k w) i))
    (a : Act K s.m) (i : Letter s.m) :
    W.HasTapMod r.c t 0 (fun k w => r.ans a (x k w) i) := by
  refine r.basis_change r.fwd_unit ?_ a i
  rintro ((j | j) | j)
  · exact h (.inl (.inl j))
  · have hj := h (.inl (.inr j))
    simp only [hybrid, r.trans_eq] at hj
    apply HasTapMod.of_mul (a := (r.T.N : 𝓞 K)) _ (by exact_mod_cast r.T.pos.ne')
    have hc := hasTapMod_pointwise_sum (s := Finset.univ)
      (fun k _ => (h (.inl (.inl k))).mul_left (r.T.A j k))
    simp only [hybrid] at hc
    refine (hj.sub_q852 hc).congr (.of_forall fun _ => funext fun _ => ?_)
    exact add_sub_cancel_right ..
  · exact h (.inr j)

end

variable [Finite X] [Nonempty X]
open World

variable [Fact (¬ CountableInterFilter u.toFilter)] {W : World L} {x : W.Val (fun _ => X)}

lemma sees_bundle (ha : W.Assigns (fun _ => A) x) {i : Letter s.m} {d y z : ℝ} :
    W.Sees (r.bundle i d y z) x ↔
      W.HasTapMod r.c d 0 (fun k w => r.hybrid (x k w) i) ∧
      W.HasTapMod r.c y r.m (fun k w => r.ans r.bwd (x k w) i) ∧
      W.HasTapMod r.c z (r.m * r.mult i) (fun k w => r.ans r.bwd (x k w) i) := by
  simp only [bundle, sees_sup, sees_tapMod (r.typed_hybrid _), sees_tapMod (r.typed_ans _ _),
    ha, true_and, and_assoc]

lemma sees_taps (ha : W.Assigns (fun _ => A) x)
    {a : Act K s.m} {t : Letter s.m → ℝ} {m : ℕ} :
    W.Sees (r.taps a t m) x ↔
      ∀ i, W.HasTapMod r.c (t i) m (fun k w => r.ans a (x k w) i) := by
  simp [taps, sees_finset_sup_q852, sees_tapMod (r.typed_ans _ _), ha]

lemma bundle_fwd (i : Letter s.m) :
    r.bundle (L := L) i (r.d + r.fwd.h i) r.H (r.d + r.U) ≤ r.endpt r.fwd r.m := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have ha := hx.assigns
  rw [endpt, path, sees_sup, r.sees_taps ha, r.sees_taps ha] at hx
  obtain ⟨hp, hm⟩ := hx
  have hz := r.basis_change r.fwd_unit hm r.bwd i
  rw [r.sees_bundle ha]
  have hc (j) : W.HasTapMod r.c (r.d + r.U) 0
      (fun k w => r.ans r.fwd (x k w) (.inl (.inl j))) :=
    hp (.inl (.inl j))
  refine ⟨?_, hz, ?_⟩
  · rcases i with ((i | i) | i)
    · exact hp _
    · have hi := r.has_trans i (hp _) (fun j => (hc j).mono (add_le_add le_rfl r.hU))
      rw [zero_mul] at hi
      exact hi
    · exact hp _
  · rcases i with ((i | i) | i)
    · simpa [mult] using hz.mono r.hH
    · exact r.has_trans i ((hm _).mono r.hH) hc
    · simpa [mult] using hz.mono r.hH

lemma bundle_bwd (i : Letter s.m) :
    r.bundle (L := L) i (r.d + r.bwd.h i) (r.d + r.bwd.h i) (r.d + r.bwd.h i) ≤ r.path r.bwd := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have ha := hx.assigns
  rw [path, r.sees_taps ha] at hx
  rw [r.sees_bundle ha]
  refine ⟨?_, (hx _).dvd (dvd_zero _), (hx _).dvd (dvd_zero _)⟩
  rcases i with ((i | i) | i)
  · refine r.basis_change r.bwd_unit ?_ r.fwd (.inl (.inl i))
    intro j
    apply (hx j).mono
    rw [r.bwd_h, r.bwd_h]
    exact add_le_add le_rfl (neg_le_neg (r.fwd_h j).2)
  · exact hx _
  · simp only [hybrid, r.z_eq]
    exact hx _

lemma interp_mid :
    Read.Interp (1 / 2) (r.endpt r.fwd r.m) (r.path r.bwd) (r.mid (L := L)) := by
  refine (Read.interp_finset_sup ?_).mono
    (Finset.sup_le fun i _ => r.bundle_fwd i)
    (Finset.sup_le fun i _ => r.bundle_bwd i) le_rfl
  intro i _
  exact ((Read.interp_tapMod (r.typed_hybrid _) (by rw [r.bwd_h]; ring)).sup
    (Read.interp_tapMod (r.typed_ans _ _) (by rw [r.bwd_h, hi]; ring))).sup
    (Read.interp_tapMod (r.typed_ans _ _) (by rw [r.bwd_h, lo]; ring))

omit [Fact (¬ CountableInterFilter u.toFilter)] in
lemma bundle_le_mid (i : Letter s.m) :
    r.bundle i r.d (r.hi i) (r.lo i) ≤ r.mid (L := L) :=
  Finset.le_sup (f := fun i => r.bundle i r.d (r.hi i) (r.lo i)) (Finset.mem_univ i)

lemma base_le_mid (a : Act K s.m) (m : ℕ) (i : Letter s.m) :
    Read.tapMod r.c r.d m (fun x => r.ans a x i) ≤ r.mid (L := L) := by
  refine Read.le_iff.mpr fun W x hx => World.sees_tapMod_of (r.typed_ans _ _) hx.assigns ?_
  refine (r.recover ?_ a i).dvd (dvd_zero _)
  intro j
  exact ((r.sees_bundle hx.assigns).mp (hx.mono (r.bundle_le_mid j))).1

lemma ub_letter (i : Letter s.m) :
    (Read.tapMod r.c r.H r.M (fun x => r.ans r.bwd x i)).UB
      (r.mid (L := L)) (Asymptotic.const u (r.testPrice i)) := by
  obtain ⟨hl, hu⟩ := r.fwd_h i
  have hH := r.hH
  have hlo : r.d ≤ r.lo i := by rw [lo]; linarith
  have hmid : r.lo i ≤ r.hi i := by rw [lo, hi]; linarith
  have hhi : r.hi i ≤ r.H := by rw [hi]; linarith
  have hd : r.m * r.mult i ∣ r.M := (mul_dvd_mul_left _ (r.mult_dvd i)).trans r.hm
  have hd' : r.m ∣ r.M := (dvd_mul_right ..).trans hd
  have t := r.typed_ans r.bwd i
  -- Raise from the recovered baseline in three intervals, using
  -- precision m*mult, m, and finally no side precision.
  have raise₁ := Read.tapMod_upgrade (L := L) t hlo r.hM hd
  have raise₂ := Read.tapMod_upgrade (L := L) t hmid r.hM hd'
  have raise₃ := Read.tapMod_grow (L := L) t hhi r.hM
  have raise := raise₃.trans (raise₂.trans (raise₁.sup_right _))
  refine (raise.mono le_rfl ?_).weaken ?_
  · have hmid := r.bundle_le_mid (L := L) i
    rw [bundle, sup_le_iff, sup_le_iff] at hmid
    exact sup_le (sup_le (r.base_le_mid _ _ _) hmid.2) hmid.1.2
  have hn : (r.m : ℝ) * r.mult i ≠ 0 := by exact_mod_cast ne_zero_of_dvd_ne_zero r.hM hd
  rw [← map_add, ← map_add, Asymptotic.const_le,
    Nat.cast_mul, Real.log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  apply le_of_eq
  unfold lo hi testPrice
  ring

lemma ub_mid :
    (r.endpt .idle r.M).UB (r.mid (L := L)) (Asymptotic.const u (∑ i, r.testPrice i)) := by
  have hu : (r.taps r.bwd (fun _ => r.H) r.M).UB
      (r.mid (L := L)) (Asymptotic.const u (∑ i, r.testPrice i)) := by
    rw [map_sum]
    exact (Read.ub_finset_sup fun i _ => r.ub_letter i).mono le_rfl
      (Finset.sup_le fun _ _ => le_rfl)
  refine (hu.sup_left_q852 (r.path .idle)).mono (sup_le_sup le_rfl ?_) (sup_le ?_ le_rfl)
  · refine Read.le_iff.mpr fun W x hx => ?_
    have ha := hx.assigns
    rw [r.sees_taps ha] at hx ⊢
    exact r.basis_change r.bwd_unit hx _
  · unfold path taps
    refine Finset.sup_le fun i _ => ?_
    simp only [Act.idle, add_zero]
    exact r.base_le_mid _ _ _

omit [Finite X] [Nonempty X] in
lemma sum_testPrice :
    ∑ i, r.testPrice i =
      r.price .idle r.M -
        (r.price r.fwd r.m +
          r.c.J.mass * ((r.U - r.t) * 2 * finrank ℚ K * log r.T.N)) / 2 := by
  simp only [testPrice, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    price, Act.idle, add_zero]
  congr 3
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [mult, fwd, Act.pure, Act.xOnly, pureH]
  ring

/-- Row form of the polar estimate, with an interpolation witness to
permit summing over the rows. -/
theorem polar :
    ∃ S : Read L (fun _ => A),
      Read.Interp (1 / 2) (r.endpt r.fwd r.m) (r.path r.bwd) S ∧
      (r.endpt .idle r.M).UB S
        (Asymptotic.const u (r.price .idle r.M -
          (r.price r.fwd r.m + r.c.J.mass * ((r.U - r.t) * 2 * finrank ℚ K * log r.T.N)) / 2)) := by
  rw [← r.sum_testPrice]
  exact ⟨_, r.interp_mid, r.ub_mid⟩

end Row
end OAI.NumberTheory.Beal.Calibration.PolarAux
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_StateBounds
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.State
open WindowPrice Spectral
open Real NumberField
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type}
variable [Fintype A] (S : State s q A)

/-- Change normalization. -/
theorem sum_eq_denom (f : A → ℝ) :
    (∑ x, S.P.angle.ω * q * f x) = S.denom * 𝔼 x, f x := by
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect, ← mul_assoc]
  rfl

end OAI.NumberTheory.Beal.Calibration.State
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_Primed
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.Family.packet_leaf _root_.OAI.NumberTheory.Beal.Width.Family.packet_stage _root_.OAI.NumberTheory.Beal.Width.widen_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration

open WindowPrice Spectral Matrix NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

namespace State

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

theorem row_eq_resp (a : Act K s.m) (j : A × Fin q) (x : S.P.Assign) (i : Letter s.m) :
    S.P.row ((S.B ⊗ₖ a.mat) (j.1,i)) j.2 x = S.resp a j x i := by
  rw [Packet.row, Fintype.sum_prod_type_right]
  simp only [kroneckerMap_apply, resp, mulVec, dotProduct, primed, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x' _ => by
    rw [mul_comm (S.B _ _), mul_assoc]

theorem packet_taps_eq (a : Act K s.m) (h : A × Letter s.m → ℝ) (m : ℕ) :
    S.P.taps (S.B ⊗ₖ a.mat) h m =
      ∑ j : A × Fin q, ∑ i, S.ask (fun x => S.resp a j x i) (h (j.1,i)) m := by
  rw [Packet.taps, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold Packet.tap
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [← S.row_eq_resp]
  rfl

theorem taps_eq (a : Act K s.m) :
    S.taps a = ∑ j : A × Fin q, ∑ i, S.ask (fun x => S.resp a j x i) (S.d j.1 + a.h i) :=
  S.packet_taps_eq ..

theorem reserve_eq (a : Act K s.m) (m : ℕ) (H : ℝ) :
    S.reserve a m H = ∑ j : A × Fin q, ∑ i, S.ask (fun x => S.resp a j x i) H m :=
  S.packet_taps_eq ..

/-- Convert from system-normalized price. -/
theorem sum_j_denom (f : A → ℝ) :
    (∑ j : A × Fin q, S.P.angle.ω * f j.1) = S.denom * 𝔼 x, f x := by
  rw [← S.sum_eq_denom, Fintype.sum_prod_type]
  simp [mul_assoc, mul_left_comm S.P.angle.ω]

theorem sum_j_const [Nonempty A] (c : ℝ) :
    (∑ _ : A × Fin q, S.P.angle.ω * c) = S.denom * c := by
  simpa only [Finset.expect_const Finset.univ_nonempty] using S.sum_j_denom (fun _ => c)

theorem denom_mul_resCost (a : Act K s.m) (m : ℕ) (H : ℝ) :
    S.denom * S.resCost a m H =
      ∑ j : A × Fin q, ∑ i,
        S.P.angle.ω * ((H - (S.d j.1 + a.h i)) * (Module.finrank ℚ K * Real.log m)) := by
  rw [resCost, ← sum_j_denom]
  simp only [Finset.mul_sum]

end State
end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_PolarProof
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open ProbeCalculus Cone WindowPrice Spectral PolarAux
open Real Module OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}

/-- Aggregating interpolations with upgrade allowances. -/
lemma aggregate {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {J : Type} [Fintype J] {P Q R : J → Read L (fun _ => A)} {f : J → ℝ}
    (h : ∀ j, ∃ S, Read.Interp (1 / 2) (P j) (Q j) S ∧
      (R j).UB S (Asymptotic.const u (f j)))
    (B : Read L (fun _ => A)) :
    (B ⊔ Finset.univ.sup R).cost ≤
      (1 / 2 : ℝ) • (B ⊔ Finset.univ.sup P).cost +
      (1 / 2 : ℝ) • (B ⊔ Finset.univ.sup Q).cost +
      Asymptotic.const u (∑ j, f j) := by
  choose S hI hU using h
  rw [map_sum]
  refine ((Read.ub_finset_sup fun j _ => hU j).sup_left_q852 B).cost.trans ?_
  apply add_le_add _ le_rfl
  have hm := ((Read.interp_refl _ B).sup (Read.interp_finset_sup (d := Finset.univ)
    fun j _ => hI j)).cost (by constructor <;> norm_num)
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hm

/-- Renormalizing the aggregate inequality. -/
lemma normalize {x y z p q d b : ℝ} (hd : 0 < d)
    (h : x ≤ (1 / 2) * y + (1 / 2) * z + (d * p - (d * q + d * b) / 2)) :
    2 * (x / d - p) + b ≤ (y / d - q) + z / d := by
  field_simp
  linarith

lemma polar_lab (s : Input K) (L : ScaledModel v κ) [L.WindowLaws] :
    Polar s L.testPrice := by
  intro q hq A _ _ S U t T m M H ht hU hH hM hm
  let r (j : A × Fin q) : Row s S.P.env := {
    c := S.P.angle.cut
    sig := S.primed j
    typed := S.P.typed _
    d := S.d j.1
    U, t, T, m, M, H, ht, hU, hM, hm
    hH := hH j.1
  }
  have path (a) : (S.taps a).read L = Finset.univ.sup fun j => (r j).path a := by
    simp only [S.taps_eq, Test.read_sum, State.ask, Test.read_tap]
    rfl
  have endpt (a) (n) : (S.oldMarks + S.taps a + S.reserve a n H).read L =
      S.oldMarks.read L ⊔ Finset.univ.sup fun j => (r j).endpt a n := by
    simp only [Test.read_add, path, S.reserve_eq, Test.read_sum, State.ask, Test.read_tap]
    rw [sup_assoc, ← Finset.sup_sup]
    rfl
  have price (a) (n) : S.denom * S.resCost a n H = ∑ j, (r j).price a n := by
    simp only [S.denom_mul_resCost, Row.price, r, Angle.cut_J, Angle.mass_mid]
  unfold State.resNet State.cost
  refine normalize (S.denom_pos_q852 (NeZero.pos _)) ?_
  rw [price, price, ← S.sum_j_const, ← Finset.sum_add_distrib, Finset.sum_div,
    ← Finset.sum_sub_distrib, ← S.P.angle.mass_mid]
  apply (Asymptotic.const_le (u := L.U)).mp
  rw [map_add, map_add, Asymptotic.const_mul, Asymptotic.const_mul,
    L.const_testPrice, L.const_testPrice, L.const_testPrice, endpt, endpt, Test.read_add, path]
  exact aggregate (fun j => (r j).polar) _

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem polar_q852_oai [Profiles] (s : Input K) (P : System K) :
    Polar s P.C := by
  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (fun {q : Nat} [hq : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) q] {A : Type} [inst : Fintype A] [inst_1 : Nonempty A] (S : @OAI.NumberTheory.Beal.Calibration.State K ec_h0 ec_h1 s q A) (U t : Real) (T : @OAI.NumberTheory.Beal.Calibration.Trans K ec_h0 ec_h1 s) (m M : Nat) (H : Real) (ht : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) t) (hU : @LE.le Real Real.instLE t U) (hH : ∀ (x : A), @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OAI.NumberTheory.Beal.Calibration.State.d K ec_h0 ec_h1 s q A S x) U) H) (hM : @Ne Nat M (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (hm : @Dvd.dvd Nat Nat.instDvd (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) m (@OAI.NumberTheory.Beal.Calibration.Trans.N K ec_h0 ec_h1 s T)) M) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.transferLE K ec_h0 (@OAI.NumberTheory.Beal.WindowPrice.System.C K ec_h0 ec_h1 P) (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P)
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) (@OAI.NumberTheory.Beal.WindowPrice.System.C_transfer_q852 K ec_h0 ec_h1 P) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Calibration.Polar.q852aux_1)) (@OAI.NumberTheory.Beal.Calibration.State.resNet K ec_h0 ec_h1 s q A inst S oracle (@OAI.NumberTheory.Beal.Calibration.Act.idle K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) M H)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) U t) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Calibration.Polar.q852aux_1))) (@Nat.cast Real Real.instNatCast (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1)))))) (Real.log (@Nat.cast Real Real.instNatCast
    (@OAI.NumberTheory.Beal.Calibration.Trans.N K ec_h0 ec_h1 s T))))) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OAI.NumberTheory.Beal.Calibration.State.resNet K ec_h0 ec_h1 s q A inst S oracle (@OAI.NumberTheory.Beal.Calibration.Act.pure K ec_h0 ec_h1 s U t) m H) (@OAI.NumberTheory.Beal.Calibration.State.cost K ec_h0 ec_h1 s q A inst S oracle (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)
    (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))
    (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) Real))) (@OAI.NumberTheory.Beal.Calibration.State.oldMarks K ec_h0 ec_h1 s q A S inst) (@OAI.NumberTheory.Beal.Calibration.State.taps K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.neg K ec_h0 ec_h1 s U t T))))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.add K ec_h0 (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Calibration.Polar.q852aux_1)) (@OAI.NumberTheory.Beal.Calibration.State.resNet K ec_h0 ec_h1 s q A inst S b (@OAI.NumberTheory.Beal.Calibration.Act.idle K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) M H)) (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) U t) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Calibration.Polar.q852aux_1))) (@Nat.cast Real Real.instNatCast
    (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1)))))) (Real.log (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Beal.Calibration.Trans.N K ec_h0 ec_h1 s T)))) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Calibration.Polar.q852aux_1)) (@OAI.NumberTheory.Beal.Calibration.State.resNet K ec_h0 ec_h1 s q A inst S b (@OAI.NumberTheory.Beal.Calibration.Act.idle K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) M H)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.const_mul K ec_h0 (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Calibration.Polar.q852aux_1)) (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.Calibration.State.resNet K ec_h0 ec_h1 s q A inst S b (@OAI.NumberTheory.Beal.Calibration.Act.idle K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) M H) ((by (try delta OAI.NumberTheory.Beal.Calibration.State.resNet); exact (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.sub K ec_h0
    (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.Calibration.State.cost K ec_h0 ec_h1 s q A inst S b (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)))
    (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) Real)))
    (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A
    (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) Real))) (@OAI.NumberTheory.Beal.Calibration.State.oldMarks K ec_h0 ec_h1 s q A S inst)
    (@OAI.NumberTheory.Beal.Calibration.State.taps K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.idle K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)))) (@OAI.NumberTheory.Beal.Calibration.State.reserve K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.idle K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) M H))) (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.Calibration.State.resCost K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.idle K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) M H) ((by (try delta OAI.NumberTheory.Beal.Calibration.State.cost); exact (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.div_const K ec_h0 (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A inst S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)
    (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A inst)) (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))
    (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) Real)))
    (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A
    (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) Real))) (@OAI.NumberTheory.Beal.Calibration.State.oldMarks K ec_h0 ec_h1 s q A S inst)
    (@OAI.NumberTheory.Beal.Calibration.State.taps K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.idle K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)))) (@OAI.NumberTheory.Beal.Calibration.State.reserve K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.idle K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) M H))) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A inst S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A inst)) (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))
    (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0
    (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) Real))) (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter
    (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter
    (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) Real))) (@OAI.NumberTheory.Beal.Calibration.State.oldMarks K ec_h0 ec_h1 s q A S inst) (@OAI.NumberTheory.Beal.Calibration.State.taps K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.idle K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)))) (@OAI.NumberTheory.Beal.Calibration.State.reserve K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.idle K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) M H)))
    (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A inst S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A inst)) (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)))
    (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst)))
    (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) Real))) (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q
    (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0
    (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) Real))) (@OAI.NumberTheory.Beal.Calibration.State.oldMarks K ec_h0 ec_h1 s q A S inst) (@OAI.NumberTheory.Beal.Calibration.State.taps K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.idle K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)))) (@OAI.NumberTheory.Beal.Calibration.State.reserve K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.idle K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) M H)))) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S inst)))) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.Calibration.State.resCost K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.idle K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) M H) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.const K ec_h0 (@OAI.NumberTheory.Beal.Calibration.State.resCost K ec_h0 ec_h1 s q A S inst
    (@OAI.NumberTheory.Beal.Calibration.Act.idle K ec_h0 (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)) M H)))))))) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) U t) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Calibration.Polar.q852aux_1))) (@Nat.cast Real Real.instNatCast (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1)))))) (Real.log (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Beal.Calibration.Trans.N K ec_h0 ec_h1 s T)))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.const K ec_h0 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) U t) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real
    (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Calibration.Polar.q852aux_1))) (@Nat.cast Real Real.instNatCast (@Module.finrank Rat K Rat.semiring (@Semiring.toAddCommMonoid K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0)))) (@Algebra.toModule Rat K Rat.commSemiring (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K ec_h0))) (@DivisionRing.toRatAlgebra K (@Field.toDivisionRing K ec_h0) (@NumberField.to_charZero K ec_h0 ec_h1)))))) (Real.log (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Beal.Calibration.Trans.N K ec_h0 ec_h1 s T))))))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.add K ec_h0 (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.Calibration.State.resNet K ec_h0 ec_h1 s q A inst S b (@OAI.NumberTheory.Beal.Calibration.Act.pure K ec_h0 ec_h1 s U t) m H) (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.Calibration.State.cost K ec_h0 ec_h1 s q A inst S b (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)
    (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))
    (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) Real))) (@OAI.NumberTheory.Beal.Calibration.State.oldMarks K ec_h0 ec_h1 s q A S inst) (@OAI.NumberTheory.Beal.Calibration.State.taps K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.neg K ec_h0 ec_h1 s U t T)))) ((by (try delta OAI.NumberTheory.Beal.Calibration.State.resNet); exact (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.sub K ec_h0 (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.Calibration.State.cost K ec_h0 ec_h1 s q A inst S b (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q
    (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)
    (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) Real))) (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)))
    (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst)))
    (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) Real))) (@OAI.NumberTheory.Beal.Calibration.State.oldMarks K ec_h0 ec_h1 s q A S inst) (@OAI.NumberTheory.Beal.Calibration.State.taps K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.pure K ec_h0 ec_h1 s U t))) (@OAI.NumberTheory.Beal.Calibration.State.reserve K ec_h0 ec_h1 s q A S inst
    (@OAI.NumberTheory.Beal.Calibration.Act.pure K ec_h0 ec_h1 s U t) m H))) (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.Calibration.State.resCost K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.pure K ec_h0 ec_h1 s U t) m H) ((by (try delta OAI.NumberTheory.Beal.Calibration.State.cost); exact (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.div_const K ec_h0 (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A inst S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A inst)) (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))
    (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0
    (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) Real))) (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter
    (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter
    (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) Real))) (@OAI.NumberTheory.Beal.Calibration.State.oldMarks K ec_h0 ec_h1 s q A S inst) (@OAI.NumberTheory.Beal.Calibration.State.taps K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.pure K ec_h0 ec_h1 s U t))) (@OAI.NumberTheory.Beal.Calibration.State.reserve K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.pure K ec_h0 ec_h1 s U t) m H))) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b
    (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A inst S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A inst)) (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))
    (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@Multiset.instAdd
    (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) Real))) (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q
    (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0
    (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) Real))) (@OAI.NumberTheory.Beal.Calibration.State.oldMarks K ec_h0 ec_h1 s q A S inst) (@OAI.NumberTheory.Beal.Calibration.State.taps K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.pure K ec_h0 ec_h1 s U t))) (@OAI.NumberTheory.Beal.Calibration.State.reserve K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.pure K ec_h0 ec_h1 s U t) m H))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A inst S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)))
    (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A inst)) (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)))
    (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) Real)))
    (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A
    (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) Real))) (@OAI.NumberTheory.Beal.Calibration.State.oldMarks K ec_h0 ec_h1 s q A S inst)
    (@OAI.NumberTheory.Beal.Calibration.State.taps K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.pure K ec_h0 ec_h1 s U t))) (@OAI.NumberTheory.Beal.Calibration.State.reserve K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.pure K ec_h0 ec_h1 s U t) m H)))) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S inst)))) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.Calibration.State.resCost K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.pure K ec_h0 ec_h1 s U t) m H) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.const K ec_h0 (@OAI.NumberTheory.Beal.Calibration.State.resCost K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.pure K ec_h0 ec_h1 s U t) m H)))))) ((by (try delta OAI.NumberTheory.Beal.Calibration.State.cost); exact (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.div_const K ec_h0 (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A inst S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S)
    (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A inst)) (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0
    (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter
    (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) Real))) (@OAI.NumberTheory.Beal.Calibration.State.oldMarks K ec_h0 ec_h1 s q A S inst) (@OAI.NumberTheory.Beal.Calibration.State.taps K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.neg K ec_h0 ec_h1 s U t T)))) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A inst S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A inst)) (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s)))
    (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst)))
    (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@Multiset.instAdd (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) Real))) (@OAI.NumberTheory.Beal.Calibration.State.oldMarks K ec_h0 ec_h1 s q A S inst) (@OAI.NumberTheory.Beal.Calibration.State.taps K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.neg K ec_h0 ec_h1 s U t T)))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q
    (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_2 K ec_h0 ec_h1 s q A inst S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_3 K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.cost.q852aux_1 K ec_h0 ec_h1 s A inst)) (@HAdd.hAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S))
    (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@instHAdd (@OAI.NumberTheory.Beal.WindowPrice.Test K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) (@Multiset.instAdd
    (Prod (@OAI.NumberTheory.Beal.WindowPrice.Cmd K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q (Prod A (OAI.NumberTheory.Beal.Calibration.Letter (@OAI.NumberTheory.Beal.Spectral.Input.m K ec_h0 ec_h1 s))) (@OAI.NumberTheory.Beal.Calibration.State.P K ec_h0 ec_h1 s q A S) (@OAI.NumberTheory.Beal.Calibration.State.resNet.q852aux_1 K ec_h0 ec_h1 s A inst))) Real))) (@OAI.NumberTheory.Beal.Calibration.State.oldMarks K ec_h0 ec_h1 s q A S inst) (@OAI.NumberTheory.Beal.Calibration.State.taps K ec_h0 ec_h1 s q A S inst (@OAI.NumberTheory.Beal.Calibration.Act.neg K ec_h0 ec_h1 s U t T))))) (@OAI.NumberTheory.Beal.Calibration.State.denom K ec_h0 ec_h1 s q A S inst))))) fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) ↦ @OAI.NumberTheory.Beal.Calibration.polar_lab K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) s L (@OAI.NumberTheory.Beal.Profiles.laws ec_h2 K ec_h0 ec_h1 (@OAI.NumberTheory.Beal.WindowPrice.System.v₀ K ec_h0 ec_h1 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L) q hq A inst inst_1 S U t T m M H ht hU hH hM hm))

end OAI.NumberTheory.Beal.Calibration
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Calibration.polar_q852_oai := @OAI.NumberTheory.Beal.Calibration.polar_q852_oai
