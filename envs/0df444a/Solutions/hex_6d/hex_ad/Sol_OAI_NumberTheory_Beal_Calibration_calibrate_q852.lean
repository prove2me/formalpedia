-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Calibration.calibrate_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:57:59.374287+00:00
-- url     : https://prove2.me/submissions/83e33f0f-f3e7-418e-96cf-129f535db43a

import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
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
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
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
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.WithTop
import Definitions.hex_90.hex_e3.Def_OAIQ852BL016
import Theorems.hex_de.hex_b6.Thm_OAI_NumberTheory_Beal_Band_lid_zero_q852
import Theorems.hex_50.hex_4f.Thm_OAI_NumberTheory_Beal_Calibration_polar_q852
import Theorems.hex_03.hex_f9.Thm_OAI_NumberTheory_Beal_Calibration_taper_q852
import Theorems.hex_12.hex_52.Thm_OAI_NumberTheory_Beal_ProbeCalculus_Read_UB_sup_left_q852
import Theorems.hex_e5.hex_f2.Thm_OAI_NumberTheory_Beal_ProbeCalculus_Read_cost_decouple_q852
import Theorems.hex_c2.hex_50.Thm_OAI_NumberTheory_Beal_ProbeCalculus_Read_cost_tap_id_atom_up_q852
import Theorems.hex_08.hex_80.Thm_OAI_NumberTheory_Beal_ProbeCalculus_World_HasTapMod_sub_q852
import Theorems.hex_40.hex_77.Thm_OAI_NumberTheory_Beal_ProbeCalculus_World_sees_finset_sup_q852
import Theorems.hex_91.hex_7e.Thm_OAI_NumberTheory_Beal_ProbeCalculus_World_sees_left_q852
import Theorems.hex_fd.hex_a8.Thm_OAI_NumberTheory_Beal_ProbeCalculus_World_sees_right_q852
import Theorems.hex_4e.hex_43.Thm_OAI_NumberTheory_Beal_Width_of_saturated_q852
import Theorems.hex_1d.hex_44.Thm_OAI_NumberTheory_Beal_WindowPrice_System_pf_single_q852
import Theorems.hex_f9.hex_8f.Thm_OAI_NumberTheory_Beal_WindowPrice_Test_Taps_fee_q852
import Theorems.hex_35.hex_3a.Thm_OAI_NumberTheory_Beal_WindowPrice_Test_Taps_pure_q852

section
-- module Solutions.OAIQ852BL.Beal_Angle
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open Cone

namespace Angle
variable (g : Angle)

lemma omega_pos : 0 < g.ω := by
  rw [g.omega_eq]
  have := g.pos
  positivity

end Angle
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Asymptotic_Iteration
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

set_option autoImplicit false

open Filter

namespace OAI.NumberTheory.Beal

variable {ι κ : Type*} (u : Ultrafilter ι) (v : Ultrafilter κ)

namespace Asymptotic

variable {u v} {x y : ι → Asymptotic v}

theorem pack_congr (h : x =ᶠ[u] y) : pack u v x = pack u v y :=
  le_antisymm (pack_mono h.le) (pack_mono h.ge)

theorem pack_add (x y : ι → Asymptotic v) :
    pack u v (fun i => x i + y i) = pack u v x + pack u v y := map_add (pack u v) x y

theorem pack_sub (x y : ι → Asymptotic v) :
    pack u v (fun i => x i - y i) = pack u v x - pack u v y := map_sub (pack u v) x y

variable (u v)

theorem outer_mk (f : ι → ℝ) :
    outer u v (mk u f) = mk (tensor u v) (fun ik => f ik.1) := outerFn_mk ..

theorem pack_const (f : ι → ℝ) :
    pack u v (fun i => const v (f i)) = outer u v (mk u f) := by
  simp_rw [← mk_const, pack_mk, outer_mk]

@[simp]
theorem outer_const (a : ℝ) :
    outer u v (const u a) = const _ a := by simp_rw [← mk_const, outer_mk]

end Asymptotic
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Band
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal

namespace Band

variable {I J : Band} {r : ℝ}

variable (I)

theorem len_pos : 0 < I.len := Real.log_pos ((one_lt_div I.pos).mpr I.lt)

theorem width_pos : 0 < I.width := sub_pos.mpr (one_div_lt_one_div_of_lt I.pos I.lt)

end Band
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Cost
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Beal
noncomputable section

open Real Filter Topology

variable {d d' s s' t : ℝ}

theorem boseCost_of_nonneg (hd : 0 ≤ d) (s : ℝ) :
    boseCost d s = -d * log (1 - exp (-s / d)) := by
  simp [boseCost, hd]

theorem boseCost_of_nonpos (hd : d ≤ 0) (s : ℝ) :
    boseCost d s = 0 := by
  simp [boseCost, hd]

@[simp] theorem boseCost_zero_left (s : ℝ) : boseCost 0 s = 0 :=
  boseCost_of_nonpos le_rfl _

private theorem aux (hd : 0 < d) (hs : 0 < s) : exp (-s / d) < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hs) hd)

private theorem charge_nonneg (hd : 0 < d) (hs : 0 < s) :
    0 ≤ -log (1 - exp (-s / d)) :=
  neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr (aux hd hs).le) (sub_le_self _ (exp_pos _).le))

theorem boseCost_nonneg (d : ℝ) (hs : 0 < s) :
    0 ≤ boseCost d s := by
  rcases le_or_gt d 0 with hd | hd
  · simp [boseCost_of_nonpos hd]
  rw [boseCost_of_nonneg hd.le, neg_mul, ← mul_neg]
  exact mul_nonneg hd.le (charge_nonneg hd hs)

theorem boseCost_tendsto_atTop (d : ℝ) : Tendsto (boseCost d) atTop (𝓝 0) := by
  rcases le_or_gt d 0 with hd | hd
  · exact tendsto_const_nhds.congr (fun s => (boseCost_of_nonpos hd s).symm)
  have h : Tendsto (fun s => exp (-s / d)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const hd)
  have h' := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).log (by simp)
  unfold boseCost
  simpa [hd.le] using h'.const_mul (-d)

open Finset

theorem boseCost_sub_nat (hd : 0 ≤ d) (hs : 0 < s) {n : ℕ} (hn : 0 < n) :
    boseCost d s - boseCost d (n * s) = d * log (∑ i ∈ range n, exp (-((i : ℝ) * s) / d)) := by
  rcases hd.eq_or_lt with h | h
  · simp [← h]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpow (i : ℕ) : exp (-((i : ℝ) * s) / d) = exp (-s / d) ^ i := by
    rw [← exp_nat_mul, ← mul_div_assoc, mul_neg]
  simp_rw [hpow]
  rw [geom_sum_eq (aux h hs).ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← hpow,
      boseCost_of_nonneg hd, boseCost_of_nonneg hd]
  rw [log_div (sub_pos.mpr (aux h (mul_pos hn' hs))).ne' (sub_pos.mpr (aux h hs)).ne']
  ring

theorem geom_le_boseCost (hd : 0 ≤ d) (hs : 0 < s) (n : ℕ) :
    d * log (∑ i ∈ range n, exp (-((i : ℝ) * s) / d)) ≤ boseCost d s := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using boseCost_nonneg d hs
  rw [← boseCost_sub_nat hd hs hn]
  exact sub_le_self _ (boseCost_nonneg d (by positivity))

end
end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_PriceModel
attribute [-instance] _root_.OAI.NumberTheory.Beal.Cone.Body.instAdd _root_.OAI.NumberTheory.Beal.Cone.Body.instAddCommMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instIsOrderedAddMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instPartialOrder _root_.OAI.NumberTheory.Beal.Cone.Body.instZero _root_.OAI.NumberTheory.Beal.Cone.Leg.instAdd _root_.OAI.NumberTheory.Beal.Cone.Leg.instAddCommMonoid _root_.OAI.NumberTheory.Beal.Cone.Leg.instPartialOrder _root_.OAI.NumberTheory.Beal.Cone.Leg.instZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis

namespace PriceModel
variable (L : PriceModel)

theorem ultra : IsNonarchimedean L.av := L.core.ultra

end PriceModel
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Leg
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Cone.Body.instAdd _root_.OAI.NumberTheory.Beal.Cone.Body.instAddCommMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instIsOrderedAddMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instPartialOrder _root_.OAI.NumberTheory.Beal.Cone.Body.instZero _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_add _root_.OAI.NumberTheory.Beal.Cone.Body.comap_comap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_id _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_sum _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.comap_zero _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.nonneg _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero _root_.OAI.NumberTheory.Beal.Degree.Lines.act_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone
open scoped Classical

namespace Leg
variable {L : PriceModel} {X Y Z I J : Type}

theorem le_iff {M N : Leg L X} : M ≤ N ↔ M.space ≤ N.space := Iff.rfl

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (Leg L X) where
  add_le_add_left _ _ h _ := by
    rw [le_iff, space_add, space_add, Submodule.mul_le]
    exact (fun _ hm _ hn => Submodule.mul_mem_mul (h hm) hn)

theorem mem_comap {M : Leg L X} {g : Y → X} {f : Y → L.K} :
    f ∈ (M.comap g).space ↔ ∃ u ∈ M.space, u ∘ g = f := Iff.rfl

theorem gen_span [Finite I] (f : I → X → L.K) (h) : (span L f h).Gen f := rfl

variable {M N : Leg L X} {f : I → X → L.K} {g : J → X → L.K}

theorem Gen.le (h : M.Gen f) (k : ∀ i, f i ∈ N.space) : M ≤ N := by
  rw [le_iff, ← h, Submodule.span_le, Set.range_subset_iff]
  exact k

theorem Gen.unique (h : M.Gen f) (k : N.Gen f) : M = N :=
  Leg.ext (Eq.trans (Eq.symm h) k)

theorem gen_zero : (0 : Leg L X).Gen (fun _ : Unit => 1) := by
  rw [Gen, space_zero, Submodule.one_eq_span, Set.range_const]

theorem Gen.add (h : M.Gen f) (k : N.Gen g) :
    (M + N).Gen (fun i : I × J => f i.1 * g i.2) := by
  rw [Gen, space_add, ← h, ← k, Submodule.span_mul_span, ← Set.image2_range]
  rfl

theorem Gen.comap (h : M.Gen f) (g : Y → X) :
    (M.comap g).Gen (fun i => f i ∘ g) := by
  unfold Gen Leg.comap
  dsimp only
  rw [← h, Submodule.map_span, ← Set.range_comp]
  rfl

@[simp] theorem comap_id (M : Leg L X) : M.comap id = M := by
  obtain ⟨_,_,h⟩ := M.exists_gen
  exact (h.comap id).unique h

@[simp] theorem comap_comap (M : Leg L X) (f : Y → X) (g : Z → Y) :
    (M.comap f).comap g = M.comap (f ∘ g) := by
  obtain ⟨_,_,h⟩ := M.exists_gen
  exact ((h.comap f).comap g).unique (h.comap _)

/-! ### A tap leg -/

variable [Finite X] {v : X → Y}

@[simp] theorem comap_tap [Finite Z] (r : Z → X) :
    (tap L v).comap r = tap L (v ∘ r) :=
  (gen_tap.comap _).unique gen_tap

end Leg
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Power
attribute [-instance] _root_.OAI.NumberTheory.Beal.Cone.Body.instAdd _root_.OAI.NumberTheory.Beal.Cone.Body.instAddCommMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instIsOrderedAddMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instPartialOrder _root_.OAI.NumberTheory.Beal.Cone.Body.instZero _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_add _root_.OAI.NumberTheory.Beal.Cone.Body.comap_comap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_id _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_sum _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.comap_zero _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.nonneg _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Degree.Lines.act_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone

open Real
open scoped Classical

namespace PriceModel

variable (L : PriceModel)

theorem scl_mem_int {t} : L.scl t ∈ L.int ↔ 0 ≤ t := by
  simp [L.mem_int]

variable {X : Type} {M : Submodule L.int (X → L.K)} {f : X → L.K}

/-- Replace a scalar by one of no greater absolute value. -/
theorem shrink {a b} (hab : L.av a ≤ L.av b) (h : b • f ∈ M) : a • f ∈ M := by
  by_cases ha : a = 0
  · rw [ha, zero_smul]; exact M.zero_mem
  have bp := (L.av.pos ha).trans_le hab
  have bi : L.av (a / b) ≤ 1 := by rw [map_div₀]; exact (div_le_one bp).mpr hab
  have := L.smul_mem bi h
  rwa [smul_smul, div_mul_cancel₀ _ (L.av.pos_iff.mp bp)] at this

theorem shrink_scl {s t} (hst : s ≤ t) (h : L.scl s • f ∈ M) : L.scl t • f ∈ M :=
  L.shrink (by simpa using hst) h

/-! ## Monic reduction -/

section

open Polynomial

private theorem pow_span [Finite X] {f : X → L.K} (hf : ∀ x, L.av (f x) ≤ 1)
    (i : ℕ) : f ^ i ∈ Submodule.span L.int
      (Set.range (fun j : Fin (Nat.card X) => f ^ (j : ℕ))) := by
  let := Fintype.ofFinite X
  let a (x : X) : L.int := ⟨f x, hf x⟩
  let p : Polynomial L.int := ∏ x, (Polynomial.X - C (a x))
  have hm : p.Monic := monic_prod_of_monic _ _ fun x _ => monic_X_sub_C _
  have hd : p.natDegree = Nat.card X := by
    unfold p
    rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C _)]
    simp [Nat.card_eq_fintype_card]
  have hz : Polynomial.aeval f p = 0 := by
    funext x
    unfold p
    rw [map_prod, Finset.prod_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    rw [map_sub, aeval_X, aeval_C, Pi.sub_apply]
    exact sub_self _
  have le : (Algebra.adjoin L.int {f}).toSubmodule ≤ Submodule.span L.int
      (Set.range (fun j : Fin (Nat.card X) => f ^ (j : ℕ))) := by
    rw [← Submodule.span_range_natDegree_eq_adjoin hm hz, hd]
    apply Submodule.span_mono
    intro y hy
    let : DecidableEq (X → L.K) := fun _ _ => Classical.propDecidable _
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨⟨j,Finset.mem_range.mp hj⟩,rfl⟩
  exact le ((Algebra.adjoin ..).pow_mem (Algebra.self_mem_adjoin_singleton _ _) _)

end

/-- High powers follow from the first `Nat.card X`, also with a prefactor. -/
theorem pow_mem [Finite X] (hf : ∀ x, L.av (f x) ≤ 1) {h : X → L.K} (i : ℕ)
    (hmem : ∀ j, j ≤ i → j < Nat.card X → h * f ^ j ∈ M) :
    h * f ^ i ∈ M := by
  by_cases hi : i < Nat.card X
  · exact hmem i le_rfl hi
  have le : Submodule.span L.int (Set.range (fun j : Fin (Nat.card X) => f ^ (j : ℕ))) ≤
      M.comap (LinearMap.mulLeft L.int h) :=
    Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun j =>
      hmem j.val (j.isLt.le.trans (not_lt.mp hi)) j.isLt
  exact le (L.pow_span hf i)

end PriceModel

namespace Leg

variable {L : PriceModel} {X Y I : Type}

variable {M N : Leg L X} {f g : X → L.K}

theorem le_add_left (M N : Leg L X) : M ≤ M + N := le_add_of_nonneg_right N.nonneg

theorem le_add_right (M N : Leg L X) : N ≤ M + N := le_add_of_nonneg_left M.nonneg

theorem Closed.of_le (h : M + M ≤ M) : M.Closed :=
  le_antisymm h (le_add_left ..)

theorem Closed.of_mul (h : ∀ f ∈ M.space, ∀ g ∈ M.space, f*g ∈ M.space) : M.Closed :=
  .of_le (Submodule.mul_le.mpr h)

theorem Closed.pow_mem (h : M.Closed) (hf : f ∈ M.space) (n : ℕ) : f ^ n ∈ M.space := by
  induction n with
  | zero => rw [pow_zero]; exact M.one
  | succ n ih => rw [pow_succ]; exact h.mul_mem ih hf

theorem Closed.add (h : M.Closed) (k : N.Closed) : (M+N).Closed :=
  (add_add_add_comm M N M N).trans (congrArg₂ (· + ·) h k)

theorem Closed.add_le (h : M.Closed) {A B : Leg L X} (ha : A ≤ M) (hb : B ≤ M) :
    A + B ≤ M := (add_le_add ha hb).trans h.le

theorem Closed.sum {s : Finset I} {A : I → Leg L X} (h : ∀ i ∈ s, (A i).Closed) :
    (∑ i ∈ s, A i).Closed :=
  Finset.sum_induction _ _ (fun _ _ => Closed.add) closed_zero h

@[simp] theorem closed_tap [Finite X] (p : X → Y) : (tap L p).Closed := by
  apply Closed.of_mul
  intro f hf g hg
  exact ⟨fun x => L.int.mul_mem (hf.1 x) (hg.1 x),
    fun x y h => congrArg₂ (· * ·) (hf.2 x y h) (hg.2 x y h)⟩

/-! ## Series and powers -/

variable [Finite X] {pen : ℕ → ℝ}

theorem gen_series_card (L : PriceModel) (f : X → L.K) (h : pen 0 = 0) :
    (series L f pen).Gen (fun i : Fin (Nat.card X) => L.scl (pen i.val) • f ^ i.val) := by
  rw [series, dite_eq_left h]
  exact gen_span ..

theorem gen_series (hf : ∀ x, L.av (f x) ≤ 1) (h : pen 0 = 0) (hm : Monotone pen) :
    (series L f pen).Gen (fun i => L.scl (pen i) • f ^ i) := by
  have H := gen_series_card L f h
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    change (fun _ => L.scl (pen i)) * f ^ i ∈ _
    apply L.pow_mem hf
    exact fun j hji hj => L.shrink_scl (hm hji) (H.mem ⟨j,hj⟩)
  · rw [← H]
    exact Submodule.span_mono (Set.range_subset_iff.mpr fun i => ⟨i.val,rfl⟩)

theorem series_zero_pen (hf : ∀ x, L.av (f x) ≤ 1) :
    series L f 0 = power L f := (ite_eq_left hf).symm

theorem gen_power_card (hf : ∀ x, L.av (f x) ≤ 1) :
    (power L f).Gen (fun i : Fin (Nat.card X) => f ^ i.val) := by
  simpa only [Pi.zero_apply, PriceModel.scl_zero, one_smul, series_zero_pen hf]
    using (gen_series_card L f (pen := 0) rfl)

theorem gen_power (hf : ∀ x, L.av (f x) ≤ 1) :
    (power L f).Gen (fun i : ℕ => f ^ i) := by
  simpa only [Pi.zero_apply, PriceModel.scl_zero, one_smul, series_zero_pen hf]
    using (gen_series hf (pen := 0) rfl monotone_const)

theorem mem_power (hf : ∀ x, L.av (f x) ≤ 1) : f ∈ (power L f).space := by
  simpa only [pow_one] using (gen_power hf).mem 1

theorem comap_power [Finite Y] (hf : ∀ x, L.av (f x) ≤ 1) (p : Y → X) :
    (power L f).comap p = power L (f ∘ p) :=
  ((gen_power hf).comap p).unique (gen_power (f := f ∘ p) (fun _ => hf _))

@[simp] theorem closed_power (L : PriceModel) (f : X → L.K) : (power L f).Closed := by
  by_cases hf : ∀ x, L.av (f x) ≤ 1
  · have h := gen_power hf
    apply Closed.of_le
    exact (h.add h).le fun ij => by
      simpa only [pow_add] using h.mem (ij.1+ij.2)
  · rw [power, ite_eq_right hf]; exact closed_zero

theorem Closed.power_le (h : M.Closed) (hf : f ∈ M.space) : power L f ≤ M := by
  by_cases hb : ∀ x, L.av (f x) ≤ 1
  · exact (gen_power hb).le fun i => h.pow_mem hf i
  · rw [power, ite_eq_right hb]
    exact M.nonneg

@[simp] theorem power_const (L : PriceModel) (a : L.K) : power L (fun _ : X => a) = 0 := by
  by_cases ha : ∀ _x : X, L.av a ≤ 1
  · refine le_antisymm (closed_zero.power_le ?_) (nonneg _)
    cases isEmpty_or_nonempty X
    · rw [Subsingleton.elim (fun _ : X => a) 0]
      exact Submodule.zero_mem _
    · exact const_mem _ _ (ha (Classical.ofNonempty))
  · exact ite_eq_right ha

@[simp] theorem power_zero (L : PriceModel) : power L (0 : X → L.K) = 0 := power_const L _

theorem power_le_tap {p : X → Y}
    (hp : ∀ x y, p x = p y → f x = f y) :
    power L f ≤ tap L p := by
  by_cases hf : ∀ x, L.av (f x) ≤ 1
  · exact (closed_tap p).power_le ⟨hf,hp⟩
  · rw [power, ite_eq_right hf]; exact nonneg _

end Leg
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_LocalModel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Beal
noncomputable section

open Cone Filter

namespace LocalModel
open scoped Classical

variable {B : Type}

theorem tendsto_prec : Tendsto prec (U B).toFilter atTop :=
  tendsto_atTop.2 fun k => (eventually_ge_mem k ∅).mono fun _ hi => hi.1

end LocalModel

namespace LocalModel
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p) {i : ι B} {x y : B}
open scoped Classical

theorem threshold_pos (i : ι B) : 0 < L.threshold i :=
  pow_pos L.av_p_pos _

open scoped Topology in
theorem tendsto_threshold : Tendsto L.threshold (U B) (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one L.av_p_pos.le L.av_p_lt).comp tendsto_prec

end LocalModel

end
end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_AtSite
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_power _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_tap _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.Leg.power_const _root_.OAI.NumberTheory.Beal.Cone.Leg.power_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Degree.Lines.act_one _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Leg
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y I J : Type}
variable {M N : Leg L X} {f : I → X → L.K} {g : J → X → L.K}

theorem atSite_mono (h : M ≤ N) (a : Plane) : M.atSite a ≤ N.atSite a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  obtain ⟨_,_,hg⟩ := N.exists_gen
  exact ((hf.atSite a).le_iff (hg.atSite a)).mpr (hg.sim a (fun i => h (hf.mem i)))

@[simp] theorem atSite_zero (a : Plane) : (0 : Leg L X).atSite a = 0 :=
  ((gen_zero.atSite a).eq_iff Body.zero_gen).mpr <|
    Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => rfl⟩)
      (fun _ _ => rfl)

@[simp] theorem atSite_add (M N : Leg L X) (a : Plane) :
    (M+N).atSite a = M.atSite a + N.atSite a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  obtain ⟨_,_,hg⟩ := N.exists_gen
  refine (((hf.add hg).atSite a).eq_iff ((hf.atSite a).add (hg.atSite a))).mpr <|
    Fam.sim_equiv (Equiv.refl _) ?_ (fun _ _ => rfl)
  rintro _ ⟨i,j⟩ ⟨i',j'⟩
  simp [Fam.atom,Fam.tmul,imp_and]

@[simp] theorem comap_atSite (M : Leg L X) (a : Plane) (v : Y → X) :
    (M.atSite a).comap v = (M.comap v).atSite a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  exact ((hf.atSite a).comap v).unique ((hf.comap v).atSite a)

end OAI.NumberTheory.Beal.Cone.Leg
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Price
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter
open scoped Classical

variable {L : PriceModel} {X Y : Type}

/-! ### Backs -/

namespace Body

theorem FrameLE.mono {b c : Body L X} {d d' : ℝ} (h : b.FrameLE c d) (hle : d ≤ d') :
    b.FrameLE c d' :=
  by
    intro Y _ _ f s hs
    exact (h f s hs).trans (add_le_add le_rfl hle)

end Body
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Batch
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {K X I : Type}

theorem Fam.Sim.tpi [Fintype I] [CommRing K] {R : Subring K} {t u : I → Fam K X}
    (h : ∀ i, (t i).Sim R (u i)) : (Fam.tpi t).Sim R (Fam.tpi u) := by
  let (i : I) := Fintype.ofFinite (t i).idx
  simp only [sim_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a (i : I) (p : (Fam.tpi t).idx × (Fam.tpi u).idx) := (p.1 i, p.2 i)
  have ha (i : I) : ((Fam.tpi t).lay.prod (Fam.tpi u).lay).Local
      ((t i).lay.prod (u i).lay) (a i) := fun _ _ _ h => ⟨h.1 i, h.2 i⟩
  refine ⟨fun p => ∏ i, f i (a i p), Layout.pure_prod (fun i _ => (hf i).1.pull (ha i)), ?_⟩
  intro x y
  simp only [Fam.tpi, fun i => (hf i).2, Fintype.prod_sum, Finset.prod_mul_distrib, a,
    SubmonoidClass.coe_finsetProd]

end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Soft
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Soft maximum API

Elementary arithmetic and finite-sum rules, for use with tensor prices.
`soft w c` is the log-sum-exp at width `w`, on the extended half-line
`WithBot ℝ`. For strictly positive width, the transform
`expBot (scaleBot w⁻¹ x)` takes soft maximum to plain sum
(`expBot_soft`).

We use natural logarithms. At width zero the soft maximum agrees with
the ordinary maximum. Most bounds include this endpoint. The width should be nonnegative; some identities are
stated generally where they do hold without this assumption.

Highlights:
* `soft_const`, `soft_le_add_log_card`, `le_soft`: basic bounds.
* `soft_fiberwise`: associativity.
* `sum_soft`, `nsmul_soft`: sums/cartesian products, like
  `Fintype.prod_sum` for ordinary products and sums.
* `continuous_soft`: continuity in the entries at fixed width.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Function

/-! ## Exponential -/

variable {x y : WithBot ℝ}

/-! ## Logarithm -/

variable {a b : ℝ}

lemma logBot_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    logBot (∏ i ∈ s, f i) = ∑ i ∈ s, logBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [logBot_mul]

/-! ## Scaling -/

attribute [local simp] scaleBot_coe

/-! ## Basic soft maximum identities -/

/-! ## Iterated soft maximum -/

/-! ## Continuity -/

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_RawProducts
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation.instIsDirectedOrderElemChartIci _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation.instPreorderChart _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.instNeBotChartCharts _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
variable {Γ : Ctx L C} {Δ : Ctx L D} {Θ : Ctx L E}
variable {I J : Sector} {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]

section

variable {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]

theorem Ctx.inc_pi {C : κ → ι → Type}
    [∀ j i, Finite (C j i)] [∀ j i, Nonempty (C j i)]
    (Γ : ∀ j, Ctx L (C j)) (P : ∀ j, Raw L (X j))
    (x : ∀ j i, C j i → X j i) :
    (Ctx.pi Γ).inc (Raw.pi P) (fun i z j => x j i (z j)) =
      ∑ j, (Γ j).inc (P j) (x j) := by
  have he : ((Ctx.pi Γ).att (Raw.pi P) (fun i z j => x j i (z j))).Iso
      (Ctx.pi (fun j => (Γ j).att (P j) (x j)))
      (fun _ => Equiv.arrowProdEquivProdArrow ..) :=
    ⟨Eventually.of_forall fun _ _ _ _ => forall_and,
     Eventually.of_forall fun _ => by
       simp only [pi_b, att_b, Raw.pi, Body.comap_add, Body.comap_sum,
         Body.comap_comap, Finset.sum_add_distrib]
       rfl⟩
  unfold inc
  rw [← he.price, price_pi, price_pi, Raw.seed_price_pi, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]

end
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_SaturationAssignments
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

theorem assigns_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {A : ∀ j i, Env (X j i)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Assigns (fun i => Env.pi (fun j => A j i)) x ↔
      ∀ j, W.Assigns (A j) (fun i w => x i w j) := by
  simp_rw [assigns_iff]
  rw [local_pi, at_pi, forall_and]

omit [Costs] in
theorem Typed.finite (h : W.Typed I x) : ∀ᶠ i in u, (Set.range (x i)).Finite := by
  obtain ⟨c,hc⟩ := h.1.exists
  refine hc.mono fun i hi => (Set.finite_range (c.eval x i)).subset ?_
  rintro _ ⟨ω,rfl⟩
  exact ⟨_,hi ω⟩

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeDefect
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero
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

theorem defect_nonneg (P Q : Probe L I X) : 0 ≤ P.defect Q :=
  sub_nonneg.mpr (len_mono le_sup_right)

@[simp] theorem defect_le_zero : P.defect Q ≤ 0 ↔ P ≤ Q := by
  rw [← defect_eq_zero]
  exact ⟨fun h => le_antisymm h (defect_nonneg _ _), Eq.le⟩

end Probe

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeTap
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

namespace Probe

theorem defect_tap (a b : Plane) :
    (tap a : Probe L I X).defect (tap b) =
      Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r a - temp r b) 0) * Real.log (Nat.card (X i))) :=
  defect_tapSeq _ _

end Probe

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeAngular
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero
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
open MeasureTheory Topology

variable [Costs]
variable {P Q : Probe L I X}

theorem le_partition {p : Finset Sector} (h : I.Partition p) :
    P ≤ Q ↔ ∀ J ∈ p, P.res J ≤ Q.res J := by
  simp only [← defect_eq_zero]
  rw [defect_partition _ _ h]
  exact Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => defect_nonneg _ _)

theorem le_bisect (h : I.Bisect J K) :
    P ≤ Q ↔ P.res J ≤ Q.res J ∧ P.res K ≤ Q.res K := by
  rw [le_partition h.pair]
  simp

theorem le_split (h : I.Split J K) :
    P ≤ Q ↔ P.res J ≤ Q.res J ∧ P.res K ≤ Q.res K :=
  le_bisect h.bisect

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

theorem res_focus_mid (P : Probe L J X) (a : Plane) (k : K ≤ I)
    (h : J ≤ K) :
    (P.focus I a).res K = P.focus K a :=
  eq_focus h ((res_res _ k h).trans (res_focus _ _ (h.trans k))) (fun _ l ha =>
    (res_res _ k l).trans (res_focus_apart _ _ (h.trans k) (l.trans k) ha))

theorem focus_focus (P : Probe L K X) (a : Plane) (k : K ≤ J)
    (h : J ≤ I) :
    (P.focus J a).focus I a = P.focus I a :=
  (eq_focus h (res_focus_mid _ _ h k) (fun _ l ha =>
    res_focus_apart _ _ (k.trans h) l (ha.mono k le_rfl))).symm

/-! ## Masks -/

theorem mask_le_tap (h : J ≤ I) (hab : ∀ r ∈ I, temp r a ≤ temp r b) :
    (mask J a b : Probe L I X) ≤ tap b :=
  (focus_le_iff h (tap_mono hab)).mpr (res_tap _ h).ge

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbePack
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

variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ}

variable {L : ι → Series v}
variable {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)} {B : ∀ i j, Env (Y i j)}
variable {I J : Sector}

namespace Probe

variable [∀ i j, Finite (X i j)] [∀ i j, AddCommGroup (X i j)]
    [∀ i j, Finite (Y i j)] [∀ i j, AddCommGroup (Y i j)]
variable (P Q : ∀ i, Probe (L i) I (X i))

variable [Costs]

theorem defect_pack_raw (I : Sector) (P Q : ∀ i, Raw (L i) (X i)) :
    (mk I (Raw.pack u P)).defect (mk I (Raw.pack u Q)) =
      Asymptotic.pack u v (fun i => (mk I (P i)).defect (mk I (Q i))) := by
  simp only [defect_eq_mk, Asymptotic.pack_mk]
  refine congrArg _ (funext fun z => ?_)
  unfold Raw.defectAt
  rfl

theorem mk_pack (I : Sector) (P : ∀ i, Raw (L i) (X i)) :
    mk I (Raw.pack u P) = pack u (fun i => mk I (P i)) := by
  unfold pack
  apply le_antisymm <;> rw [← defect_eq_zero, defect_pack_raw] <;>
    simp only [mk_rep, defect_self] <;> exact map_zero (Asymptotic.pack u v)

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadLogic
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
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
variable {R S : Read L A} {p q : ProbeRequest L X} {x x' : W.Val X}

variable [Costs]

namespace World

theorem sees_finset_sup {κ : Type*} {d : Finset κ} {R : κ → Read L A} :
    W.Sees (d.sup R) x ↔ W.Assigns A x ∧ ∀ j ∈ d, W.Sees (R j) x := by
  classical
  induction d using Finset.induction with
  | empty => simp
  | @insert j d hj ih =>
    rw [Finset.sup_insert,sees_sup,ih,Finset.forall_mem_insert]
    exact and_left_comm

end World

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadBounds
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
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

theorem bound_zero (h : R ≤ S) : R.Bound S 0 :=
  (ub_zero h).bound

theorem bound_refl (R : Read L A) : R.Bound R 0 := bound_zero le_rfl

theorem Bound.mono (h : R.Bound S d) (hr : R' ≤ R) (hs : S ≤ S') :
    R'.Bound S' d := by
  simpa using (bound_zero hr).trans (h.trans (bound_zero hs))

theorem Bound.sup (h : R.Bound S d) (k : R'.Bound S' e) :
    (R ⊔ R').Bound (S ⊔ S') (d+e) :=
  (h.sup_right _).trans (k.sup_left _)

theorem bound_finset_sup {κ : Type*} {d : Finset κ} {R S : κ → Read L A} {e : κ → Asymptotic u}
    (h : ∀ j ∈ d, (R j).Bound (S j) (e j)) :
    (d.sup R).Bound (d.sup S) (d.sum e) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using bound_refl (⊥ : Read L A)
  | @insert j d hj ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hj]
    exact (h j (by simp)).sup (ih fun k hk => h k (by simp [hk]))

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadComap
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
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

theorem Ctx.Assigns.map [Costs] {x : ∀ i, D i → X i} (hx : Γ.Assigns A x)
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Local (B i) (f i)) :
    Γ.Assigns B (fun i z => f i (x i z)) := by
  refine ⟨?_, hx.2.map f⟩
  filter_upwards [hx.1,hf] with i hi ki using ki.comp hi

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

variable [Costs]

namespace Read
open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

section

variable {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i))
include hf

theorem comap_bot : ((⊥ : Read L A).comap f : Read L B) = ⊥ := by
  refine ext fun W x hx => ?_
  simp [sees_comap hf, hx, hx.map hf]

theorem UB.comap (h : R.UB S d) :
    (R.comap f : Read L B).UB (S.comap f) d := by
  intro D _ _ Γ x hx
  rw [Ctx.eval_comap hx, Ctx.eval_comap hx]
  exact h (hx.map hf)

end

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadRealization
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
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

namespace Read
open Ctx

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {R S : Read L A} {b c : ∀ i, Body (L.lab i) (X i)}

variable [Costs] {x : ∀ i, D i → X i}

theorem realizes_bot : (⊥ : Read L A).Realizes (fun _ => 0) := by
  intro D _ _ Γ x hx
  simp only [eval_bot hx, Body.comap_zero, (free_zero Γ).price, sub_self]

theorem Realizes.sup (h : R.Realizes b) (k : S.Realizes c) :
    (R ⊔ S).Realizes (fun i => b i + c i) := by
  intro D _ _ Γ x hx
  rw [h.eval_sup hx, h hx]
  have hx' : (Γ.more (fun i => (b i).comap (x i))).Assigns A x :=
    hx.ext (Γ.more_ext _)
  rw [k hx', more_more]
  simp only [Body.comap_add]
  abel

theorem realizes_finset_sup {κ : Type*} {d : Finset κ}
    {R : κ → Read L A} {b : κ → ∀ i, Body (L.lab i) (X i)}
    (h : ∀ j ∈ d, (R j).Realizes (b j)) :
    (d.sup R).Realizes (fun i => ∑ j ∈ d, b j i) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using (realizes_bot (L := L) (A := A))
  | @insert j d hj ih =>
    simp only [Finset.sup_insert, Finset.sum_insert hj]
    exact (h j (by simp)).sup (ih fun k hk => h k (by simp [hk]))

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadModel
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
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
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
variable {R S : Read L A} {x : ∀ i, D i → X i}

namespace Ctx

theorem Free.run {b : ∀ i, Body (L.lab i) (D i)} (h : Γ.Free b)
    (r : Rig L X B) (x : ∀ i, D i → X i) :
    ((Γ.more b).run r x).price = (Γ.run r x).price := by
  have e : (Γ.more b).run r x = (Γ.run r x).more (fun i => (b i).comap Prod.fst) := by
    refine Ctx.ext (by funext; simp) ?_
    funext i
    simp only [run_b, more_b, Body.comap_add]
    exact add_right_comm ..
  rw [e]
  exact h (Γ.run_ext r x)

end Ctx

namespace Read
open Ctx

variable [Costs] {r : Rig L X B}

theorem models_basic {b : ∀ i, Body (L.lab i) (X i)} :
    R.Models (.basic b) ↔ R.Realizes b := by
  unfold Models Realizes
  refine forall_congr' fun D => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun Γ => forall_congr' fun x => imp_congr_right fun hx => ?_
  have e : (Γ.more (fun i => (b i).comap (x i))).Iso (Γ.run (.basic b) x)
      (fun _ => Equiv.prodPUnit _) :=
    ⟨.of_forall fun _ _ _ _ => ⟨And.left, fun h => ⟨h, Env.rel_refl⟩⟩,
      .of_forall fun _ => by
        simp only [run_b, Rig.basic_b, more_b, Body.comap_add, Body.comap_comap]
        rfl⟩
  rw [e.price, Rig.basic_fee, sub_zero]

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadInterpolation
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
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

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadSplit
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ} {L : ι → Series v}
variable {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)} {B : ∀ i j, Env (Y i j)}

variable [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)]
variable [∀ i j, Finite (Y i j)] [∀ i j, Nonempty (Y i j)]

namespace Ctx

variable {u}
variable {D : ι × κ → Type} [∀ z, Finite (D z)] [∀ z, Nonempty (D z)]
variable {Γ : Ctx (Series.pack u L) D} {Δ : ∀ i, Ctx (L i) (fun j => D (i,j))}
variable {x : ∀ z, D z → X z.1 z.2}

theorem slices_exists (Γ : Ctx (Series.pack u L) D) :
    ∃ Δ : ∀ i, Ctx (L i) (fun j => D (i,j)), Γ.Slices Δ := by
  classical
  let Δ i : Ctx (L i) (fun j => D (i,j)) :=
    if h : ∀ᶠ j in v, (Γ.b (i,j)).Sep then
      ⟨fun j => Γ.A (i,j), fun j => Γ.b (i,j), h⟩
    else base (L i) (fun j => Γ.A (i,j))
  refine ⟨Δ, ?_⟩
  filter_upwards [(eventually_tensor ..).mp Γ.sep] with i hi
  simp [Δ, hi]

theorem Slices.price (h : Γ.Slices Δ) :
    Γ.price = Asymptotic.pack u v (fun i => (Δ i).price) := by
  simp only [Ctx.price, Asymptotic.pack_mk]
  exact Asymptotic.mk_congr ((eventually_tensor ..).mpr (h.mono fun i hi =>
    .of_forall fun j => congrArg₂ _ (hi j).2 (hi j).1))

omit [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)] in
theorem Slices.request (h : Γ.Slices Δ) (p : ∀ i, ProbeRequest (L i) (X i))
    (x : ∀ z, D z → X z.1 z.2) :
    (Γ.request (ProbeRequest.pack u p) x).Slices
      (fun i => (Δ i).request (p i) (fun j => x (i,j))) := by
  filter_upwards [h] with i hi
  intro j
  simp only [Ctx.request, att_A, att_b, (hi j).1, (hi j).2]
  exact ⟨trivial,trivial⟩

omit [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)] in
theorem Slices.charge (h : Γ.Slices Δ) (p : ∀ i, ProbeRequest (L i) (X i))
    (x : ∀ z, D z → X z.1 z.2) :
    Γ.charge (ProbeRequest.pack u p) x =
      Asymptotic.pack u v (fun i => (Δ i).charge (p i) (fun j => x (i,j))) := by
  have hs : (ProbeRequest.pack u p).P.seed.Slices (fun i => (p i).P.seed) :=
    .of_forall fun _ _ => ⟨rfl,rfl⟩
  simp only [Ctx.charge, inc, Asymptotic.pack_sub]
  exact congrArg₂ _ (congrArg₂ _ (h.request p x).price h.price) hs.price

theorem Slices.run (h : Γ.Slices Δ) (r : ∀ i, Rig (L i) (X i) (B i))
    (x : ∀ z, D z → X z.1 z.2) :
    (Γ.run (Rig.pack u r) x).Slices (fun i => (Δ i).run (r i) (fun j => x (i,j))) := by
  filter_upwards [h] with i hi
  intro j
  simp only [run_A, run_b, (hi j).1, (hi j).2]
  exact ⟨trivial,trivial⟩

omit [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)] in
/-- Assignments split after a free addition. -/
theorem Assigns.slices_exists [Costs]
    (hx : Γ.Assigns (fun z => A z.1 z.2) x) :
    ∃ (b : ∀ z, Body ((Series.pack u L).lab z) (D z))
      (Δ : ∀ i, Ctx (L i) (fun j => D (i,j))),
      Γ.Free b ∧ (Γ.more b).Slices Δ ∧
      ∀ᶠ i in u, (Δ i).Assigns (A i) (fun j => x (i,j)) := by
  let b z := Body.tap ((Series.pack u L).lab z) 0 (x z)
  obtain ⟨Δ,h⟩ := Ctx.slices_exists (Γ.more b)
  refine ⟨b, Δ, hx.2, h, ?_⟩
  filter_upwards [h, (eventually_tensor ..).mp hx.1] with i hi hx
  refine ⟨hx.mono fun j hj => ?_, at_body (.of_forall fun j => ?_)⟩
  · rw [← (hi j).1]
    exact hj
  · rw [← (hi j).2, more_b]
    simp [b,add_assoc]

end Ctx

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadPack
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ} {L : ι → Series v}
variable {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)} {B : ∀ i j, Env (Y i j)}

namespace Read

variable [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)]
variable (R S : ∀ i, Read (L i) (A i))

variable [Costs]

section
variable {u R S}
variable {p q : ∀ i, ProbeRequest (L i) (X i)}

theorem ub_mk_pack {d : ι → Asymptotic v}
    (h : ∀ᶠ i in u, (mk (A i) (p i)).UB (mk (A i) (q i)) (d i)) :
    (mk (fun z => A z.1 z.2) (ProbeRequest.pack u p)).UB
      (mk _ (ProbeRequest.pack u q)) (Asymptotic.pack u v d) := by
  intro D _ _ Γ x hx
  obtain ⟨b, Δ, hb, hs, hΔ⟩ := hx.slices_exists
  rw [Ctx.eval_mk hx, Ctx.eval_mk hx,
    ← hb.charge (ProbeRequest.pack u p), ← hb.charge (ProbeRequest.pack u q),
    hs.charge, hs.charge, ← Asymptotic.pack_add]
  apply Asymptotic.pack_mono
  filter_upwards [h, hΔ] with i hi hΔ
  simpa only [Ctx.eval_mk hΔ] using hi hΔ

theorem mk_pack_mono (h : ∀ᶠ i in u, mk (A i) (p i) ≤ mk (A i) (q i)) :
    mk (fun z : ι × κ => A z.1 z.2) (ProbeRequest.pack u p) ≤ mk _ (ProbeRequest.pack u q) := by
  rw [le_iff_ub_zero, ← map_zero (Asymptotic.pack u v)]
  exact ub_mk_pack (h.mono fun _ => ub_zero)

end

/-- Representative rule. -/
theorem pack_eq_mk {u : Ultrafilter ι} (R : ∀ i, Read (L i) (A i))
    {p : ∀ i, ProbeRequest (L i) (X i)}
    (h : ∀ᶠ i in u, R i = mk (A i) (p i)) :
    pack u R = mk _ (ProbeRequest.pack u p) := by
  unfold pack
  apply le_antisymm <;> apply mk_pack_mono
  · exact h.mono fun i hi => ((mk_rep _).trans hi).le
  · exact h.mono fun i hi => ((mk_rep _).trans hi).ge

variable {u}

variable {R S}

theorem models_pack [∀ i j, Finite (Y i j)] [∀ i j, Nonempty (Y i j)]
    {r : ∀ i, Rig (L i) (X i) (B i)} (h : ∀ᶠ i in u, (R i).Models (r i)) :
    (pack u R).Models (Rig.pack u r) := by
  intro D _ _ Γ x hx
  obtain ⟨b, Δ, hb, hs, hΔ⟩ := hx.slices_exists
  rw [pack, Ctx.eval_mk hx, ← hb.charge, ← hb.run, ← hb.price,
      hs.charge, (hs.run r x).price, hs.price]
  have hf : (Rig.pack u r).fee = Asymptotic.pack u v (fun i => (r i).fee) := rfl
  rw [hf, ← Asymptotic.pack_sub, ← Asymptotic.pack_sub]
  apply Asymptotic.pack_congr
  filter_upwards [h, hΔ] with i hi hΔ
  have k := hi hΔ
  exact k

theorem realizes_pack {b : ∀ i j, Body ((L i).lab j) (X i j)}
    (h : ∀ᶠ i in u, (R i).Realizes (b i)) :
    (pack u R).Realizes (fun z => b z.1 z.2) := by
  have he : Rig.pack u (fun i => Rig.basic (b i)) = Rig.basic (fun z => b z.1 z.2) := by
    simp [Rig.pack, Rig.basic, ← Pi.zero_def]
  rw [← models_basic, ← he]
  exact models_pack (h.mono fun _ => models_basic.mpr)

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadBridge
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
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

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

variable {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i))
include hf

theorem comap_read [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
    {g : ∀ i, X i → Z i} (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (P : Probe L I Z) :
    ((P.read g : Read L A).comap f : Read L B) =
      P.read (fun i y => g i (f i y)) := by
  have h : ∀ᶠ i in u, (B i).Typed I (fun y => g i (f i y)) := by
    filter_upwards [hg,hf] with i hi ki using hi.comp ki
  exact ext fun _ _ hx => by
    simp [World.sees_comap hf, World.sees_read hg, World.sees_read h, hx, hx.map hf]

end Read

namespace Read

variable {κ : Type} {v : Ultrafilter κ}
variable {L : ι → Series v} {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)}
variable [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)]

theorem pack_read [∀ i j, Finite (Y i j)] [∀ i j, AddCommGroup (Y i j)]
    (P : ∀ i, Probe (L i) I (Y i))
    {f : ∀ i j, X i j → Y i j}
    (hf : ∀ᶠ i in u, ∀ᶠ j in v, (A i j).Typed I (f i j)) :
    pack u (fun i => ((P i).read (f i) : Read (L i) (A i))) =
      (Probe.pack u P).read (fun z => f z.1 z.2) := by
  have p := Probe.mk_pack u I (fun i => (P i).rep)
  simp only [Probe.mk_rep] at p
  rw [← p, Probe.read_mk _ ((eventually_tensor ..).mpr hf)]
  exact pack_eq_mk (p := fun i => ⟨_,(P i).rep,f i⟩) _ (.of_forall fun _ => rfl)

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_TensorAction
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor interface for the reading calculus

We allow *approximate* shears in raw probes, and assume the body can
always be made locally from taps.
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

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {R S : Read L A} {b c : ∀ i, Body (L.lab i) (X i)}

theorem Realizes.sup (h : R.Realizes b) (k : S.Realizes c) :
    (R ⊔ S).Realizes (fun i => b i + c i) :=
  Internal.Read.Realizes.sup h k

theorem realizes_finset_sup {κ : Type*} {d : Finset κ}
    {R : κ → Read L A} {b : κ → ∀ i, Body (L.lab i) (X i)}
    (h : ∀ j ∈ d, (R j).Realizes (b j)) :
    (d.sup R).Realizes (fun i => ∑ j ∈ d, b j i) :=
  Internal.Read.realizes_finset_sup h

theorem Realizes.cost (h : R.Realizes b) :
    R.cost = Asymptotic.mk u (fun i => (Body.tap (L.lab i) 0 id + b i).cost (A i)) :=
  Internal.Read.Realizes.cost h

theorem Realizes.congr (h : R.Realizes b) (hbc : ∀ᶠ i in u, b i = c i) :
    R.Realizes c :=
  Internal.Read.Realizes.congr h hbc

end Read

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeMasks
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

namespace World
open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe

theorem has_mask_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (h : J ≤ I) (x : W.Val (fun i => ∀ j, X j i)) :
    W.Has (Probe.mask J a b : Probe L I _) x ↔
      ∀ j, W.Has (Probe.mask J a b : Probe L I (X j)) (fun i w => x i w j) := by
  constructor
  · exact fun hx j => hx.mask_map h (fun _ => Pi.evalAddMonoidHom _ j)
  · intro hx
    let := Fintype.ofFinite κ
    have e : x = ∑ j, (fun i w => Pi.single j (x i w j)) := by
      funext i w
      rw [Finset.sum_apply, Finset.sum_apply, Finset.univ_sum_single]
    rw [e]
    exact has_sum fun j _ => (hx j).mask_map h (fun i => AddMonoidHom.single (X · i) j)

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadProduct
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

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {y : ∀ i, H i → Y i}

variable [Costs]

namespace Ctx
open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read

theorem eval_right (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (T : Read L B) :
    (Γ.prod Δ).eval (T.right A) (grid x y) = Δ.eval T y := by
  rw [right, eval_comap (hx.prod hy)]
  exact inc_prod_right _ _ _ (fun i z => T.rep.f i (y i z))

theorem eval_prod (hx : Γ.Assigns A x) (hy : Δ.Assigns B y)
    (S : Read L A) (T : Read L B) :
    (Γ.prod Δ).eval (S.left B ⊔ T.right A) (grid x y) =
      Γ.eval S x + Δ.eval T y := by
  rw [sup_comm, eval_sup_right hx hy, eval_left hx (hy.ext (Δ.request_ext T.rep y)),
    add_comm]

end Ctx

namespace Read
open Ctx

theorem cost_prod (R : Read L A) (S : Read L B) :
    (R.left B ⊔ S.right A).cost = R.cost + S.cost := by
  rw [cost_on_prod, eval_prod (assigns_base ..) (assigns_base ..)]; rfl

theorem cost_right (A : ∀ i, Env (X i)) (S : Read L B) : (S.right A).cost = S.cost := by
  rw [cost_on_prod, eval_right (assigns_base ..) (assigns_base ..)]; rfl

end Read

section Pi

variable {κ : Type} [Fintype κ] {X : κ → ι → Type}
variable [∀ j i, Finite (X j i)] [∀ j i, Nonempty (X j i)]
variable {A : ∀ j i, Env (X j i)}

omit [Costs] in
theorem Ctx.base_pi (L : Series u) (A : ∀ j i, Env (X j i)) :
    base L (fun i => Env.pi (fun j => A j i)) =
      pi (fun j => base L (A j)) := by
  refine Ctx.ext rfl ?_
  funext i
  simp only [pi_b, base_b, Body.comap_tap, Function.id_comp]
  exact tap_pi ..

open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

theorem Read.sup_pi (R : ∀ j, Read L (A j)) :
    (Finset.univ.sup (fun j => (R j).comap (fun _ x => x j)) :
      Read L (fun i => Env.pi (fun j => A j i))) =
      Read.mk _ (ProbeRequest.pi (fun j => (R j).rep)) := by
  refine ext fun W x hx => ?_
  simp only [sees_finset_sup, Finset.mem_univ, forall_true_left,
    sees_mk, hx, true_and, ProbeRequest.pi, supplies_pi]
  refine forall_congr' fun j => ?_
  rw [sees_comap, and_iff_right hx]
  conv_lhs => rw [← Read.mk_rep (R j)]
  rw [sees_mk, and_iff_right (assigns_pi.mp hx j)]
  exact Eventually.of_forall fun _ _ _ _ h => h j

end Pi

theorem Read.cost_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, Nonempty (X j i)]
    {A : ∀ j i, Env (X j i)}
    (R : ∀ j, Read L (A j)) :
    (Finset.univ.sup (fun j => (R j).comap (fun _ x => x j)) :
      Read L (fun i => Env.pi (fun j => A j i))).cost =
        ∑ j, (R j).cost := by
  rw [sup_pi, cost, Ctx.eval_mk (Ctx.assigns_base ..), Ctx.base_pi]
  exact Ctx.inc_pi (fun j => Ctx.base L (A j))
    (fun j => (R j).rep.P) (fun j => (R j).rep.f)

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadTapBounds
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

section

variable {X Y : Type}

private theorem mean_prod [Finite X] [Finite Y] [Nonempty Y] (f : X → ℝ) :
    (∑' z : X × Y, f z.1) / Nat.card (X × Y) = (∑' x : X, f x) / Nat.card X := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [tsum_fintype, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Fintype.card_prod,
    Nat.cast_mul, Nat.card_eq_fintype_card]
  rw [mul_comm _ (Fintype.card Y : ℝ)]
  exact mul_div_mul_left _ _ (by positivity)

end

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}
variable [Costs]

namespace Read

theorem tapSeq_bound (a b : ι → Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (c : ∀ i, Y i → ℝ)
    (hc : ∀ᶠ i in u, ∀ s : Finset (Y i), (s : Set (Y i)) ⊆ Set.range (f i) →
        ∑ y ∈ s, Real.exp (-c i y) ≤ 1) :
    (tapSeq a f : Read L A).Bound (tapSeq b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r (a i) - temp r (b i)) 0) *
          ((∑' x, c i (f i x)) / Nat.card (X i)))) := by
  intro T
  have hx := Ctx.assigns_base L A
  rw [sup_comm _ T, sup_comm (tapSeq b f) T, cost, cost,
    Ctx.eval_sup hx, Ctx.eval_sup hx, add_assoc]
  apply add_le_add le_rfl
  simpa only [id_eq, mean_prod (fun x => c _ (f _ x))] using
    eval_move_tap_le (hx.ext (Ctx.request_ext _ T.rep (fun _ => id))) a b hf c hc

theorem tap_bound (a b : Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (c : ∀ i, Y i → ℝ)
    (hc : ∀ᶠ i in u, ∀ s : Finset (Y i), (s : Set (Y i)) ⊆ Set.range (f i) →
        ∑ y ∈ s, Real.exp (-c i y) ≤ 1) :
    (tap a f : Read L A).Bound (tap b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r a - temp r b) 0) *
          ((∑' x, c i (f i x)) / Nat.card (X i)))) :=
  tapSeq_bound _ _ hf c hc

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadingLaws
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

theorem At.cool (hx : W.At a x) (h : ∀ r, temp r b ≤ temp r a) :
    W.At b x :=
  Internal.World.At.cool hx h

theorem typed_const (W : World L) (I : Sector) (f : ∀ i, X i) :
    W.Typed I (fun i _ => f i) :=
  Internal.World.typed_const W I f

@[simp] theorem typed_zero [∀ i, Zero (X i)] : W.Typed I (0 : W.Val X) :=
  W.typed_const _ (fun _ => 0)

theorem Typed.sub [∀ i, Sub (X i)] (hx : W.Typed I x) (hx' : W.Typed I x') :
    W.Typed I (x - x') :=
  hx.map₂ hx' fun _ a b => a - b

theorem At.sub [∀ i, Sub (X i)] (hx : W.At a x) (hx' : W.At a x') :
    W.At a (x - x') :=
  hx.map₂ hx' fun _ a b => a - b

theorem Assigns.map (hx : W.Assigns A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Local (B i) (f i)) :
    W.Assigns B (fun i w => f i (x i w)) :=
  Internal.World.Assigns.map hx hf

theorem assigns_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {A : ∀ j i, Env (X j i)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Assigns (fun i => Env.pi (fun j => A j i)) x ↔
      ∀ j, W.Assigns (A j) (fun i w => x i w j) :=
  Internal.World.assigns_pi

end World

/-! ## Worlds and probe logic -/

/-! ## Length, lattice, defect -/

namespace Probe

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q R : Probe L I X}

theorem defect_nonneg (P Q : Probe L I X) : 0 ≤ P.defect Q :=
  Internal.Probe.defect_nonneg P Q

@[simp] theorem defect_le_zero : P.defect Q ≤ 0 ↔ P ≤ Q :=
  Internal.Probe.defect_le_zero

section

variable {a b : Plane}

theorem defect_tap (a b : Plane) :
    (tap a : Probe L I X).defect (tap b) =
      Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r a - temp r b) 0) * Real.log (Nat.card (X i))) :=
  Internal.Probe.defect_tap a b

end

/-! ## Pull and transfer -/

/-! ## Sector restrictions -/

theorem res_res (P : Probe L I X) (h : J ≤ I) (k : K ≤ J) :
    (P.res J).res K = P.res K :=
  Internal.Probe.res_res P h k

theorem res_mono (h : J ≤ I) (hle : P ≤ Q) : P.res J ≤ Q.res J :=
  Internal.Probe.res_mono h hle

theorem le_split (h : I.Split J K) :
    P ≤ Q ↔ P.res J ≤ Q.res J ∧ P.res K ≤ Q.res K :=
  Internal.Probe.le_split h

/-! ## Focus -/

theorem focus_focus (P : Probe L K X) (a : Plane) (k : K ≤ J)
    (h : J ≤ I) :
    (P.focus J a).focus I a = P.focus I a :=
  Internal.Probe.focus_focus P a k h

/-! ## Masks -/

theorem mask_le_tap (h : J ≤ I) (hab : ∀ r ∈ I, temp r a ≤ temp r b) :
    (mask J a b : Probe L I X) ≤ tap b :=
  Internal.Probe.mask_le_tap h hab

end Probe

namespace World

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem has_mask_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (h : J ≤ I) (x : W.Val (fun i => ∀ j, X j i)) :
    W.Has (Probe.mask J a b : Probe L I _) x ↔
      ∀ j, W.Has (Probe.mask J a b : Probe L I (X j)) (fun i w => x i w j) :=
  Internal.World.has_mask_pi h x

end World

/-! ## Reading order and logic -/

/-! ## Read bounds -/

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}

theorem Bound.mono (h : R.Bound S d) (hr : R' ≤ R) (hs : S ≤ S') :
    R'.Bound S' d :=
  Internal.Read.Bound.mono h hr hs

theorem Bound.sup_right (h : R.Bound S d) (T : Read L A) :
    (R ⊔ T).Bound (S ⊔ T) d :=
  Internal.Read.Bound.sup_right h T

theorem bound_finset_sup {κ : Type*} {d : Finset κ} {R S : κ → Read L A} {e : κ → Asymptotic u}
    (h : ∀ j ∈ d, (R j).Bound (S j) (e j)) :
    (d.sup R).Bound (d.sup S) (d.sum e) :=
  Internal.Read.bound_finset_sup h

theorem ub_finset_sup {κ : Type*} {d : Finset κ} {R S : κ → Read L A} {e : κ → Asymptotic u}
    (h : ∀ j ∈ d, (R j).UB (S j) (e j)) :
    (d.sup R).UB (d.sup S) (d.sum e) :=
  Internal.Read.ub_finset_sup h

/-! ## Basic costs -/

theorem tap_bound (a b : Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (c : ∀ i, Y i → ℝ)
    (hc : ∀ᶠ i in u, ∀ s : Finset (Y i), (s : Set (Y i)) ⊆ Set.range (f i) →
        ∑ y ∈ s, Real.exp (-c i y) ≤ 1) :
    (tap a f : Read L A).Bound (tap b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r a - temp r b) 0) *
          ((∑' x, c i (f i x)) / Nat.card (X i)))) :=
  Internal.Read.tap_bound a b hf c hc

/-! ## Substitution -/

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

section

variable {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i))
include hf

theorem comap_bot : ((⊥ : Read L A).comap f : Read L B) = ⊥ :=
  Internal.Read.comap_bot hf

theorem comap_mono (h : R ≤ S) : (R.comap f : Read L B) ≤ S.comap f :=
  Internal.Read.comap_mono hf h

theorem UB.comap (h : R.UB S d) :
    (R.comap f : Read L B).UB (S.comap f) d :=
  Internal.Read.UB.comap hf h

theorem comap_read [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
    {g : ∀ i, X i → Z i} (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (P : Probe L I Z) :
    ((P.read g : Read L A).comap f : Read L B) =
      P.read (fun i y => g i (f i y)) :=
  Internal.Read.comap_read hf hg P

end

/-! ## Products, decoupling and fresh variables -/

theorem cost_prod (R : Read L A) (S : Read L B) :
    (R.left B ⊔ S.right A).cost = R.cost + S.cost :=
  Internal.Read.cost_prod R S

theorem cost_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, Nonempty (X j i)]
    {A : ∀ j i, Env (X j i)}
    (R : ∀ j, Read L (A j)) :
    (Finset.univ.sup (fun j => (R j).comap (fun _ x => x j)) :
      Read L (fun i => Env.pi (fun j => A j i))).cost =
        ∑ j, (R j).cost :=
  Internal.Read.cost_pi R

theorem cost_right (A : ∀ i, Env (X i)) (S : Read L B) : (S.right A).cost = S.cost :=
  Internal.Read.cost_right A S

theorem cost_decouple' {S : Read L A} {T : Read L B}
    {R : Read L (fun i => (A i).prod (B i))}
    (hs : S.left B ≤ R) (D : Read L A) (ht : T.right A ≤ R ⊔ D.left B) :
    S.cost + T.cost ≤ R.cost :=
  Internal.Read.cost_decouple' hs D ht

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

end Read

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Cone ProbeCalculus Profile Filter MeasureTheory
open scoped ENNReal Topology

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

theorem LocalModel.bose [Bose] (L : LocalModel B p) : L.BoseLaws := Bose.laws L

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Rate
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Beal

open Filter
open scoped Topology

noncomputable section

namespace Rate

variable (s : Rate)

theorem one_lt_cast_base : (1 : ℝ) < s.base := by exact_mod_cast s.one_lt_base

theorem r_strictMono : StrictMono s.r := by
  intro i j h
  rw [r_eq, r_eq]
  exact zpow_right_strictMono₀ s.one_lt_cast_base h

theorem r_one : s.r 1 = s.base := by rw [r_eq, zpow_one]
theorem r_add (i j) : s.r (i+j) = s.r i * s.r j := by
  simp only [r_eq, zpow_add₀ s.cast_base_pos.ne']
theorem r_neg (i) : s.r (-i) = (s.r i)⁻¹ := by simp only [r_eq, zpow_neg]
theorem r_sub (i j) : s.r (i-j) = s.r i / s.r j := by
  rw [sub_eq_add_neg, r_add, r_neg, div_eq_mul_inv]
theorem r_mul (i j) : s.r (i*j) = s.r i ^ j := by simp only [r_eq, zpow_mul]
theorem r_pow (i) (k : ℕ) : (s.r i) ^ k = s.r (i*k) := by rw [r_mul, zpow_natCast]

theorem log_r (k) : Real.log (s.r k) = k * Real.log (s.r 1) := by
  rw [r_one, r_eq, Real.log_zpow]
theorem log_big' : 10^30 ≤ Real.log (s.r 1) := s.r_one ▸ s.log_big

theorem big : 10^30 < s.r 1 :=
  s.log_big'.trans_lt <|
    (Real.log_le_sub_one_of_pos (s.r_pos 1)).trans_lt (sub_lt_self _ zero_lt_one)

theorem n_pos (k) : 0 < s.n k := by rw [n_eq]; exact pow_pos s.base_pos k

instance instNeZeroNatN (k) : NeZero (s.n k) := ⟨(s.n_pos k).ne'⟩

theorem n_strictMono : StrictMono s.n := by
  intro i j h
  rw [n_eq, n_eq]
  exact Nat.pow_lt_pow_right s.one_lt_base h

theorem exists_lt_base (k : ℕ) : ∃ s : Rate, k < s.base := by
  have h : Tendsto (fun b : ℕ => Real.log b) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨b,hk,h1,h2⟩ := ((eventually_gt_atTop k).and
    ((eventually_gt_atTop 1).and (h.eventually (eventually_ge_atTop (10^30))))).exists
  exact ⟨⟨b, h1, h2, _, fun _ => rfl, _, fun _ => rfl⟩, hk⟩

instance instNonempty : Nonempty Rate := by obtain ⟨s,_⟩ := exists_lt_base 0; exact ⟨s⟩

instance instNoMaxOrder : NoMaxOrder Rate := ⟨fun s => exists_lt_base s.base⟩

theorem tendsto_base : Tendsto base atTop atTop :=
  _root_.Filter.tendsto_atTop.mpr fun k => by
    obtain ⟨s,h⟩ := exists_lt_base k
    exact (eventually_ge_atTop s).mono fun _ ht => le_trans h.le ht

theorem tendsto_atTop {k : ℤ} (h : 0 < k) :
    Tendsto (fun s : Rate => s.r k) atTop atTop := by
  have h₁ : 1 ≤ k := Int.add_one_le_iff.mpr h
  exact tendsto_atTop_mono (fun s => s.r_one.ge.trans (s.r_strictMono.monotone h₁))
    (tendsto_natCast_atTop_atTop.comp tendsto_base)

theorem tendsto_zero {k : ℤ} (h : k < 0) :
    Tendsto (fun s : Rate => s.r k) atTop (𝓝 0) := by
  have t := tendsto_inv_atTop_zero.comp (Rate.tendsto_atTop (neg_pos.mpr h))
  simpa only [Function.comp_def, Rate.r_neg, inv_inv] using t

theorem big_r (x : ℝ) : ∀ᶠ s : Rate in atTop, x ≤ s.r 1 :=
  (Rate.tendsto_atTop zero_lt_one).eventually (eventually_ge_atTop x)

theorem small {x : ℝ} (h : 0 < x) : ∀ᶠ s : Rate in atTop, s.r (-1) ≤ x :=
  (Rate.tendsto_zero (neg_neg_of_pos zero_lt_one)).eventually (ge_mem_nhds h)

end Rate

end

end OAI.NumberTheory.Beal

namespace OAI.NumberTheory.Beal.Rate

open Lean Qq Mathlib.Meta.Positivity

/-- Positivity on rate powers. -/
@[positivity Rate.r _ _, Rate.n _ _]
meta def evalRate : PositivityExt where
  eval {u α} _ inst e :=
    match inst with
    | none => pure .none
    | some _ => match u, α, e with
      | 0, ~q(ℝ), ~q(Rate.r $s $k) => do
        assertInstancesCommute
        return .positive q(Rate.r_pos $s $k)
      | 0, ~q(ℕ), ~q(Rate.n $s $k) => do
        assertInstancesCommute
        return .positive q(Rate.n_pos $s $k)
      | _, _, _ => pure .none

end OAI.NumberTheory.Beal.Rate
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
-- module Solutions.OAIQ852BL.Beal_Calibration_LatticeApproximation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ArchApprox
open NumberField Module Filter
open scoped ComplexConjugate Topology

variable {K : Type*} [Field K] [NumberField K]

lemma exists_coeff (v : (K →+* ℂ) → ℂ) :
    ∃ a : Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ, ∀ σ : K →+* ℂ,
      ∑ i, a i * σ (RingOfIntegers.basis K i) = (v σ + conj (v (star σ))) / 2 := by
  let z := (canonicalEmbedding.latticeBasis K).repr v
  have hv (σ : K →+* ℂ) :
      ∑ i, z i * σ (RingOfIntegers.basis K i) = v σ := by
    have h := congrFun ((canonicalEmbedding.latticeBasis K).sum_repr v) σ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      canonicalEmbedding.latticeBasis_apply, integralBasis_apply] at h
    exact h
  refine ⟨fun i => (z i).re, fun σ => ?_⟩
  rw [← hv σ, ← hv (star σ), map_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.re_eq_add_conj, add_div, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
    map_mul, add_div]
  simp

lemma rounding :
    ∃ C : ℝ, ∀ v : (K →+* ℂ) → ℂ, (∀ σ, v (star σ) = conj (v σ)) →
      ∃ x : 𝓞 K, ∀ σ : K →+* ℂ, ‖σ x - v σ‖ ≤ C := by
  refine ⟨∑ σ : K →+* ℂ, ∑ i, ‖σ (RingOfIntegers.basis K i)‖, fun v hv => ?_⟩
  obtain ⟨a, ha⟩ := exists_coeff v
  simp only [hv, starRingEnd_self_apply, add_self_div_two] at ha
  refine ⟨∑ i, ⌊a i⌋ • RingOfIntegers.basis K i, fun σ => ?_⟩
  apply le_trans _ (Finset.single_le_sum
    (f := fun σ : K →+* ℂ => ∑ i, ‖σ (RingOfIntegers.basis K i)‖)
    (fun _ _ => by positivity) (Finset.mem_univ σ))
  let f := σ.comp (algebraMap (𝓞 K) K)
  change ‖f _ - v σ‖ ≤ _
  rw [map_sum, ← ha, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  change ‖f _ - _ * f (RingOfIntegers.basis K i)‖ ≤ _
  rw [map_zsmul, zsmul_eq_mul, ← sub_mul, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (a i)],
    by linarith [Int.floor_le (a i)]⟩

lemma approximate (v : (K →+* ℂ) → ℂ) (hv : ∀ σ, v (star σ) = conj (v σ)) :
    ∃ x : ℕ → 𝓞 K, ∀ σ : K →+* ℂ,
      Tendsto (fun n : ℕ => (n : ℂ)⁻¹ * σ (x n)) atTop (𝓝 (v σ)) := by
  obtain ⟨C, h⟩ := rounding (K := K)
  choose x hx using fun n : ℕ => h (fun σ => n * v σ) (by simp [hv])
  refine ⟨x, fun σ => tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (.of_forall (fun _ => norm_nonneg _)) ?_
      (tendsto_const_nhds.div_atTop (a := C) tendsto_natCast_atTop_atTop))⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀' (by positivity), ← Complex.norm_natCast, ← norm_mul, mul_sub,
    mul_inv_cancel_left₀ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)]
  exact hx n σ

end OAI.NumberTheory.Beal.ArchApprox
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_MoveBounds
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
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

lemma pure_h_sum :
    ∑ i, (Act.pure s U t).h i = Fintype.card (XCoord s.m) * U + 2 * t := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [Act.pure, xOnly, pureH]

lemma mix_h_sum :
    ∑ i, (Act.mix s U t v).h i = Fintype.card (XCoord s.m) * U + 2 * t := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [Act.mix, flagH]
  ring

lemma neg_h (i : Letter s.m) :
    (Act.neg s U t T).h i = -(Act.pure s U t).h i := by
  rcases i with ((i|i)|i)
  · rfl
  · rfl
  · exact (neg_zero).symm

lemma idle_pred (w : ℝ) : (idleVol (K := K) (m := m) w).pred = 0 := by
  unfold Vol.pred
  change ∑ i : Letter m, 0 * _ = _
  simp

end Act

end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_MoveCosts
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open Matrix NumberField Real Module Filter
open Spectral OAI.NumberTheory.Transcendence.Arith
open scoped Topology ComplexOrder BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

namespace GS

/-!
## Orthogonalization with a given order of rows
-/
section Gram

variable {i j : Type*} [Fintype i] [Fintype j]

omit [Fintype i] in
lemma norm_gram_apply (A : Matrix i j ℂ) (x : i) :
    ‖gram A x x‖ = ∑ y, ‖A x y‖ ^ 2 := by
  have : gram A x x = Complex.ofReal (∑ y, ‖A x y‖ ^ 2) := by
    simp [gram, Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [this, Complex.norm_real, Real.norm_of_nonneg]
  positivity

omit [Fintype i] in
lemma gram_rows (A : Matrix i j ℂ) {k : Type*} (f : k → i) :
    gram (A.submatrix f id) = (gram A).submatrix f f := rfl

lemma gram_mul {k : Type*} (L : Matrix k i ℂ) (A : Matrix i j ℂ) :
    gram (L * A) = L * gram A * Lᴴ := by
  simp [gram, Matrix.mul_assoc]

lemma gram_pos [DecidableEq i] {A : Matrix i i ℂ} (h : IsUnit A) :
    (gram A).PosDef := by
  simpa [gram] using PosDef.one.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit h)

lemma det_gram_mul {L : Matrix i i ℂ} [DecidableEq i] (h : L.det = 1)
    (A : Matrix i j ℂ) :
    (gram (L * A)).det = (gram A).det := by
  simp [gram_mul, h]

lemma vol_zero [DecidableEq i] {A : Matrix i i ℂ} (h : A.det = 1) :
    vol A = 0 := by
  simp [vol, gram, h]

lemma orth_exists {r : i → ℕ} {A : Matrix i j ℂ} (hr : Function.Injective r)
    (ha : (gram A).PosDef) : Nonempty (Orth r A) := by
  let := LinearOrder.lift' r hr
  let : LocallyFiniteOrderBot i :=
    ⟨fun x => {y | y < x}, fun x => {y | y ≤ x}, by simp, by simp⟩
  let M := LDL.lowerInv ha
  have hd : (∏ x, M x x) ≠ 0 := by
    rw [← M.det_of_isLowerTriangular (fun _ _ h => LDL.lowerInv_triangular ha h)]
    exact (isUnit_iff_isUnit_det M |>.mp (isUnit_of_invertible M)).ne_zero
  let D := diagonal fun x => (M x x)⁻¹
  refine ⟨hr, ha, D * M, ?_, ?_, ?_⟩
  · intro x
    rw [diagonal_mul, inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mp hd x (Finset.mem_univ _))]
  · intro x y h
    rw [diagonal_mul, show M x y = 0 from LDL.lowerInv_triangular ha h, mul_zero]
  · intro x y h
    rw [Matrix.mul_assoc, gram_mul, gram_mul, ← LDL.diag_eq_lowerInv_conj]
    simp [D, LDL.diag, h]

namespace Orth
variable {r : i → ℕ} {A : Matrix i j ℂ} (O : Orth r A)

lemma det [DecidableEq i] : O.L.det = 1 := by
  let := LinearOrder.lift' r O.inj
  rw [det_of_isLowerTriangular _ (fun _ _ h => O.tri h)]
  simp [O.diag]

lemma nz (x : i) : 0 < ‖gram (O.L * A) x x‖ := by
  classical
  have u : IsUnit O.L := by
    rw [isUnit_iff_isUnit_det, O.det]
    exact isUnit_one
  rw [gram_mul]
  exact norm_pos_iff.mpr
    (O.pos.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit u)).diag_pos.ne'

lemma norm (x : i) :
    ∑ y, ‖(O.L * A) x y‖ ^ 2 = exp (2 * O.len x) := by
  rw [len, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), exp_log (O.nz x), norm_gram_apply]

lemma total [DecidableEq i] :
    ∑ x, O.len x = vol A := by
  simp_rw [len]
  rw [← Finset.sum_div, vol, ← det_gram_mul O.det]
  let := LinearOrder.lift' r O.inj
  rw [det_of_isLowerTriangular (gram (O.L * A)) (fun _ _ h => O.off (ne_of_lt h)), norm_prod,
    log_prod (fun x _ => (O.nz x).ne')]

/-- Sum of lengths over an initial segment. -/
lemma initial {k : Type*} [Fintype k] [DecidableEq k] (f : k → i)
    (hf : Function.Injective f)
    (h : ∀ x y, y ∉ Set.range f → r (f x) < r y) :
    ∑ x, O.len (f x) = vol (A.submatrix f id) := by
  have H : O.L.submatrix f f * A.submatrix f id = (O.L * A).submatrix f id := by
    ext x z
    rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_of_injective _ hf _ _ ?_ (fun _ => rfl)
    intro y hy
    rw [O.tri (h x y hy), zero_mul]
  let W : Orth (r ∘ f) (A.submatrix f id) := {
    inj := O.inj.comp hf
    pos := O.pos.submatrix hf
    L := O.L.submatrix f f
    diag _ := O.diag _
    tri := O.tri
    off := by intro x y hxy; rw [H]; exact O.off (hf.ne hxy) }
  rw [← W.total]
  simp [len, W, H, gram_rows]

end Orth
end Gram

/-!
## Lift lengths on the X alphabet to the full alphabet

The matrix has blocks `[A cA; 0 I]` where `c=0` in pure and negative moves
and `c=1` in the mixed move. We can process the X rows first even if
depths are negative (in that case `c=0`); the Z rows simply need projection
off the X row space. So given an orthogonalization for A, we build a
certificate (`exists_lift`) by block formulas. There is a toll, negligible
as the Z column log-scale w goes to −∞ and zero if `c=0`.
-/
section MoveLift

variable {r : Coord m → ℕ} {A : Matrix (Coord m) (Coord m) ℂ}

section
variable (w c : ℝ)

lemma exp_toll : exp (2 * toll w c) = 1 + c ^ 2 * exp (2 * w) := by
  rw [toll, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), exp_log]
  positivity

lemma corr_norm :
    (corr w c) ^ 2 + (corr w c * c + 1) ^ 2 * exp (2 * w)
      = exp (2 * (w - toll w c)) := by
  rw [mul_sub, exp_sub, exp_toll, corr]
  field_simp
  ring

variable (O : Orth r A)

lemma liftedL_mul (ha : A.det = 1) :
    liftedL w c O * fromBlocks A (c • A) 0 1 =
      fromBlocks (O.L * A) (c • (O.L * A)) (corr w c • 1) ((corr w c * c + 1) • 1) := by
  simp [liftedL, fromBlocks_multiply, nonsing_inv_mul _ (ha.symm ▸ isUnit_one),
    add_smul, mul_smul]
  exact smul_comm _ _ _

lemma norm_lifted (ha : A.det = 1) (i : Letter m) :
    ∑ j, ‖(liftedL w c O * (fromBlocks A (c • A) 0 1 : Matrix (Letter m) (Letter m) ℂ)) i j‖ ^ 2 *
      exp (2 * Act.logScale w j) = exp (2 * lengths w c O i) := by
  rw [liftedL_mul w c O ha, Fintype.sum_sum_type]
  cases i with
  | inl i =>
    simp [Act.logScale, lengths, mul_pow, -Fintype.sum_sum_type]
    rw [← Finset.sum_mul, ← Finset.mul_sum, O.norm, mul_add, exp_add, exp_toll]
    ring
  | inr i =>
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simpa [Act.logScale, lengths, -Complex.ofReal_add, -Complex.ofReal_mul]
        using corr_norm w c
    all_goals intro j _ h; simp [Ne.symm h]

lemma total_lifted (ha : A.det = 1) :
    ∑ i, lengths w c O i = ∑ i : Letter m, Act.logScale w i := by
  rw [Fintype.sum_sum_type (f := Act.logScale w), Fintype.sum_sum_type]
  simp [Act.logScale, lengths, -Fintype.sum_sum_type, Finset.sum_add_distrib, O.total,
    vol_zero ha]

lemma tri_lifted {h : Coord m → ℝ}
    (hr : ∀ i j, r j < r i → h i ≤ h j)
    (hc : c ≠ 0 → ∀ j, 0 ≤ h j)
    (i j : Letter m) (hne : liftedL w c O i j ≠ 0) :
    i = j ∨ liftedRank r j < liftedRank r i ∧ Sum.elim h (fun _ => 0) i ≤
      Sum.elim h (fun _ => 0) j := by
  rcases i with i | i <;> rcases j with j | j
  · rcases lt_trichotomy (r j) (r i) with e | e | e
    · exact Or.inr ⟨e, hr i j e⟩
    · rw [O.inj e]; exact Or.inl rfl
    · exact (hne (O.tri e)).elim
  · exact (hne rfl).elim
  · right
    refine ⟨Nat.lt_succ_of_le (Finset.le_sup (f := r) (Finset.mem_univ j)), hc ?_ j⟩
    intro hz
    exact hne (by simp [liftedL, corr, hz])
  · left
    simpa [liftedL, one_apply] using hne

end

lemma exists_lift (a : Act K m) (w c : ℝ) (h : Coord m → ℝ) (r : Coord m → ℕ)
    (M : (K →+* ℂ) → Matrix (Coord m) (Coord m) ℂ) (P : (K →+* ℂ) → ℝ)
    (hmat : ∀ σ : K →+* ℂ, a.mat.map (fun x => σ x) =
      fromBlocks (M σ) (c • M σ) 0 1)
    (hdet : ∀ σ, (M σ).det = 1)
    (hh : a.h = Sum.elim h (fun _ => 0))
    (hc : c ≠ 0 → ∀ j, 0 ≤ h j)
    (hi : Function.Injective r)
    (hr : ∀ i j, r j < r i → h i ≤ h j)
    (hpred : ∀ σ (O : Orth r (M σ)), ∑ i, h i * O.len i = P σ) :
    ∃ V : a.Vol w, V.pred = (∑ σ, P σ) + Module.finrank ℚ K * (∑ i, h i) * toll w c := by
  let O (σ) : Orth r (M σ) :=
    (orth_exists hi (gram_pos (by rw [isUnit_iff_isUnit_det, hdet]; exact isUnit_one))).some
  let V : a.Vol w := {
    len σ := lengths w c (O σ)
    lo σ := liftedL w c (O σ)
    rank := liftedRank r
    diag σ i := by cases i <;> simp [liftedL, (O σ).diag]
    tri σ i j hne := hh.symm ▸ tri_lifted w c (O σ) hr hc i j hne
    norm_sq σ i := by rw [hmat]; exact (norm_lifted w c (O σ) (hdet σ) i).le
    total σ := total_lifted w c (O σ) (hdet σ) }
  refine ⟨V, ?_⟩
  unfold Act.Vol.pred
  rw [Fintype.sum_sum_type, hh]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [V, lengths, Sum.elim_inl, mul_add, Finset.sum_add_distrib, hpred, ← Finset.sum_mul]
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul, ← Finset.mul_sum]

lemma front_lt (i : XCoord m) (j : Fin 2) : front (.inl i) < front (m := m) (.inr j) :=
  lt_of_lt_of_le (Fintype.equivFin _ i).isLt (Nat.le_add_right _ _)

lemma front_injective : Function.Injective (front (m := m)) := by
  rintro (i | i) (j | j) h
  · exact congrArg _ ((Fintype.equivFin _).injective (Fin.ext h))
  · exact (front_lt i j).ne h |>.elim
  · exact (front_lt j i).ne' h |>.elim
  · exact congrArg _ (Fin.ext (Nat.add_left_cancel h))

lemma back_lt (i : XCoord m) (j : Fin 2) : back (m := m) (.inr j) < back (.inl i) :=
  lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)

lemma back_injective : Function.Injective (back (m := m)) := by
  rintro (i | i) (j | j) h
  · exact congrArg _ ((Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h)))
  · exact (back_lt i j).ne' h |>.elim
  · exact (back_lt j i).ne h |>.elim
  · exact congrArg _ (Fin.ext h)

omit [NumberField K] in
lemma det_map (M : Matrix (Coord m) (Coord m) (𝓞 K)) (hd : M.det = 1) (σ : K →+* ℂ) :
    (M.map (emb σ)).det = 1 :=
  ((emb σ).map_det M).symm.trans (hd ▸ _root_.map_one (emb σ))

lemma lift_xOnly (M : Matrix (Coord m) (Coord m) (𝓞 K))
    (h : Coord m → ℝ) (w : ℝ) (r : Coord m → ℕ) (P : (K →+* ℂ) → ℝ)
    (hdet : M.det = 1) (hi : Function.Injective r)
    (hr : ∀ i j, r j < r i → h i ≤ h j)
    (hpred : ∀ σ (O : Orth r (M.map (emb σ))), ∑ i, h i * O.len i = P σ) :
    ∃ V : (Act.xOnly M h).Vol w, V.pred = ∑ σ, P σ := by
  have hmat (σ : K →+* ℂ) : (Act.xOnly M h).mat.map (emb σ) =
      fromBlocks (M.map (emb σ)) ((0 : ℝ) • M.map (emb σ)) 0 1 := by
    ext (i | i) (j | j) <;> simp [Act.xOnly, one_apply, apply_ite (emb σ)]
  simpa using exists_lift (Act.xOnly M h) w 0 h r (fun σ => M.map (emb σ)) P
    hmat (det_map M hdet) rfl (by simp) hi hr hpred

end MoveLift

/-!
## Volumes via graph metric

Cipher rows `C = [I, -L]` and `Y = [0, I]`. The residual `proj` of Y after
eliminating C has Gram matrix inverse to the graph metric Xi. This gives
volume formulas for appending a flag row to C.
-/
section MoveGraph

variable (s : Input K) (σ : K →+* ℂ)

lemma sum_localJ :
    ∑ σ, localJ s σ = Module.finrank ℚ K * s.j := by
  rw [← Fintype.card_mul_expect, Embeddings.card]; rfl

lemma xi_eq : s.Xi σ = 1 + (linear s σ)ᴴ * linear s σ := rfl

lemma xi_pos : (s.Xi σ).PosDef :=
  .add_posSemidef .one (posSemidef_conjTranspose_mul_self (linear s σ))

lemma xi_ne : (s.Xi σ).det ≠ 0 := (xi_pos s σ).det_pos.ne'

lemma det_gram_C : (gram (C s σ)).det = (s.Xi σ).det := by
  simp [C, gram, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
  exact det_one_add_mul_comm _ _

lemma vol_C : vol (C s σ) = localJ s σ := by rw [vol, det_gram_C]; rfl

lemma rows_cipher :
    (cipher s).map (emb σ) = fromRows (C s σ) (Y s) := by
  ext (i | i) (j | j) <;> simp [cipher, C, Y, linear, one_apply, apply_ite (emb σ)]

lemma proj_eq :
    proj s σ = fromCols (H s σ) (s.Xi σ)⁻¹ := by
  have d : 1 - H s σ * linear s σ = (s.Xi σ)⁻¹ := by
    rw [H, Matrix.mul_assoc, sub_eq_iff_eq_add, ← mul_one_add,
      ← xi_eq, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (xi_ne s σ))]
  rw [← d]
  ext i (j | j) <;> simp [proj, Y, C, sub_eq_add_neg]

lemma orth_proj : proj s σ * (C s σ)ᴴ = 0 := by
  simp [proj_eq, C, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, H]

lemma gram_proj : gram (proj s σ) = (s.Xi σ)⁻¹ := by
  rw [gram]
  nth_rw 2 [proj]
  rw [conjTranspose_add, conjTranspose_mul, Matrix.mul_add, ← Matrix.mul_assoc _ (C s σ)ᴴ,
    orth_proj]
  simp [proj_eq, Y, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]

lemma vol_proj : vol (proj s σ) = -localJ s σ := by
  simp [vol, gram_proj, localJ, neg_div]

lemma det_gram_rows {i : Type*} [Fintype i] [DecidableEq i] (F : Matrix i (Fin 2) ℂ) :
    (gram (fromRows (C s σ) (F * Y s))).det =
      (s.Xi σ).det * (F * (s.Xi σ)⁻¹ * Fᴴ).det := by
  let L : Matrix (XCoord s.m ⊕ i) (XCoord s.m ⊕ i) ℂ :=
    fromBlocks 1 0 (F * H s σ) 1
  have hd : L.det = 1 := by simp [L]
  have he : L * fromRows (C s σ) (F * Y s) = fromRows (C s σ) (F * proj s σ) := by
    simp [L, fromBlocks_mul_fromRows, proj, Matrix.mul_add, Matrix.mul_assoc, add_comm]
  rw [← det_gram_mul hd, he, gram, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul_fromCols, show F * proj s σ * (C s σ)ᴴ = 0 by
      rw [Matrix.mul_assoc, orth_proj, Matrix.mul_zero],
    det_fromBlocks_zero₂₁, ← gram, det_gram_C, ← gram, gram_mul, gram_proj]

end MoveGraph

/-!
## Costs for pure and mixed moves

Use `Orth.initial` on the relevant prefixes of A: cipher rows
(`head_len`) and cipher-plus-flag rows (`seg_len`).
-/
section MoveForward

variable (s : Input K)

lemma head_len (σ : K →+* ℂ) {A : Matrix (Coord s.m) (Coord s.m) ℂ}
    (O : Orth front A) (h : A.submatrix Sum.inl id = C s σ) :
    ∑ i, O.len (.inl i) = localJ s σ := by
  rw [O.initial Sum.inl Sum.inl_injective, h, vol_C]
  rintro i (j | j) hj
  · exact (hj ⟨_, rfl⟩).elim
  exact front_lt i j

lemma exists_pure (U t : ℝ) (htu : t ≤ U) (w : ℝ) :
    ∃ V : (Act.pure s U t).Vol w, V.pred = (U - t) * finrank ℚ K * s.j := by
  rw [mul_assoc, ← sum_localJ, Finset.mul_sum]
  refine lift_xOnly _ _ w front _ (cipher_det s) front_injective ?_ ?_
  · rintro (i | i) (j | j) h
    · exact le_rfl
    · exact (front_lt i j).not_gt h |>.elim
    · exact htu
    · exact le_rfl
  · intro σ O
    have h := O.total
    rw [vol_zero (det_map _ (cipher_det s) σ), Fintype.sum_sum_type] at h
    rw [Fintype.sum_sum_type]
    simp only [pureH, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum,
      ← head_len s σ O (by rw [rows_cipher]; rfl)]
    linear_combination t * h

variable (v : FinPlace K) (σ : K →+* ℂ)

lemma basisA_det : (basisA s v σ).det = 1 := det_map _ (cipherFlag_det s v) σ

lemma basisA_head : (basisA s v σ).submatrix Sum.inl id = C s σ := by
  ext i (j | j) <;> simp [basisA, cipherFlag, C, linear, one_apply, apply_ite (emb σ)]

theorem seg_injective : Function.Injective (@seg m) :=
  Function.injective_id.sumMap (Function.injective_of_subsingleton _)

theorem seg_lt (i : XCoord m ⊕ Unit) (j : Coord m) (h : j ∉ Set.range seg) :
    front (seg i) < front j := by
  obtain j | j := j
  · exact (h ⟨.inl j, rfl⟩).elim
  obtain i | i := i
  · exact front_lt i j
  fin_cases j
  · exact (h ⟨.inr (), rfl⟩).elim
  exact Nat.lt_succ_self _

lemma seg_rows : (basisA s v σ).submatrix seg id =
    fromRows (C s σ) (flg s v * Y s) := by
  ext (i | _) j
  · exact congrFun (congrFun (basisA_head s v σ) i) j
  · obtain j | j := j <;>
      simp [basisA, cipherFlag, seg, Y, flg, α]

lemma seg_det :
    (gram ((basisA s v σ).submatrix seg id)).det =
      (s.Xi σ).det * ((α s v ᵥ* (s.Xi σ)⁻¹) ⬝ᵥ α s v) := by
  rw [seg_rows, det_gram_rows, det_unique (n := Unit)]
  simp only [flg, α, Matrix.mul_apply, vecMul, dotProduct, of_apply, conjTranspose_apply,
    star_intCast]

lemma seg_len (O : Orth front (basisA s v σ)) :
    (∑ i, O.len (.inl i)) + O.len (.inr 0) =
      localJ s σ / 2 + (s.flag v).fee (s.Xi σ) := by
  have hlen := O.initial seg seg_injective seg_lt
  rw [Fintype.sum_sum_type, Fintype.sum_unique (fun i : Unit => _), vol, seg_det] at hlen
  have ne : (gram ((basisA s v σ).submatrix seg id)).det ≠ 0 :=
    (O.pos.submatrix seg_injective).det_pos.ne'
  rw [seg_det, mul_ne_zero_iff] at ne
  refine hlen.trans ?_
  rw [norm_mul, log_mul (norm_ne_zero_iff.mpr ne.1) (norm_ne_zero_iff.mpr ne.2), localJ]
  unfold α
  simp only [Flag.fee]
  ring

lemma pred_flag (U t : ℝ) (O : Orth front (basisA s v σ)) :
    ∑ i, flagH s U t v i * O.len i =
      (U - t) * localJ s σ + (s.flag v).w * (s.flag v).fee (s.Xi σ) := by
  have h := O.total
  rw [vol_zero (basisA_det s v σ), Fintype.sum_sum_type, Fin.sum_univ_two] at h
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [flagH, Sum.elim_inl, Sum.elim_inr, cons_val_zero, cons_val_one, ← Finset.mul_sum]
  linear_combination
    (t - (s.flag v).w / 2) * h +
    (U - t - (s.flag v).w / 2) * head_len s σ O (basisA_head s v σ) +
    (s.flag v).w * seg_len s v σ O

lemma flagH_front {U t : ℝ} (h : t + (s.flag v).w / 2 ≤ U)
    (i j : Coord s.m) (hij : front j < front i) :
    flagH s U t v i ≤ flagH s U t v j := by
  have hh : t - (s.flag v).w / 2 ≤ t + (s.flag v).w / 2 := by
    linarith only [(s.flag v).w_nonneg]
  rcases i with i | i <;> rcases j with j | j
  · exact le_rfl
  · exact (front_lt i j).not_gt hij |>.elim
  · fin_cases i
    · exact h
    · exact hh.trans h
  · have : j < i := Nat.lt_of_add_lt_add_left hij
    have hi : i = 1 := by omega
    have hj : j = 0 := by omega
    rw [hi, hj]
    exact hh

lemma exists_mix (U t : ℝ) (ht : 0 ≤ t - (s.flag v).w / 2)
    (hu : t + (s.flag v).w / 2 ≤ U) (w : ℝ) :
    ∃ V : (Act.mix s U t v).Vol w,
      V.pred = (U - t) * finrank ℚ K * s.j + finrank ℚ K * (s.flag v).w * s.S v +
        finrank ℚ K * (∑ i, flagH s U t v i) * toll w 1 := by
  have hS : ∑ σ, (s.flag v).fee (s.Xi σ) = finrank ℚ K * s.S v := by
    rw [← Fintype.card_mul_expect, Embeddings.card]; rfl
  rw [mul_assoc (U - t), mul_comm _ (s.flag v).w, mul_assoc (s.flag v).w, ← hS,
    ← sum_localJ, Finset.mul_sum, Finset.mul_sum (a := (s.flag v).w),
    ← Finset.sum_add_distrib]
  refine exists_lift _ w 1 _ front (basisA s v) _ ?_ (basisA_det s v) rfl ?_ front_injective
    (flagH_front s v hu) (fun σ => pred_flag s v σ U t)
  · intro σ
    change (Act.mix s U t v).mat.map (emb σ) = _
    ext (i | i) (j | j) <;> simp [Act.mix, basisA, one_apply, apply_ite (emb σ)]
  · exact fun _ i => (Act.mix_h_mem s v ht hu (.inl i)).1

lemma tendsto_toll : Tendsto (fun D : ℕ => toll (-2 * log D) 1) atTop (𝓝 0) := by
  have h := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' := h.const_mul_atTop_of_neg (show (-2 : ℝ) < 0 by norm_num)
  have h'' := tendsto_exp_atBot.comp (h'.const_mul_atBot (show (0 : ℝ) < 2 by norm_num))
  simpa [toll, Function.comp_def] using ((h''.const_add 1).log (by simp)).div_const 2

lemma eventually_mix (U t ε : ℝ) (ht : 0 ≤ t - (s.flag v).w / 2)
    (hu : t + (s.flag v).w / 2 ≤ U) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∃ V : (Act.mix s U t v).Vol (-2 * log D),
      V.pred ≤ (U - t) * finrank ℚ K * s.j + finrank ℚ K * (s.flag v).w * s.S v + ε := by
  filter_upwards [(tendsto_toll.const_mul
      (finrank ℚ K * ∑ i, flagH s U t v i)).eventually
        (ge_mem_nhds (a := ε) (by simpa using he))] with D hD
  obtain ⟨V, hV⟩ := exists_mix s v U t ht hu (-2 * log D)
  exact ⟨V, hV.trans_le (by gcongr)⟩

end MoveForward

/-!
## Negative move

Use the two padded rows to facilitate a unimodular completion. The
initial segment (`sent`) is now the pair `n Y + [B I] C`.
Choose B by archimedean lattice rounding so that this pair approximates
n times the projected rows (`approx_sent`); the identity block is
acceptable because the two padded rows have coefficient zero in the
projection matrix H.
-/
section MoveBackward

variable (s : Input K)

variable (n : ℕ) (B : Matrix (Fin 2) (Fin s.m) (𝓞 K))

variable (σ : K →+* ℂ)

lemma sent_eq :
    sent s n B σ = (n : ℂ) • Y s + fromCols (B.map (emb σ)) 1 * C s σ := by
  rw [sent, backward, Matrix.map_mul, rows_cipher]
  rw [fromBlocks_map, fromBlocks_mul_fromRows, fromCols_map,
    Matrix.map_smulₛₗ _ (emb σ) _ (by simp), map_natCast,
    Matrix.map_one (n := Fin 2) _ (by simp) (by simp), Matrix.smul_mul, Matrix.one_mul]
  exact (add_comm _ _)

lemma sent_pos : (gram (sent s n B σ)).PosDef := by
  rw [sent, gram_rows]
  apply PosDef.submatrix _ Sum.inr_injective
  apply gram_pos
  rw [isUnit_iff_isUnit_det, det_map _ (backward_det s n B)]
  exact isUnit_one

lemma pred_negative (U t : ℝ) (O : Orth back ((backward s n B).map (emb σ))) :
    ∑ i, pureH s (-U) (-t) i * O.len i = (U - t) * vol (sent s n B σ) := by
  have h := O.total
  rw [vol_zero (det_map _ (backward_det s n B) σ), Fintype.sum_sum_type] at h
  rw [sent, ← O.initial Sum.inr Sum.inr_injective, Fintype.sum_sum_type]
  · simp only [pureH, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
    linear_combination -U * h
  · rintro i (j | j) hj
    · exact back_lt j i
    · exact (hj ⟨j, rfl⟩).elim

lemma H_star :
    H s (star σ) = (H s σ).map conj := by
  have hL : linear s (star σ) = (linear s σ).map conj := rfl
  have hX : s.Xi (star σ) = (s.Xi σ).map conj := by
    rw [xi_eq, xi_eq, hL, Matrix.map_add _ (by simp),
      Matrix.map_one _ (by simp) (by simp), Matrix.map_mul, conjTranspose_map conj (fun _ => rfl)]
  have hI : (s.Xi (star σ))⁻¹ = ((s.Xi σ)⁻¹).map conj := by
    apply Matrix.inv_eq_left_inv
    rw [hX, ← Matrix.map_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (xi_ne s σ)),
      Matrix.map_one _ (by simp) (by simp)]
  rw [H, H, hL, hI, Matrix.map_mul, conjTranspose_map conj (fun _ => rfl)]

lemma H_dummy (i j : Fin 2) : H s σ i (.inr j) = 0 := by
  simp [H, Matrix.mul_apply, linear, s.Ldummy]

lemma approx_sent :
    ∃ b : ℕ → Matrix (Fin 2) (Fin s.m) (𝓞 K), ∀ σ,
      Tendsto (fun n : ℕ => (n : ℂ)⁻¹ • sent s n (b n) σ) atTop (𝓝 (proj s σ)) := by
  choose x hx using fun i j =>
    ArchApprox.approximate (fun σ => H s σ i (.inl j)) (fun σ => by rw [H_star]; rfl)
  let b (n : ℕ) := Matrix.of (fun i j => x i j n)
  refine ⟨b, fun σ => ?_⟩
  have h : Tendsto (fun n : ℕ => (n : ℂ)⁻¹ • fromCols ((b n).map (emb σ)) 1)
      atTop (𝓝 (H s σ)) := by
    refine tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr ?_)
    rintro (j | j)
    · exact hx i j σ
    · simp only [H_dummy, Matrix.smul_apply, fromCols_apply_inr, smul_eq_mul]
      have ht : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv₀_cobounded.comp tendsto_natCast_atTop_cobounded
      simpa only [zero_mul] using ht.mul_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
  have hc : Continuous (fun M : Matrix _ _ ℂ => Y s + M * C s σ) :=
    continuous_const.add (continuous_id.matrix_mul continuous_const)
  refine ((hc.tendsto _).comp h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, sent_eq, smul_add]
  rw [inv_smul_smul₀ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0), Matrix.smul_mul]

lemma continuousAt_vol {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i]
    {A : Matrix i j ℂ} (h : (gram A).det ≠ 0) : ContinuousAt vol A := by
  have hc : Continuous (fun M : Matrix i j ℂ => ‖(gram M).det‖) :=
    (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).matrix_det.norm
  exact (hc.continuousAt.log (norm_ne_zero_iff.mpr h)).div_const _

lemma vol_smul {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i]
    {A : Matrix i j ℂ} (h : (gram A).det ≠ 0) (z : ℂ) (hz : z ≠ 0) :
    vol (z • A) = vol A + Fintype.card i * log ‖z‖ := by
  rw [vol, gram, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    det_smul, ← gram, norm_mul, norm_pow, norm_mul, norm_star, ← sq,
    log_mul (pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz)))
      (norm_ne_zero_iff.mpr h), log_pow, log_pow, vol]
  push_cast
  ring

lemma exists_sent_le (u ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ B,
      ∑ σ, u * vol (sent s n B σ) ≤
        u * finrank ℚ K * (2 * log n - s.j) + ε := by
  obtain ⟨b, hb⟩ := approx_sent s
  have ht (σ) : Tendsto (fun n : ℕ => vol (sent s n (b n) σ) - 2 * log n)
      atTop (𝓝 (-localJ s σ)) := by
    rw [← vol_proj]
    have hne : (gram (proj s σ)).det ≠ 0 := by
      rw [gram_proj, det_nonsing_inv]
      simp [xi_ne]
    refine ((continuousAt_vol hne).tendsto.comp (hb σ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Function.comp_apply,
      vol_smul (sent_pos s n (b n) σ).det_pos.ne' _
        (inv_ne_zero (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0))]
    simp [sub_eq_add_neg]
  have hsum := (tendsto_finsetSum Finset.univ (fun σ _ => ht σ)).const_mul u
  obtain ⟨n, hn, hk⟩ := ((eventually_gt_atTop 0).and
    (hsum.eventually (ge_mem_nhds (lt_add_of_pos_right _ he)))).exists
  refine ⟨n, hn, b n, ?_⟩
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, sum_localJ, Finset.sum_const,
    Finset.card_univ, Embeddings.card, nsmul_eq_mul] at hk
  rw [← Finset.mul_sum]
  linear_combination hk

lemma exists_neg (U t ε : ℝ) (htu : t ≤ U) (he : 0 < ε) :
    ∃ T : Trans s, ∀ w, ∃ V : (Act.neg s U t T).Vol w,
      V.pred ≤ (U - t) * finrank ℚ K * (2 * log T.N - s.j) + ε := by
  obtain ⟨n, hn, B, hB⟩ := exists_sent_le s (U - t) ε he
  refine ⟨negativeMove s n B hn, fun w => ?_⟩
  have hr (i j) (h : back j < back i) : pureH s (-U) (-t) i ≤ pureH s (-U) (-t) j := by
    rcases i with i | i <;> rcases j with j | j
    · exact le_rfl
    · exact neg_le_neg htu
    · exact (back_lt j i).not_gt h |>.elim
    · exact le_rfl
  obtain ⟨V, hV⟩ := lift_xOnly _ _ w _ _ (backward_det s n B) back_injective hr
    (fun σ => pred_negative s n B σ U t)
  exact ⟨V, hV.trans_le hB⟩

end MoveBackward

end GS

theorem movesAPI (s : Input K) : MovesAPI s where
  pure U t _ := GS.exists_pure s U t
  mix U t v := GS.eventually_mix s v U t
  neg U t ε _ := GS.exists_neg s U t ε

end OAI.NumberTheory.Beal.Calibration
end
end

section
-- module Solutions.OAIQ852BL.Beal_Residue
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField

variable {K : Type*} [Field K] {n : ℕ}

namespace ModO

variable {ι : Type*} [Finite ι]

theorem rep_bound (b : Module.Basis ι ℤ (𝓞 K)) [NeZero n] (x : ModO K n) (i : ι) :
    b.equivFun (rep b x) i ∈ Set.Ico 0 (n : ℤ) := by
  rw [rep, b.equivFun.apply_symm_apply, ZMod.cast_eq_val]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt _)⟩

end ModO
end OAI.NumberTheory.Beal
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

end OAI.NumberTheory.Beal.ProbeCalculus.World
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_Box
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Real NumberField

variable {K J S : Type}

variable [Field K] [Finite S] {r : J → ℝ}

theorem Box.exists_flip (b : Module.Basis S ℤ (𝓞 K)) (j : J) :
    ∃ f : Box S r ≃ Box S r, (∀ x, (f x).val b j = -x.val b j)
      ∧ (∀ x k, k ≠ j → (f x).val b k = x.val b k) := by
  classical
  let g (x : Box S r) : Box S r := fun k =>
    if k.1 = j then ⟨-(x k : ℤ), neg_le_neg (x k).property.2,
      neg_le.mp (x k).property.1⟩ else x k
  have hg : Function.Involutive g := by
    intro x
    funext k
    apply Subtype.ext
    by_cases h : k.1 = j <;> simp [g, h]
  refine ⟨⟨g,g,hg,hg⟩, fun x => ?_, fun x k h => ?_⟩
  · change (g x).val b j = _
    simp [val, g, ← map_neg]
    rfl
  · change (g x).val b k = _
    simp [val, g, h]

open Filter

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Packet_Laws
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Calibration.Tree.Frame.slots_erase _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasTapMod_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.Family.packet_leaf _root_.OAI.NumberTheory.Beal.Width.Family.packet_stage _root_.OAI.NumberTheory.Beal.Width.widen_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
open NumberField
open scoped BigOperators

namespace OAI.NumberTheory.Beal
open Cone WindowPrice

namespace Angle
variable (g : Angle) (D : Band)

lemma leaf_len_le : (g.leaf D).len ≤ D.len + 3 * g.η := by
  have l : 0 < (1 - g.η) / 2 := by linarith [g.small]
  have h : 0 < (1 + g.η) / 2 := by linarith [g.pos]
  rw [Band.len, leaf_hi, leaf_lo, mul_div_mul_comm, Real.log_mul (div_pos h l).ne'
    (div_pos D.hi_pos D.pos).ne', Band.len, add_comm, add_le_add_iff_left]
  apply (Real.log_le_sub_one_of_pos (div_pos h l)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ l]
  nlinarith [g.small, g.pos]

end Angle

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A : Type}

lemma Leaf.width_nonneg (R : Leaf K q) : 0 ≤ R.width := by
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) (by positivity)

namespace Packet
variable (P : Packet K q A) [Fintype A]

lemma marker_pure (a : A) (s : Slot K) (h : ℝ) : (P.marker a s h).Pure := by
  simp [marker, Test.Pure, markerWin, Win.marker]

lemma markers_pure (s : A → Multiset (Slot K)) (h : ℝ) : (P.markers s h).Pure := by
  simp only [markers, Test.Pure, Test.all_sum]
  intro a _
  induction s a using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Test.all_add]
    exact ⟨P.marker_pure a t h, ih⟩

omit [NumberField K] in
lemma taps_taps (B : Matrix A A (𝓞 K)) (h : A → ℝ) (m : ℕ) : (P.taps B h m).Taps := by
  simp [Test.Taps, taps, tap]

lemma markers_add (s t : A → Multiset (Slot K)) (h : ℝ) :
    P.markers (s+t) h = P.markers s h + P.markers t h := by
  simp [markers, Finset.sum_add_distrib]

@[simp] lemma fee_taps (B : Matrix A A (𝓞 K)) (h : A → ℝ) (m : ℕ) :
    (P.taps B h m).fee = 0 :=
  (P.taps_taps B h m).fee_q852

end Packet
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Pack
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
attribute [local instance] Cone.costs

variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ}

variable {L : ι → Series v}
variable {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)} {B : ∀ i j, Env (Y i j)}
variable {I J : Sector}

namespace Read

variable [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)]
variable (R S : ∀ i, Read (L i) (A i))

variable {u}

theorem pack_read [∀ i j, Finite (Y i j)] [∀ i j, AddCommGroup (Y i j)]
    (P : ∀ i, Probe (L i) I (Y i))
    {f : ∀ i j, X i j → Y i j}
    (hf : ∀ᶠ i in u, ∀ᶠ j in v, (A i j).Typed I (f i j)) :
    pack u (fun i => ((P i).read (f i) : Read (L i) (A i))) =
      (Probe.pack u P).read (fun z => f z.1 z.2) :=
  Internal.Read.pack_read P hf

variable {R S}

theorem realizes_pack {b : ∀ i j, Body ((L i).lab j) (X i j)}
    (h : ∀ᶠ i in u, (R i).Realizes (b i)) :
    (pack u R).Realizes (fun z => b z.1 z.2) :=
  Internal.Read.realizes_pack h

end Read
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Radial
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile
open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {a b t : ℝ} {f g : ℝ → ℝ} {s : Set ℝ}

lemma Radial.const_mul (hf : Radial a f) (ht : 0 ≤ t) :
    Radial (t * a) (fun r => t * f r) :=
  hf.map₂ (φ := fun x _ => t * x) hf (measurable_const.mul measurable_fst)
    (fun h _ => mul_le_mul_of_nonneg_left h ht)

lemma Radial.hinge (a b : ℝ) (ht : 0 < t) :
    Radial a (fun r => max a (b - t / r)) := by
  refine ⟨by fun_prop, fun _ _ => le_max_left .., ⟨max a b, ?_⟩, ?_⟩
  · exact fun _ hr => max_le_max_left _ (sub_le_self _ (div_nonneg ht.le hr.le))
  · have h : Tendsto (fun r => t / r) (𝓝[>] (0 : ℝ)) atTop := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop ht
    filter_upwards [h.eventually (eventually_ge_atTop (b - a))] with r hr
    exact max_eq_left (sub_le_comm.mpr hr)

lemma Radial.logIntegrable_sub (hf : Radial a f) (hg : Radial a g)
    (K : ℝ) (hk : ∀ r, 0 < r → |f r - g r| ≤ K / r) :
    Integrable (fun r => f r - g r) logHaar := by
  obtain ⟨l, hl, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hf.near.and hg.near)
  have hi : Integrable ((Ici l).indicator (fun r => K / r)) logHaar := by
    rw [integrable_indicator_iff measurableSet_Ici]
    simpa only [IntegrableOn, div_eq_mul_inv] using (logHaar_integrableOn_Ici_inv hl).const_mul K
  apply hi.mono' (hf.measurable.sub hg.measurable).aestronglyMeasurable
  filter_upwards [logHaar_ae_pos] with r hr
  rw [Pi.sub_apply, Real.norm_eq_abs]
  rcases lt_or_ge r l with hlo|hhi
  · obtain ⟨hf', hg'⟩ := h ⟨hr, hlo⟩
    rw [indicator_of_notMem (show r ∉ Ici l from hlo.not_ge), hf', hg', sub_self, abs_zero]
  · rw [indicator_of_mem (mem_Ici.mpr hhi)]
    exact hk r hr

end OAI.NumberTheory.Beal.Profile
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Laws
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

lemma view_le_win (hf : Radial a f) :
    Z.view c S a f ≤ Z.win c.I S a f := by
  apply (Probe.focus_le_iff c.le (tap_le_win hf)).mpr
  exact (win_res hf c.le).ge

lemma view_le_tap (hf : Radial a f) (h : ∀ r, 0 < r → f r ≤ t) :
    Z.view c S a f ≤ Probe.tap (up t) :=
  (view_le_win hf).trans (win_le_tap hf h)

lemma has_view_mul (hf : Radial a f) (hg : Radial a g) (hh : Radial a h)
    (hI : I ≤ c.I) (hJ : J ≤ c.I) (he : EnergyLe I J c.J f g h)
    {x y : W.Val Z.R}
    (hx : W.Has (Z.win I .id a f) x) (hy : W.Has (Z.win J .id a g) y) :
    W.Has (Z.view c .id a h) (x * y) :=
  has_view_bilin hf hg hh hI hJ he Shape.mul hx hy

lemma has_view_congr (hf : Radial a f) {x d} (hx : Z.Val x d)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ d)
    {y z : W.Val Z.R} (hy : W.Has (Z.view c .id a f) y)
    (hz : W.Typed c.I z) (hz' : W.At (up a) z)
    (hr : ∀ᶠ j in Z.U, ∀ ω, x j ∣ z j ω - y j ω) :
    W.Has (Z.view c .id a f) z := by
  have hy' := (World.has_tap.mp (hy.mono (tap_le_view hf))).2
  rw [← sub_add_cancel z y]
  exact (has_view_of_dvd hf hx he (hz.sub hy.typed) (hz'.sub hy') hr).add hy

/-! ## Capacity and defect -/

lemma win_cap_up (D : Band) :
    (Z.win I .id a (D.up a t)).cap (up a) =
      Asymptotic.const Z.U (I.mass * D.len * (max a t - a)) := by
  rw [win_cap (D.window_up ..), D.integral_up, Shape.card_id, Nat.cast_one, one_mul, mul_assoc]

end OAI.NumberTheory.Beal.ScaledModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Identities
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
attribute [local instance] Cone.costs

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y : ι → Type} {I : Sector} {x : W.Val X}

theorem World.Typed.finite (h : W.Typed I x) : ∀ᶠ i in u, (Set.range (x i)).Finite :=
  Internal.World.Typed.finite h

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus

open Cone Filter NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {K : Type} [Field K] [NumberField K] {c : Cut} {d : ℝ}

namespace World

variable {W : World L} {x : W.Val (fun _ => 𝓞 K)}

theorem HasTapMod.at_exact (hx : W.HasTapMod c d 0 x) (ht : W.Typed c.J x) :
    W.At (up d) x := by
  have hex (i : ι) : ∃ m : ℕ, 0 < m ∧
      ((Set.range (x i)).Finite → Set.InjOn (modO m) (Set.range (x i))) := by
    by_cases h : (Set.range (x i)).Finite
    · obtain ⟨m,hm,hi⟩ := ((eventually_gt_atTop 0).and
        (SectorTap.eventually_injOn_modO h)).exists
      exact ⟨m,hm,fun _ => hi⟩
    · exact ⟨1,one_pos,fun h' => (h h').elim⟩
  choose m hm hi using hex
  have (i : ι) : NeZero (m i) := ⟨(hm i).ne'⟩
  have h := hx.send_exact (fun i => (modO (m i)).toAddMonoidHom)
  refine (at_of_mask c.le (ht.map _) h).of_factors (ht.finite.mono fun i hf w v =>
    hi i hf (Set.mem_range_self w) (Set.mem_range_self v))

theorem hasTapMod_iff_at (ht : W.Typed c.J x) (hf : W.At 0 x) :
    W.HasTapMod c d 0 x ↔ W.At (up d) x :=
  ⟨fun hx => hx.at_exact ht,
   fun ha => hasTapMod_of_at (ht.mono c.le) hf ha (by simp)⟩

end World

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Local
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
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

theorem read_le_tap (hs : s ≤ 0) :
    w.read L D h s ≤ Read.tap (up h) (fun _ => w.x) :=
  w.read_le_tap_top L fun _ hr =>
    add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs (D.mem_pos hr).le)

open MeasureTheory

theorem read_ub_top {a : ℝ} (ha : 0 ≤ a)
    (ht : ∀ r ∈ D, h + s/r ≤ (h' + s'/r) + a) :
    (w.read L D h s).UB (w.read L D h' s')
      (Asymptotic.const L.U (w.cut.J.mass * D.len * a)) := by
  rw [mul_assoc, ← add_zero (D.len * a), ← zero_mul D.width]
  exact w.read_ub_excess L (by simpa using fun _ _ => ha) (by simpa)

theorem read_ub (hh : h' ≤ h) :
    (w.read L D h s).UB (w.read L D h' s)
      (Asymptotic.const L.U (w.cut.J.mass * D.len * (h-h'))) :=
  w.read_ub_top L (sub_nonneg.mpr hh) (fun _ _ => (by ring : _ = _).le)

end WindowPrice.Win

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_System
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.Packet.fee_taps _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice
open Cone OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {κ : ℝ}

namespace System
variable (P : System K) {X : Type} [Finite X] [Nonempty X] {A : Env X} {t : Test K A}

theorem taps (v : FinPlace K) (h : 0 < κ) (ht : t.Taps) :
    (P.W v κ).cost t = P.C.cost t := by
  refine le_antisymm (P.dom v h ht.pure_q852) ?_
  simpa [ht.fee_q852] using P.pf_single_q852 v h ht.pure_q852

end System
end OAI.NumberTheory.Beal.WindowPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_SweepSetup
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Calibration.Tree.Frame.slots_erase _root_.OAI.NumberTheory.Beal.Packet.fee_taps _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData
variable (s : SweepData K q A J)

section
variable [DecidableEq A] [Fintype J]

theorem mem_labels {a : A} {j : J} :
    j ∈ s.labels a ↔ a ∈ (s.reb j).active := by simp [labels]

end

theorem base_le_depth (a : A) : s.base ≤ s.depth a := le_max_left ..

theorem base_le_level (a : A) (j : J) : s.base ≤ s.level a j := le_max_left ..

variable [Fintype A]

variable [DecidableEq A] [Fintype J]

namespace Valid
variable {g : Rate} {s : SweepData K q A J} (hs : s.Valid g)
include hs

theorem base_nonneg : 0 ≤ s.base := hs.base.1

theorem depth_le (a : A) : s.depth a ≤ g.r 12000 :=
  max_le hs.base.2 (hs.depth a)

theorem slots_eq (a : A) :
    s.slots a = ∑ j ∈ s.labels a, {(s.reb j).slot} := by
  rw [hs.slots, labels, Finset.sum_filter]

theorem markers_eq (t : ℝ) :
    s.P.markers s.slots t = ∑ a, ∑ j ∈ s.labels a, s.P.marker a (s.reb j).slot t := by
  unfold Packet.markers
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hs.slots_eq]
  classical
  induction s.labels a using Finset.induction_on with
  | empty => simp
  | @insert j u hj ih => simp [Finset.sum_insert hj, ih]

theorem level_le_depth (a b : A) (j : J) (ha : j ∈ s.labels a)
    (hne : (s.reb j).F a b ≠ 0) : s.level a j ≤ s.depth b :=
  max_le_max_left _ ((hs.rebate j).tri a ((s.mem_labels).mp ha) b hne)

theorem level_le (a : A) (j : J) (ha : j ∈ s.labels a) :
    s.level a j ≤ g.r 12000 := by
  have h := (hs.rebate j).inv
  rw [mul_eq_one_comm, ← (hs.rebate j).factor, mul_assoc] at h
  have hex : ∃ b, (s.reb j).F a b ≠ 0 := by
    by_contra! hf
    simpa [Matrix.mul_apply, hf] using Matrix.ext_iff.mpr h a a
  obtain ⟨b, hb⟩ := hex
  exact (hs.level_le_depth a b j ha hb).trans (hs.depth_le b)

end Valid
end SweepData
end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Residue_Norm
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open NumberField Module

namespace OAI.NumberTheory.Beal.ModO

variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*} [Fintype ι]

theorem repConstant_nonneg (b : Basis ι ℤ (𝓞 K)) : 0 ≤ repConstant b := by
  unfold repConstant
  positivity

theorem norm_le (b : Basis ι ℤ (𝓞 K)) (x : 𝓞 K) (σ : K →+* ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hx : ∀ i, |(b.equivFun x i : ℝ)| ≤ M) :
    ‖σ x‖ ≤ repConstant b * M := by
  trans (∑ i, ‖σ (b i)‖) * M
  · rw [← b.sum_repr x, Finset.sum_mul]
    simp only [map_sum]
    refine norm_sum_le_of_le _ (fun i _ => ?_)
    simp
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun τ : K →+* ℂ => ∑ i, ‖τ (b i)‖)
        (fun _ _ => by positivity) (Finset.mem_univ σ)) hM

theorem norm_rep_le {n : ℕ} [NeZero n] (b : Basis ι ℤ (𝓞 K))
    (x : ModO K n) (σ : K →+* ℂ) :
    ‖σ (rep b x)‖ ≤ repConstant b * n := by
  refine norm_le _ _ _ (Nat.cast_nonneg _) (fun i => ?_)
  obtain ⟨h₁, h₂⟩ := rep_bound b x i
  rw [abs_of_nonneg (Int.cast_nonneg h₁)]
  exact_mod_cast h₂.le

end OAI.NumberTheory.Beal.ModO
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_SweepPrime
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.down_modO _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.Jets.reduce_modO _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

open OAI.NumberTheory.Transcendence.Arith Filter

namespace Sweep

variable {g : Rate} {v : FinPlace K}

theorem PrimeOK.hi (hp : PrimeOK g v) :
    exp (g.r 70000) ≤ exp (-(g.r 70000)) * v.resPrime.val := by
  have : exp (g.r 70000) = exp (-(g.r 70000)) * exp (2 * g.r 70000) := by
    rw [← exp_add]
    congr 1
    ring
  rw [this]
  gcongr
  exact hp.large

private theorem place_exists (K : Type) [Field K] [NumberField K]
    {x : ℝ} (hx : 1 ≤ x) :
    ∃ v : FinPlace K, x < v.resPrime.val ∧ (v.resPrime.val : ℝ) ≤ 2 * x := by
  obtain ⟨p, hp, p₁, p₂⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊
    (Nat.floor_pos.mpr hx).ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv⟩ : PPlace K p := Classical.ofNonempty
  refine ⟨v, ?_⟩
  rw [hv]
  have h0 : 0 ≤ x := zero_le_one.trans hx
  refine ⟨(Nat.floor_lt h0).mp p₁, ?_⟩
  trans 2 * (⌊x⌋₊ : ℝ)
  · exact_mod_cast p₂
  · gcongr
    exact Nat.floor_le h0

private theorem scale_gap (g : Rate) : 6 * g.r 70000 ≤ g.r 490000 := by
  calc
    _ ≤ g.r 1 * g.r 70000 := by gcongr; exact (by norm_num : (6 : ℝ) ≤ 10^30).trans g.big.le
    _ = g.r (1 + 70000) := (g.r_add ..).symm
    _ ≤ _ := g.r_strictMono.monotone (by decide)

theorem prime_exists (K : Type) [Field K] [NumberField K] (N : ℕ) :
    ∀ᶠ g : Rate in atTop, ∃ v : FinPlace K, N < v.resPrime.val ∧ PrimeOK g v := by
  let C := ModO.repConstant (RingOfIntegers.basis K)
  have ht : Tendsto (fun g : Rate => exp (2 * g.r 70000)) atTop atTop :=
    tendsto_exp_atTop.comp ((Rate.tendsto_atTop (by norm_num)).const_mul_atTop (by norm_num))
  filter_upwards [ht.eventually (eventually_ge_atTop (N : ℝ)),
    ht.eventually (eventually_ge_atTop (4 * C))] with g hg hc
  obtain ⟨v, hv, hv'⟩ := place_exists K
    (show 1 ≤ exp (2 * g.r 70000) from one_le_exp_iff.mpr (by positivity))
  refine ⟨v, Nat.cast_lt.mp (hg.trans_lt hv), hv.le, fun σ z => ?_⟩
  have : NeZero v.resPrime.val := ⟨v.resPrime.property.ne_zero⟩
  calc
    _ ≤ C * ((v.resPrime.val ^ 2 : ℕ) : ℝ) := ModO.norm_rep_le ..
    _ ≤ C * (2 * exp (2 * g.r 70000)) ^ 2 := by
      rw [Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hv' _) (ModO.repConstant_nonneg _)
    _ = (4 * C) * exp (2 * g.r 70000) ^ 2 := by ring
    _ ≤ exp (2 * g.r 70000) * exp (2 * g.r 70000) ^ 2 :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = exp (6 * g.r 70000) := by rw [sq, ← exp_add, ← exp_add]; congr 1; ring
    _ ≤ exp (g.r 490000) := exp_le_exp.mpr (scale_gap g)

end Sweep
end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Residue
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open NumberField Cone Filter Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {I J : Sector}
variable {K : Type} [Field K] [NumberField K] {N : ℕ} [NeZero N]

local notation "Res" I:arg => Probe L I (fun _ => ModO K N)
local notation "OVal" W:arg => World.Val W (fun _ => 𝓞 K)

theorem Probe.ScalarStable.focus {P : Res J} (h : P.ScalarStable) (hle : J ≤ I) :
    (P.focus I 0).ScalarStable := by
  intro c
  rw [pull_focus _ _ _ hle]
  exact focus_mono hle (h c)

namespace World
variable {P Q : Probe L I (fun _ => ModO K N)} {x y : W.Val (fun _ => 𝓞 K)}

theorem HasResidue.add (hx : W.HasResidue P x) (hy : W.HasResidue P y) :
    W.HasResidue P (x + y) := by
  simp only [HasResidue, Pi.add_apply, map_add]
  exact Has.add hx hy

theorem HasResidue.neg (hx : W.HasResidue P x) :
    W.HasResidue P (-x) := by
  simp only [HasResidue, Pi.neg_apply, map_neg]
  exact Has.neg hx

theorem HasResidue.sub (hx : W.HasResidue P x) (hy : W.HasResidue P y) :
    W.HasResidue P (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem HasResidue.smul (hx : W.HasResidue P x) (h : P.ScalarStable) (a : 𝓞 K) :
    W.HasResidue P (a • x) := by
  simp only [HasResidue, Pi.smul_apply, smul_eq_mul, map_mul]
  exact (has_pull.mp (Has.mono hx (h (modO N a)))).2

theorem hasResidue_sum {A : Type*} {x : A → (OVal W)} {s : Finset A}
    (h : ∀ a ∈ s, W.HasResidue P (x a)) :
    W.HasResidue P (∑ a ∈ s, x a) := by
  simp only [HasResidue, Finset.sum_apply, map_sum]
  exact (has_sum h).congr (.of_forall fun _ => funext fun _ => by simp only [Finset.sum_apply])

theorem hasResidue_pointwise_sum {A : Type*} {x : A → (OVal W)} {s : Finset A}
    (h : ∀ a ∈ s, W.HasResidue P (x a)) :
    W.HasResidue P (fun i w => ∑ a ∈ s, x a i w) := by
  simpa only [← Finset.sum_apply] using hasResidue_sum h

theorem hasResidue_mulVec {A B : Type*} [Fintype B] (hp : P.ScalarStable)
    (M : Matrix A B (𝓞 K)) (z : ∀ _ : ι, W.Ω → B → 𝓞 K) (a : A)
    (hz : ∀ b, M a b ≠ 0 → W.HasResidue P (fun i w => z i w b)) :
    W.HasResidue P (fun i w => (M *ᵥ z i w) a) := by
  refine hasResidue_pointwise_sum (x := fun b i w => M a b * z i w b) fun b _ => ?_
  by_cases h : M a b = 0
  · simp only [h, zero_mul]
    exact hasResidue_zero
  · exact (hz b h).smul hp _

theorem hasResidue_focus {P : Res J} (hle : J ≤ I)
    (ht : W.Typed J x) :
    W.HasResidue (P.focus I 0) x ↔ W.HasResidue P x := by
  have h := has_res (x := fun i w => modO N (x i w)) (P := P.focus I 0) hle
  rw [Probe.res_focus _ _ hle, and_iff_right (ht.map _)] at h
  exact h.symm

theorem HasTapMod.hasResidue {c : Cut} {d : ℝ} {m : ℕ} {P : Res c.J}
    (hx : W.HasTapMod c d m x) (hd : N ∣ m) (hp : P ≤ Probe.tap (up d)) :
    W.HasResidue (P.focus c.I 0) x :=
  (hx.dvd hd).send_mod.mono (Probe.focus_mono c.le hp)

theorem HasTapMod.hasResidue_exact {c : Cut} {d : ℝ} {P : Res c.J}
    (hx : W.HasTapMod c d 0 x) (hp : P ≤ Probe.tap (up d)) :
    W.HasResidue (P.focus c.I 0) x :=
  hx.hasResidue (dvd_zero _) hp

end World

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_SweepProtocol
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

variable [Fintype A] (s : SweepData K q A J) (n : Noise K)

theorem noise_typed {Y : Type} (f : (Fin q × A → n.α) → Y) :
    (s.noise n).Typed s.P.angle.mid f :=
  fun _ _ h => congrArg f (funext fun ia => h ia le_rfl)

theorem context_typed {Y : Type} (f : s.Assign n → Y) :
    (s.context n).Typed s.P.angle.all f :=
  fun _ _ h => congrArg f (Prod.ext (s.P.typed id h.1)
    ((s.noise_typed n id).mono s.P.angle.mid_le h.2))

end SweepData
end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_SweepInstantiate
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

open Sweep OAI.NumberTheory.Transcendence.Arith Filter

variable {g : Rate} {v : FinPlace K}

/-- We can insist on an unramified prime. -/
theorem prime_unramified (K : Type) [Field K] [NumberField K] :
    ∀ᶠ g in atTop, ∃ v : FinPlace K, v.abv (discr K) = 1 ∧ PrimeOK g v := by
  have h : ∀ᶠ v : FinPlace K in cofinite, v.abv (discr K) = 1 :=
    Place.eventually_iff_fin.mp (Place.eventually_one
      (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  have hb := (eventually_cofinite.mp h).image (fun v => v.resPrime.val)
  obtain ⟨N, hN⟩ := hb.bddAbove
  filter_upwards [prime_exists K N] with g hg
  obtain ⟨v, hv, hp⟩ := hg
  exact ⟨v, of_not_not fun h' => hv.not_ge (hN ⟨v, h', rfl⟩), hp⟩

theorem span_simple (hp : PrimeOK g v) :
    (span g).hi ≤ v.resPrime.val * (span g).lo := by
  rw [mul_comm]
  exact hp.hi

variable [Fintype A] [DecidableEq A] [Fintype J]
variable {s : SweepData K q A J}

theorem Valid.slot_le (hs : s.Valid g) (j : J) :
    (s.reb j).slot.band ≤ span g :=
  Band.le_iff.mpr ⟨hs.freq_lo j, hs.freq_hi j⟩

theorem Valid.spacious (hs : s.Valid g) : 4 * g.r 12000 ≤ s.top := by
  rw [hs.top]
  calc
    _ ≤ g.r 1 * g.r 12000 := by
      gcongr
      exact (by norm_num : (4 : ℝ) ≤ 10^30).trans g.big.le
    _ ≤ g.r 200000 := by rw [← g.r_add]; exact g.r_strictMono.monotone (by decide)

theorem Valid.base_le_top (hs : s.Valid g) : s.base ≤ s.top := by
  rw [hs.top]
  exact hs.base.2.trans (g.r_strictMono.monotone (by decide))

theorem Valid.mix_norm (hs : s.Valid g) (hp : PrimeOK g v)
    (σ : K →+* ℂ) (i : Fin q) (y : s.Assign (tile v)) (a : A) :
    ‖σ (s.mix (tile v) i y a)‖ ≤
      exp (2 * (s.P.leaf a).width + (g.r 10 + 1)) := by
  set M := 2 * (s.P.leaf a).width + g.r 10
  have h : g.r 490000 ≤ M := by
    unfold M
    linarith [(hs.width a).1, g.r_pos 490000, g.r_pos 10]
  change ‖σ ((s.output i y.1 a : K) + ((tile v).vec i y.2 a : K))‖ ≤ _
  rw [map_add, ← add_assoc]
  refine (norm_add_le ..).trans ((add_le_add ((hs.tame a).output ..)
    ((hp.small ..).trans (exp_le_exp.mpr h))).trans ?_)
  change exp M + exp M ≤ exp (M + 1)
  rw [exp_add M 1, ← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)]) (exp_pos M).le

end SweepData
end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_SweepNoise
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.down_modO _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.Jets.reduce_modO _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.Packet.fee_taps _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.Family.packet_leaf _root_.OAI.NumberTheory.Beal.Width.Family.packet_stage _root_.OAI.NumberTheory.Beal.Width.widen_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

open OAI.NumberTheory.Transcendence.Arith Sweep SectorTap Filter

variable [Fintype A] [DecidableEq A] [Fintype J]
variable {s : SweepData K q A J} {g : Rate}
variable {ι : Type} {u : Ultrafilter ι} [Fact (¬ CountableInterFilter u.toFilter)]
variable (L : Series u) {v : FinPlace K}

omit [DecidableEq A] [Fintype J] [Fact (¬ CountableInterFilter u.toFilter)] in
private theorem basal_supply (n : Noise K) {f : s.Assign n → 𝓞 K} :
    Read.tapMod s.P.angle.cut s.base 0 f ≤ s.jointBasal n L := by
  refine (Read.tapMod_le_tap (s.context_typed n f)).trans (Read.le_iff.mpr ?_)
  intro W y hy
  rw [jointBasal, World.sees_tap] at hy
  exact World.sees_tap.mpr ⟨hy.1, hy.2.map (fun _ => f)⟩

attribute [local instance] resPrime_ne

private theorem testPrice (hs : s.Valid g) (hp : PrimeOK g v)
    (d R : ℝ) (hd : g.r 10 + 1 ≤ d) (hdr : d ≤ R) (hr : 2 * g.r 510000 ≤ R)
    (hEnt : SweepEntropy K d) :
    s.NoiseBound (tile v) L (d^2) (d * g.r 12000 * R * exp (-d/4)) where
  taps h i a := by
    rw [noisy, World.sees_finset_sup_q852] at h
    obtain ⟨_, ha⟩ := World.sees_finset_sup_q852.mp (h.2 i (Finset.mem_univ _))
    exact ((World.sees_tapMod (s.context_typed _ _)).mp (ha a (Finset.mem_univ _))).2
  bound := by
    let e := d * g.r 12000 * R * exp (-d/4)
    have he : s.entropy (d^2) e =
        ∑ _i : Fin q, (s.P.angle.ω *
          (∑ a, (s.depth a - s.base) * (s.vol a + d^2)) + Fintype.card A * e) := by
      simp [entropy, mul_add, mul_assoc]
    rw [he, map_sum]
    let B (i : Fin q) : s.OnBoth (tile v) L := Finset.univ.sup fun a =>
      Read.tapMod s.P.angle.cut s.base 0 (fun y => s.mix (tile v) i y a)
    refine (Read.bound_finset_sup (S := B) ?_).mono le_rfl
      (Finset.sup_le fun _ _ => Finset.sup_le fun _ _ => basal_supply L _)
    intro i _
    rw [← s.P.angle.mass_mid]
    refine hEnt L (residual hs) (c := s.P.angle.cut) ?_
      hs.base_nonneg hs.base.2 (fun a => ⟨s.base_le_depth a, hs.depth_le a⟩)
      hdr ?_ _ (fun _ => s.context_typed _ _) ?_
    · change s.P.angle.all.hi - s.P.angle.all.lo ≤ 2
      linarith only [s.P.angle.all_hi, s.P.angle.all_lo]
    · intro a
      obtain ⟨ha, hb⟩ := hs.width a
      constructor
      · linarith only [ha, g.r_pos 490000]
      · linarith only [hb, hr]
    · exact fun σ a x => (hs.mix_norm hp σ i x a).trans
        (exp_le_exp.mpr (add_le_add le_rfl hd))

private theorem hundred (g : Rate) : 100 ≤ g.r 1 :=
  (by norm_num : (100 : ℝ) ≤ 10^30).trans g.big.le

private theorem twice (g : Rate) (k : ℤ) : 2 * g.r k ≤ g.r (1 + k) := by
  rw [g.r_add]
  gcongr
  exact (by norm_num : (2 : ℝ) ≤ 100).trans (hundred g)

private theorem slack (g : Rate) : g.r 10 + 1 ≤ g.r 11 := by
  refine le_trans ?_ (twice g 10)
  rw [two_mul, add_le_add_iff_left, ← g.r_zero]
  exact g.r_strictMono.monotone (by decide)

/-- Exponential slack fee is minute. -/
private theorem tiny (g : Rate) : exp (-g.r 11 / 4) ≤ g.r (-3_000_000_000) := by
  rw [← le_log_iff_exp_le (g.r_pos _), g.log_r]
  norm_num
  have h : 12_000_000_000 * log (g.r 1) ≤ g.r 10 * g.r 1 := by
    grw [log_le_self (g.r_pos _).le]
    gcongr
    exact (by norm_num : (12_000_000_000 : ℝ) ≤ 10^30).trans
      (g.big.le.trans (g.r_strictMono.monotone (by decide)))
  rw [← g.r_add, show (10 : ℤ) + 1 = 11 from rfl] at h
  linarith only [h]

private theorem budget (hs : s.Valid g) (hK : (finrank ℚ K : ℝ) ≤ g.r 1) :
    s.error g ((g.r 11)^2)
        (g.r 11 * g.r 12000 * g.r 510001 * exp (-g.r 11 / 4)) ≤
      g.r 7500 := by
  have h : g.r 7000 + g.r 7000 + g.r 7000 + g.r 7000 ≤ g.r 7500 := by
    rw [show ∀ x : ℝ, x + x + x + x = 2 * (2 * x) from fun _ => by ring]
    grw [twice, twice]
    exact g.r_strictMono.monotone (by decide)
  refine le_trans (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) h
  · grw [hK]
    simp only [← g.r_add]
    exact g.r_strictMono.monotone (by decide)
  · grw [show g.r (-9_000_000) ≤ g.r 6000 from g.r_strictMono.monotone (by decide)]
    rw [← two_mul]
    grw [twice]
    rw [g.r_pow, ← g.r_add]
    exact g.r_strictMono.monotone (by decide)
  · rw [hs.angle, hs.top]
    have h8 : 8 ≤ g.r 1 := (by norm_num : (8 : ℝ) ≤ 100).trans (hundred g)
    grw [sub_le_self _ hs.base_nonneg, h8, Nat.cast_le.mpr hs.count]
    simp only [Rate.cast_n, ← g.r_add]
    exact g.r_strictMono.monotone (by decide)
  · rw [s.P.angle.omega_eq, hs.angle, div_div_eq_mul_div]
    grw [tiny, hundred g]
    rw [Rate.r_pow]
    simp only [← g.r_add, ← g.r_sub]
    exact g.r_strictMono.monotone (by decide)

/-- Eventual noise estimate from sweep entropy inequality. -/
theorem noiseEstimate (K : Type) [Field K] [NumberField K]
    (hEnt : ∀ᶠ d in atTop, SweepEntropy K d) :
    ∀ᶠ g in atTop, NoiseEstimate K g := by
  filter_upwards [Rate.big_r (finrank ℚ K),
    (Rate.tendsto_atTop (by decide : (0 : ℤ) < 11)).eventually hEnt] with g hK hent
  intro q A J _ _ _ s hs v hp ι u _ L
  exact ⟨_, _, sq_nonneg _, budget hs hK,
    testPrice L hs hp _ _ (slack g) (g.r_strictMono.monotone (by decide)) (twice g 510000) hent⟩

end SweepData
end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_SweepBookkeeping
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Packet.fee_taps _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.Family.packet_leaf _root_.OAI.NumberTheory.Beal.Width.Family.packet_stage _root_.OAI.NumberTheory.Beal.Width.widen_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData
variable [Fintype A] [DecidableEq A] [Fintype J]
variable {s : SweepData K q A J} {g : Rate}

private theorem pred_split :
    s.pred = (𝔼 a, s.h a * s.vol a) + 𝔼 a, s.bandTerm a := by
  rw [pred, ← Finset.expect_add_distrib]
  simp only [vol, bandTerm, band, labels, Finset.sum_filter]

private theorem leafCost_eq (hs : s.Valid g) :
    s.leafCost = q * s.P.angle.ω * ∑ a, s.leafTerm a := by
  unfold leafCost leafTerm vol
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [hs.total, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Embeddings.card]
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr hs.q_pos
  have he : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  simp only [← Finset.mul_sum, Leaf.width, ← Finset.sum_div]
  field_simp

omit [Fintype A] in
private theorem band_bound
    (ht : s.base ≤ s.top)
    (hL : ∀ D : Band, (s.P.angle.leaf D).len ≤ D.len + 4 * s.P.angle.η)
    (H : ℝ) (a : A) :
    s.markerTerm a + s.padTerm H a - s.rewardTerm H a ≤
      s.bandTerm a + Fintype.card J * (8 * s.P.angle.η * (s.top - s.base)) := by
  unfold markerTerm padTerm rewardTerm bandTerm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (s.labels a).card_le_univ)
    (mul_nonneg (mul_nonneg (by norm_num) s.P.angle.pos.le) (sub_nonneg.mpr ht))))
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hw := mul_le_mul_of_nonneg_right (hL (s.band j)) (sub_nonneg.mpr ht)
  have hf := mul_le_mul_of_nonneg_left
    (show (s.reb j).f a ≤ s.level a j from le_max_right ..) (s.band j).len_pos.le
  linear_combination 2 * hw + 2 * hf

private theorem vol_bound (hs : s.Valid g) (a : A) :
    s.vol a ≤ finrank ℚ K * g.r 600000 := by
  unfold vol
  refine (Finset.sum_le_sum fun σ _ => (hs.len σ a).2).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul, le_refl]

omit [Fintype A] [DecidableEq A] [Fintype J] in
private theorem depth_id (s : SweepData K q A J) (a : A) :
    s.depth a = s.h a + max (s.base - s.h a) 0 := by
  unfold depth
  rw [add_max, add_sub_cancel, add_zero]

private theorem leaf_bound (hs : s.Valid g) (a : A) (c : ℝ) :
    s.leafTerm a + (s.depth a - s.base) * (s.vol a + c) ≤
      (s.h a * s.vol a + max (s.base - s.h a) 0 * (finrank ℚ K * g.r 600000)) +
        (s.depth a - s.base) * c := by
  have h := mul_le_mul_of_nonneg_left (vol_bound hs a) (le_max_right (s.base - s.h a) 0)
  rw [leafTerm, depth_id]
  linear_combination h

variable [Nonempty A]

private theorem depth_mean (hs : s.Valid g) :
    (𝔼 a, (s.depth a - s.base)) ≤ g.r 6000 + g.r (-9_000_000) := by
  simp only [depth_id, Finset.expect_sub_distrib, Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty]
  linear_combination hs.mean + hs.tail

private theorem cost_norm (hs : s.Valid g) (H c e : ℝ) :
    (s.leafCost + s.markerCost + s.entropy c e + s.padding H - s.reward H) /
        (q * s.P.angle.ω * Fintype.card A) =
      ((𝔼 a, (s.leafTerm a + (s.depth a - s.base) * (s.vol a + c))) +
        (𝔼 a, (s.markerTerm a + s.padTerm H a - s.rewardTerm H a))) +
      e / s.P.angle.ω := by
  rw [leafCost_eq hs]
  unfold markerCost markerTerm entropy padding padTerm reward rewardTerm
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr hs.q_pos
  have hω := s.P.angle.omega_pos
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  suffices ∀ q w n l m c p r : ℝ, 0 < q → 0 < w → 0 < n →
      (q*w*l + 2*q*w*m + (q*(w*c) + q*n*e) + q*w*p - q*w*r)/(q*w*n) =
        (l+c)/n + (2*m+p-r)/n + e/w from
    this _ _ _ _ _ _ _ _ hq hω (by positivity)
  intros
  field_simp
  ring

/-- Bill the dither inequality. -/
theorem dither_testPrice (hs : s.Valid g)
    (ht : s.base ≤ s.top)
    (hL : ∀ D : Band, (s.P.angle.leaf D).len ≤ D.len + 4 * s.P.angle.η)
    {c e H cost : ℝ} (hc : 0 ≤ c)
    (hd : cost + s.reward H ≤ s.leafCost + s.markerCost + s.entropy c e + s.padding H) :
    cost / (q * s.P.angle.ω * Fintype.card A) ≤
      s.pred +
      (g.r (-9_000_000) * (finrank ℚ K * g.r 600000) +
        (g.r 6000 + g.r (-9_000_000)) * c +
        Fintype.card J * (8 * s.P.angle.η * (s.top - s.base)) +
        e / s.P.angle.ω) := by
  have hω := s.P.angle.omega_pos
  refine (div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr hd) (by positivity)).trans ?_
  rw [cost_norm hs, pred_split]
  refine le_trans (add_le_add (add_le_add
    (Finset.expect_le_expect (fun a _ => leaf_bound hs a c))
    (Finset.expect_le_expect (fun a _ => band_bound ht hL H a))) le_rfl) ?_
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib,
    ← Finset.expect_mul, ← Finset.expect_mul]
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  grw [hs.tail, depth_mean hs]
  exact le_of_eq (by abel)

end SweepData
end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Tuples
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}

section Prod

variable {X Y : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {z : W.Val (fun i => X i × Y i)}

theorem World.sees_prod {R : Read L A} {S : Read L B} :
    W.Sees (R.prod S) z ↔ W.Sees R (fun i w => (z i w).1) ∧ W.Sees S (fun i w => (z i w).2) := by
  rw [Read.prod, sees_sup, sees_left_q852, sees_right_q852]
  constructor
  · exact fun h => ⟨h.1.2, h.2.2⟩
  · rintro ⟨h, k⟩
    have hz := assigns_prod (z := z) |>.mpr ⟨h.assigns, k.assigns⟩
    exact ⟨⟨hz, h⟩, ⟨hz, k⟩⟩

theorem Read.prod_cost (R : Read L A) (S : Read L B) :
    (R.prod S).cost = R.cost + S.cost :=
  cost_prod R S

theorem Read.prod_tap_id (a : Plane) :
    (tap a (fun _ => id) : Read L A).prod (tap a (fun _ => id) : Read L B) =
      tap a (fun _ => id) := by
  refine Read.ext fun W z hz => ?_
  rw [World.sees_prod, World.sees_tap, World.sees_tap, World.sees_tap]
  constructor
  · exact fun h => ⟨hz, h.1.2.pair h.2.2⟩
  · intro h
    obtain ⟨h₁, h₂⟩ := World.assigns_prod.mp hz
    exact ⟨⟨h₁, h.2.map (fun _ => Prod.fst)⟩, ⟨h₂, h.2.map (fun _ => Prod.snd)⟩⟩

end Prod
section Pi

variable {κ : Type} [Fintype κ] {X : κ → ι → Type}
variable [∀ j i, Finite (X j i)] [∀ j i, Nonempty (X j i)]
variable {A : ∀ j i, Env (X j i)}

theorem World.sees_pi {R : ∀ j, Read L (A j)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Sees (Read.pi R) x ↔ ∀ j, W.Sees (R j) (fun i w => x i w j) := by
  have hloc (j) : ∀ᶠ i in u, (Env.pi (fun j => A j i)).Local (A j i) (fun x => x j) :=
    .of_forall fun _ _ _ _ h => h j
  rw [Read.pi, sees_finset_sup_q852]
  constructor
  · exact fun h j => ((sees_comap (hloc j)).mp (h.2 j (Finset.mem_univ j))).2
  · intro h
    have hx := assigns_pi (x := x) |>.mpr fun j => (h j).assigns
    exact ⟨hx, fun j _ => (sees_comap (hloc j)).mpr ⟨hx, h j⟩⟩

theorem Read.pi_cost (R : ∀ j, Read L (A j)) :
    (pi R).cost = ∑ j, (R j).cost :=
  cost_pi R

theorem Read.pi_tap_id (a : Plane) :
    pi (fun j => (tap a (fun _ => id) : Read L (A j))) = tap a (fun _ => id) := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_pi, World.sees_tap, World.at_pi]
  constructor
  · exact fun h => ⟨hx, fun j => (World.sees_tap.mp (h j)).2⟩
  · exact fun h j => World.sees_tap.mpr ⟨World.assigns_pi.mp hx j, h.2 j⟩

theorem Read.cost_tap_id_pi (a : Plane) :
    (tap a (fun _ => id) : Read L (fun i => Env.pi (fun j => A j i))).cost =
      ∑ j, (tap a (fun _ => id) : Read L (A j)).cost := by
  rw [← pi_tap_id, pi_cost]

end Pi

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Packet_Full
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Packet
open NumberField Cone ProbeCalculus

variable {ι : Type} {u : Ultrafilter ι} (L : Series u)
variable {K : Type} [Field K] {q : ℕ} {A : Type} [Fintype A]

theorem cost_tap_id (P : Packet K q A) {h : ℝ} (hh : 0 ≤ h) :
    (Read.tap (up h) (fun _ => id) : Read L (fun _ => P.env)).cost =
      Asymptotic.const u
        (2 * h * P.angle.ω * ∑ a, Real.log (Fintype.card (P.leaf a).α)) := by
  simp only [env, Read.cost_tap_id_pi,
    Read.cost_tap_id_atom_up_q852 hh, Angle.mass_side, Nat.card_eq_fintype_card]
  simp only [← map_sum, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum, Asymptotic.const_inj]
  ring

end OAI.NumberTheory.Beal.Packet
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_SweepDither
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.down_modO _root_.OAI.NumberTheory.Beal.Jets.reduce_modO _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.Packet.fee_taps _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.Family.packet_leaf _root_.OAI.NumberTheory.Beal.Width.Family.packet_stage _root_.OAI.NumberTheory.Beal.Width.widen_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

variable [Fintype A] [DecidableEq A] [Fintype J]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {s : SweepData K q A J}
variable (n : Noise K) (t : s.Tags L)

namespace Tags

variable {n t} {g : Rate} {c e H : ℝ}
variable {y : W.Val (fun _ => s.Assign n)} {z : W.Val (fun _ => Fin q × A → n.α)}

open ProbeCalculus.World

private theorem sees_encoded (d : A → J → ℝ)
    (hz : W.Assigns (fun _ => s.noise n) z) :
    W.Sees (t.encoded n d) z ↔ ∀ i a, ∀ j ∈ s.labels a,
      W.HasResidue (t.probe j (d a j)) (fun k w => ((s.reb j).C *ᵥ n.vec i (z k w)) a) := by
  have ht (f : (Fin q × A → n.α) → ModO K t.N) :
      ∀ᶠ _k : ι in u, (s.noise n).Typed s.P.angle.mid f :=
    .of_forall fun _ => s.noise_typed ..
  simp only [encoded, sees_finset_sup_q852, hz, true_and, Finset.mem_univ,
    forall_true_left, sees_read (ht _), HasResidue]

omit [NumberField K] [DecidableEq A] in
private theorem hasTapMod_mulVec {cut : Cut} {d : ℝ}
    (M : Matrix A A (𝓞 K)) (v : W.Val (fun _ => A → 𝓞 K)) (a : A)
    (hv : ∀ b, M a b ≠ 0 → W.HasTapMod cut d 0 (fun k w => v k w b)) :
    W.HasTapMod cut d 0 (fun k w => (M *ᵥ v k w) a) := by
  refine hasTapMod_pointwise_sum (x := fun b k w => M a b * v k w b) fun b _ => ?_
  by_cases h : M a b = 0
  · simp only [h, zero_mul]
    exact hasTapMod_zero
  · exact (hv b h).mul_left _

/-- From noisy row taps, we can tap the `C`-rows of noisy outputs
through the tag levels. -/
private theorem tap_C (hs : s.Valid g) (hb : s.NoiseBound n L c e)
    (hy : W.Sees (s.noisy n L) y) (i : Fin q) (a : A) (j : J) (ha : j ∈ s.labels a) :
    W.HasTapMod s.P.angle.cut (s.level a j) 0
      (fun k w => ((s.reb j).C *ᵥ s.mix n i (y k w)) a) := by
  rw [← (hs.rebate j).factor]
  simp only [← mulVec_mulVec]
  refine hasTapMod_mulVec _ (fun k w => s.B *ᵥ s.mix n i (y k w)) a fun b h => ?_
  exact (hb.taps hy i b).mono (hs.level_le_depth a b j ha h)

/-- Markers supply tags through the levels on the `C`-rows of pure outputs,
by linear combination within the active set. -/
private theorem tag_C (hs : s.Valid g) (ht : t.Valid n H)
    {x : W.Val (fun _ => s.P.Assign)} (hx : W.Sees t.markers x)
    (i : Fin q) (a : A) (j : J) (ha : j ∈ s.labels a) {d : ℝ} (hd : d ∈ Set.Icc s.base H) :
    W.HasResidue ((t.probe j d).focus s.P.angle.all 0)
      (fun k w => ((s.reb j).C *ᵥ s.output i (x k w)) a) := by
  refine hasResidue_mulVec ((ht.stable j hd).focus s.P.angle.mid_le)
    _ (fun k w => s.output i (x k w)) a fun b h => ?_
  exact ht.supply hx
    (s.mem_labels.mpr ((hs.rebate j).active_C a (s.mem_labels.mp ha) b h)) hd i

private theorem level_mem (hs : s.Valid g) (hH : g.r 12000 ≤ H)
    (a : A) (j : J) (ha : j ∈ s.labels a) :
    s.level a j ∈ Set.Icc s.base H :=
  ⟨s.base_le_level .., (hs.level_le a j ha).trans hH⟩

/-- Initial reading supplies tags on noise through the levels,
by subtraction of the pure versions. -/
private theorem overlap (hs : s.Valid g) (ht : t.Valid n H)
    (hb : s.NoiseBound n L c e) (hH : g.r 12000 ≤ H) :
    (t.encoded n s.level).right (fun _ => s.P.env) ≤ t.initial n := by
  refine Read.le_iff.mpr fun W y hy => ?_
  refine sees_right_q852.mpr ⟨hy.assigns, ?_⟩
  rw [initial, sees_sup, sees_prod, sees_sup] at hy
  have hz := hy.2.2.assigns
  refine (sees_encoded s.level hz).mpr fun i a j ha => ?_
  have hd := level_mem hs hH a j ha
  have hp := (tap_C hs hb hy.1 i a j ha).hasResidue_exact (ht.ceil j hd)
  simp only [mix, mulVec_add, Pi.add_apply] at hp
  have hw : W.Typed s.P.angle.mid (fun k w => ((s.reb j).C *ᵥ n.vec i (y k w).2) a) :=
    hz.typed (.of_forall fun _ => s.noise_typed n (fun z => ((s.reb j).C *ᵥ n.vec i z) a))
  refine (hasResidue_focus s.P.angle.mid_le hw).mp ?_
  have hm := tag_C hs ht hy.2.1.1 i a j ha hd
  rw [← add_sub_cancel_left (fun k w => ((s.reb j).C *ᵥ s.output i (y k w).1) a)
    (fun k w => ((s.reb j).C *ᵥ n.vec i (y k w).2) a)]
  exact hp.sub hm

/-- Full-level encoding lets us decode all the individual tags. -/
private theorem decode (hs : s.Valid g) (ht : t.Valid n H) (hH : g.r 12000 ≤ H) :
    t.winnings n H ≤ s.noiseTap n L s.base ⊔ t.encoded n (fun _ _ => H) := by
  refine Read.le_iff.mpr fun W z hz => ?_
  have ha := hz.assigns
  rw [sees_sup, noiseTap, sees_tap, sees_encoded _ ha] at hz
  rw [winnings, sees_pi]
  rintro ⟨i, a⟩
  have hia := assigns_pi.mp ha (i, a)
  refine sees_sup.mpr ⟨sees_tap.mpr ⟨hia, hz.1.2.map (fun _ z => z (i, a))⟩,
    sees_finset_sup_q852.mpr ⟨hia, fun j hj => ?_⟩⟩
  refine (sees_read (.of_forall fun _ => Env.typed_atom)).mpr ⟨hia, ?_⟩
  have hd : H ∈ Set.Icc s.base H := ⟨hs.base.2.trans hH, le_rfl⟩
  have h := hasResidue_mulVec (ht.stable j hd) (s.reb j).D
    (fun k w => (s.reb j).C *ᵥ n.vec i (z k w)) a fun b hb =>
      hz.2 i b j (s.mem_labels.mpr ((hs.rebate j).active_D a (s.mem_labels.mp hj) b hb))
  simp only [mulVec_mulVec, (hs.rebate j).inv, one_mulVec] at h
  exact h

/-- Given the noise through all relevant depths, we needn't distinguish
pure and noisy taps. -/
private theorem recover (hs : s.Valid g) (hb : s.NoiseBound n L c e)
    (hH : g.r 12000 ≤ H) :
    (t.markers ⊔ s.raw L).left (fun _ => s.noise n) ≤
      t.initial n ⊔ (s.noiseTap n L H).right (fun _ => s.P.env) := by
  refine Read.le_iff.mpr fun W y hy => sees_left_q852.mpr ⟨hy.assigns, ?_⟩
  rw [initial, sees_sup, sees_sup, sees_prod, sees_sup, sees_right_q852] at hy
  have hx := hy.1.2.1.1.assigns
  refine sees_sup.mpr ⟨hy.1.2.1.1, sees_finset_sup_q852.mpr ⟨hx, fun a _ =>
    sees_finset_sup_q852.mpr ⟨hx, fun i _ => sees_tapMod_of (s.P.typed _) hx ?_⟩⟩⟩
  have hp := (hb.taps hy.1.1 i a).mono (show s.h a ≤ _ from le_max_right ..)
  simp only [mix, mulVec_add, Pi.add_apply] at hp
  let f (z : Fin q × A → n.α) := (s.B *ᵥ n.vec i z) a
  obtain ⟨hz, hz'⟩ := sees_tap.mp hy.2.2
  rw [← add_sub_cancel_right (fun k w => (s.B *ᵥ s.output i (y k w).1) a)
    (fun k w => f (y k w).2)]
  exact hp.sub_q852 (hasTapMod_of_at
    (hz.typed (.of_forall fun _ => (s.noise_typed n f).mono s.P.angle.mid_le))
    (hz.zero.map _) (hz'.map _) (fun _ _ => by simpa using (hs.depth a).trans hH))

private theorem lower (hs : s.Valid g) (ht : t.Valid n H)
    (hb : s.NoiseBound n L c e) (hH : g.r 12000 ≤ H) :
    (t.markers ⊔ s.raw L).cost + (t.winnings n H).cost ≤ (t.padded n H).cost := by
  refine Read.cost_decouple_q852 ?_ (s.noiseTap n L H)
    ((recover hs hb hH).trans (sup_le_sup le_sup_left le_rfl))
  refine Read.le_iff.mpr fun W y hy => sees_right_q852.mpr ⟨hy.assigns, ?_⟩
  rw [padded, initial, sees_sup, sees_sup, sees_prod, sees_right_q852] at hy
  exact (sees_sup.mpr ⟨hy.1.2.2, hy.2.2⟩).mono (decode hs ht hH)

private theorem winnings_cost (ht : t.Valid n H) :
    (t.winnings n H).cost =
      (s.noiseTap n L s.base).cost + Asymptotic.const u (s.reward H) := by
  rw [winnings, Read.pi_cost, noiseTap, noise, Read.cost_tap_id_pi]
  simp only [ht.joint]
  rw [Finset.sum_add_distrib, atomTap, add_right_inj]
  rw [← map_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← mul_assoc, reward]

private theorem padding_ub (hs : s.Valid g) (ht : t.Valid n H) (hH : g.r 12000 ≤ H) :
    (t.encoded n (fun _ _ => H)).UB (t.encoded n s.level) (Asymptotic.const u (s.padding H)) := by
  have hp : s.padding H =
      ∑ _i : Fin q, ∑ a, ∑ j ∈ s.labels a,
        s.P.angle.ω * (2 * (s.band j).len * (H - s.level a j)) := by
    simp [← Finset.mul_sum, padding, mul_assoc]
  rw [hp, map_sum]
  refine Read.ub_finset_sup fun i _ => ?_
  rw [map_sum]
  refine Read.ub_finset_sup fun a _ => ?_
  rw [map_sum]
  refine Read.ub_finset_sup fun j ha => ?_
  exact (Probe.read_ub (.of_forall fun _ => s.noise_typed ..) _ _).weaken
    (ht.defect j (level_mem hs hH a j ha))

private theorem padded_upper (hs : s.Valid g) (ht : t.Valid n H)
    (hb : s.NoiseBound n L c e) (hH : g.r 12000 ≤ H) :
    (t.padded n H).cost ≤ (t.initial n).cost + Asymptotic.const u (s.padding H) := by
  refine (((padding_ub hs ht hH).comap (.of_forall fun _ => Env.local_snd)).sup_left_q852
    (t.initial n)).cost.trans ?_
  exact add_le_add (Read.cost_mono (sup_le le_rfl (overlap hs ht hb hH))) le_rfl

private theorem initial_upper (hs : s.Valid g) (ht : t.Valid n H)
    (hb : s.NoiseBound n L c e) :
    (t.initial n).cost ≤
      (Asymptotic.const u (s.leafCost + s.markerCost) + (s.noiseTap n L s.base).cost)
      + Asymptotic.const u (s.entropy c e) := by
  have hbase : s.jointBasal n L ≤ (t.markers ⊔ s.basal L).prod (s.noiseTap n L s.base) := by
    rw [jointBasal, ← Read.prod_tap_id]
    refine sup_le_sup ?_ le_rfl
    exact Read.comap_mono (.of_forall fun _ => Env.local_fst) le_sup_right
  refine (hb.bound _).trans (add_le_add ?_ le_rfl)
  rw [sup_eq_right.mpr hbase, Read.prod_cost]
  refine add_le_add ((ht.markers _).trans ?_) le_rfl
  rw [sup_idem, map_add, basal, Packet.cost_tap_id _ _ hs.base_nonneg, leafCost]

/-- Dither inequality: the price of markers plus **pure** taps is bounded
using the noisy estimate, less rebates (winnings net of padding). -/
theorem dither (hs : s.Valid g) (ht : t.Valid n H)
    (hb : s.NoiseBound n L c e) (hH : g.r 12000 ≤ H) :
    (t.markers ⊔ s.raw L).cost + Asymptotic.const u (s.reward H) ≤
      Asymptotic.const u (s.leafCost + s.markerCost + s.entropy c e + s.padding H) := by
  have h := (lower hs ht hb hH).trans <|
    (padded_upper hs ht hb hH).trans (add_le_add (initial_upper hs ht hb) le_rfl)
  rw [winnings_cost ht] at h
  rw [map_add, map_add _ _ (s.entropy c e)]
  linear_combination (norm := (abel_nf; exact le_rfl)) h

end Tags
end SweepData
end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_SweepReduction
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.Family.packet_leaf _root_.OAI.NumberTheory.Beal.Width.Family.packet_stage _root_.OAI.NumberTheory.Beal.Width.widen_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

open WindowPrice Sweep OAI.NumberTheory.Transcendence.Arith Filter
open scoped Topology

variable {g : Rate} {v : FinPlace K}

variable [Fintype A]
variable {κ : ℝ} {s : SweepData K q A J}

private theorem raw_read (s : SweepData K q A J) (L : ScaledModel v κ) :
    (s.P.taps s.B s.h).read L = s.raw L.series := by
  simp only [Packet.taps, Packet.tap, Test.read_sum, Test.read_tap]
  rfl

private theorem pure (s : SweepData K q A J) : s.test.Pure :=
  (Test.all_add ..).mpr ⟨s.P.markers_pure _ _, (s.P.taps_taps _ _ _).pure_q852⟩

private theorem st_le_sub {ι : Type} {u : Ultrafilter ι}
    {x : Asymptotic u} {a b : ℝ} (hx : 0 ≤ x)
    (h : x + Asymptotic.const u a ≤ Asymptotic.const u b) :
    Asymptotic.st x + a ≤ b := by
  rw [← le_sub_iff_add_le, ← map_sub] at h
  rwa [← le_sub_iff_add_le, ← Asymptotic.const_le (u := u), Asymptotic.const_st_of_nonneg hx h]

variable [DecidableEq A] [Nonempty A] [Fintype J]

private theorem warm_bound
    (hn : NoiseEstimate K g) (ht : TagEstimate K g)
    (hs : s.Valid g) (hp : PrimeOK g v) (hu : v.abv (discr K) = 1)
    (hk : 0 < κ) (L : ScaledModel v κ) :
    L.testPrice.cost s.test / (q * s.P.angle.ω * Fintype.card A) ≤ s.pred + g.r 7500 := by
  obtain ⟨c, e, hc, herr, hb⟩ := hn s hs hp L.series
  obtain ⟨t, ht, hm⟩ := ht s hs hp hu hk L
  have hd := Tags.dither hs ht hb le_rfl
  rw [hm, ← raw_read, ← Test.read_add] at hd
  refine (dither_testPrice hs hs.base_le_top ?_ hc (st_le_sub (Read.cost_nonneg _) hd)).trans
    (add_le_add le_rfl herr)
  exact fun D => (s.P.angle.leaf_len_le D).trans (by linarith [s.P.angle.pos])

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem cold_bound (S : WindowPrice.System K)
    (hn : NoiseEstimate K g) (ht : TagEstimate K g)
    (hs : s.Valid g) (hp : PrimeOK g v) (hu : v.abv (discr K) = 1) :
    S.C.cost s.test / (q * s.P.angle.ω * Fintype.card A) ≤ s.pred + g.r 7500 := by
  have hd : 0 < q * s.P.angle.ω * Fintype.card A := by
    have := hs.q_pos
    have := s.P.angle.omega_pos
    positivity
  apply (div_le_iff₀ hd).mpr
  apply sub_nonpos.mp
  have hlim : Tendsto (fun κ : ℝ => κ * (s.test.fee / v.place.weight))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      (a := 0) (s := Set.Ioi (0 : ℝ)) ((tendsto_id (α := ℝ)).mul_const (s.test.fee / v.place.weight))
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with κ hk
  have hb : (S.W v κ).cost s.test / (q * s.P.angle.ω * Fintype.card A) ≤
      s.pred + g.r 7500 := by
    exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4 ec_h5; exact (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.transferLE K ec_h0 (@OAI.NumberTheory.Beal.WindowPrice.System.W K ec_h0 ec_h1 S v κ) (@OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) (fun (L : @OAI.NumberTheory.Beal.ScaledModel K ec_h0 ec_h1 v κ) ↦ @OAI.NumberTheory.Beal.ScaledModel.testPrice K ec_h0 ec_h1 v κ L) (@OAI.NumberTheory.Beal.WindowPrice.System.W_transfer K ec_h0 ec_h1 S v κ hk) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 oracle (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s)) (@Pi.finite A (fun (a : A) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) (@Finite.of_fintype A ec_h2) fun (a : A) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a))) (@Pi.instNonempty A (fun (a : A) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) fun (a : A) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) (@Finite.of_fintype A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.SweepData.test K ec_h0 ec_h1 q A J ec_h2 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast q) (OAI.NumberTheory.Beal.Angle.ω (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s)))) (@Nat.cast Real Real.instNatCast (@Fintype.card A ec_h2)))) (fun (oracle : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OAI.NumberTheory.Beal.Calibration.SweepData.pred K ec_h0 ec_h1 q A J ec_h2 ec_h3 ec_h5 s) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 7500) (@instOfNat (nat_lit 7500))))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.div_const K ec_h0 (fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s)) (@Pi.finite A (fun (a : A) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) (@Finite.of_fintype A ec_h2) fun (a : A) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a))) (@Pi.instNonempty A (fun (a : A) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) fun (a : A) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) (@Finite.of_fintype A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.SweepData.test K ec_h0 ec_h1 q A J ec_h2 s)) (@id (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff K ec_h0 fun (b : @OAI.NumberTheory.Beal.WindowPrice.TestPrice K ec_h0) ↦ @OAI.NumberTheory.Beal.WindowPrice.TestPrice.cost K ec_h0 b (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s)) (@Pi.finite A (fun (a : A) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) (@Finite.of_fintype A ec_h2) fun (a : A) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a))) (@Pi.instNonempty A (fun (a : A) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) fun (a : A) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) (@Finite.of_fintype A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.SweepData.test K ec_h0 ec_h1 q A J ec_h2 s)) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.cost K ec_h0 (@OAI.NumberTheory.Beal.Packet.Assign K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s)) (@Pi.finite A (fun (a : A) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) (@Finite.of_fintype A ec_h2) fun (a : A) ↦ @Pi.finite Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) Bool.instFinite fun (a_1 : Bool) ↦ @Finite.of_fintype (@OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) (@OAI.NumberTheory.Beal.Leaf.fin K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a))) (@Pi.instNonempty A (fun (a : A) ↦ Bool → @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) fun (a : A) ↦ @Pi.instNonempty Bool (fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.α K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) fun (a_1 : Bool) ↦ @OAI.NumberTheory.Beal.Leaf.ne K ec_h0 q (@OAI.NumberTheory.Beal.Packet.leaf K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) a)) (@OAI.NumberTheory.Beal.Packet.env K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s) (@Finite.of_fintype A ec_h2)) (@OAI.NumberTheory.Beal.Calibration.SweepData.test K ec_h0 ec_h1 q A J ec_h2 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast q) (OAI.NumberTheory.Beal.Angle.ω (@OAI.NumberTheory.Beal.Packet.angle K ec_h0 q A (@OAI.NumberTheory.Beal.Calibration.SweepData.P K ec_h0 ec_h1 q A J s)))) (@Nat.cast Real Real.instNatCast (@Fintype.card A ec_h2)))) (@OAI.NumberTheory.Beal.WindowPrice.TestPrice.Aff.const K ec_h0 (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OAI.NumberTheory.Beal.Calibration.SweepData.pred K ec_h0 ec_h1 q A J ec_h2 ec_h3 ec_h5 s) (OAI.NumberTheory.Beal.Rate.r g (@OfNat.ofNat Int (nat_lit 7500) (@instOfNat (nat_lit 7500)))))) (@OAI.NumberTheory.Beal.Calibration.SweepData.warm_bound K ec_h0 ec_h1 q A J g v ec_h2 κ s ec_h3 ec_h4 ec_h5 (fun {q : Nat} {A J : Type} [inst : Fintype A] [inst_1 : DecidableEq A] [inst_2 : Fintype J] ↦ @hn q A J inst inst_1 inst_2) (fun {q : Nat} {A J : Type} [inst : Fintype A] [inst_1 : DecidableEq A] [inst_2 : Fintype J] ↦ @ht q A J inst inst_1 inst_2) hs hp hu hk)))
  exact (sub_le_sub_left ((div_le_iff₀ hd).mp hb) _).trans (S.pf_single_q852 v hk s.pure)

/-- Reduction of the cold sweep bound to tag and noise estimates. -/
theorem sweepUpper_of_estimates (S : WindowPrice.System K)
    (hn : ∀ᶠ g in atTop, NoiseEstimate K g)
    (ht : ∀ᶠ g in atTop, TagEstimate K g) :
    ∀ᶠ g in atTop, SweepUpper K g S.C.cost := by
  filter_upwards [hn, ht, prime_unramified K] with g hn ht hp
  obtain ⟨v, hu, hp⟩ := hp
  intro q A J _ _ _ _ s hs
  exact cold_bound S hn ht hs hp hu

end SweepData
end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_MarkerReadings
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.Tree.Frame.slots_erase _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Profile Filter

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {s : Slot K} {t : ℝ}

namespace ScaledModel.Feeds

variable {c : Cut} {x y : W.Val (fun _ => 𝓞 K)}

@[simp] theorem zero : L.Feeds W c s t 0 :=
  .exact World.hasTapMod_zero

variable {α : Type*} {z : α → W.Val (fun _ => 𝓞 K)} {d : Finset α}

theorem sum (h : ∀ i ∈ d, L.Feeds W c s t (z i)) :
    L.Feeds W c s t (∑ i ∈ d, z i) := by
  classical
  induction d using Finset.induction_on with
  | empty => simp
  | @insert i d hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem pointwise_sum (h : ∀ i ∈ d, L.Feeds W c s t (z i)) :
    L.Feeds W c s t (fun j w => ∑ i ∈ d, z i j w) := by
  simpa only [← Finset.sum_apply] using sum h

end ScaledModel.Feeds

namespace Packet
open scoped Matrix

/-- Packet output supplied from markers on both leaves. -/
theorem feeds_out {q : ℕ} {A : Type} (P : Packet K q A)
    (x : W.Val (fun _ => P.Assign)) (a : A) {h : ℝ} (le : 4*t ≤ h)
    (hx : ∀ b (k : Fin q), L.RealizesProfile W (.full (P.angle.side b))
        ((P.angle.leaf s.band).up 0 h)
        (fun i w => s.σ⁻¹ • P.sig a b k (x i w)))
    (k : Fin q) :
    L.Feeds W P.angle.cut s t (fun i w => P.out a k (x i w)) := by
  let y (b i w) := (P.leaf a).sig (x i w a b)
  let z (b i w) := P.stage.M *ᵥ y b i w
  have hy (j l) : L.Feeds W P.angle.cut s t
      ((fun i w => y false i w j) * (fun i w => y true i w l)) :=
    .mul le (hx false j) (hx true l)
  have hz (j l) : L.Feeds W P.angle.cut s t
      (fun i w => z false i w j * z true i w l) := by
    simp only [z, Matrix.mulVec, dotProduct, Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply ScaledModel.Feeds.pointwise_sum
    intro j' _
    apply ScaledModel.Feeds.pointwise_sum
    intro l' _
    simp_rw [mul_mul_mul_comm (P.stage.M j j') _ (P.stage.M l l') _]
    exact (hy j' l').smul (P.stage.M j j' * P.stage.M l l')
  unfold out Stage.gate Stage.mul
  apply ScaledModel.Feeds.pointwise_sum
  intro j _
  apply ScaledModel.Feeds.pointwise_sum
  intro l _
  split_ifs
  · exact hz j l
  · exact (hz j l).smul P.stage.δ
  · exact ScaledModel.Feeds.zero

end Packet
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Packet_Sees
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Calibration.Tree.Frame.slots_erase _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.Packet.fee_taps _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.Feeds.zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.Family.packet_leaf _root_.OAI.NumberTheory.Beal.Width.Family.packet_stage _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Packet
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus WindowPrice

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A : Type} [Fintype A]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable (P : Packet K q A) {x : W.Val (fun _ => P.Assign)}
variable {a : A} {s : Slot K} {u : A → 𝓞 K} {h : ℝ} {m : ℕ}

theorem sees_markers_iff {slots : A → Multiset (Slot K)} :
    W.Sees ((P.markers slots h).read L) x ↔ W.Assigns (fun _ => P.env) x ∧
      ∀ a, ∀ s ∈ slots a, W.Sees ((P.marker a s h).read L) x := by
  rw [markers, Test.read_sum, World.sees_finset_sup_q852]
  refine and_congr_right fun hx => forall_congr' fun a => ?_
  rw [forall_prop_of_true (Finset.mem_univ _)]
  induction slots a using Multiset.induction_on with
  | empty => simp [hx]
  | cons s m ih => simp [ih, forall_eq_or_imp]

/-- Recognizing the marker reading with zero lid slope. -/
theorem read_marker (L : ScaledModel v κ) (a : A) (s : Slot K) (h : ℝ) :
    (P.marker a s h).read L =
      Finset.univ.sup fun b => Finset.univ.sup fun i =>
        (P.markerWin a s b i).read L (P.angle.leaf s.band) h 0 := by
  simp only [marker, Test.read_sum, Test.read_win, Win.slope_one (w :=
    P.markerWin _ _ _ _) rfl]

theorem sees_marker :
    W.Sees ((P.marker a s h).read L) x ↔ W.Assigns (fun _ => P.env) x ∧
      ∀ b i, L.RealizesProfile W (.full (P.angle.side b)) ((P.angle.leaf s.band).up 0 h)
        (fun k w => s.σ⁻¹ • P.sig a b i (x k w)) := by
  rw [P.read_marker, World.sees_finset_sup_q852]
  refine and_congr_right fun hx => ?_
  simp only [World.sees_finset_sup_q852, Win.sees_read, hx, true_and,
    Band.lid_zero_q852, Finset.mem_univ, forall_true_left]
  rfl

theorem sees_markers {slots : A → Multiset (Slot K)} :
    W.Sees ((P.markers slots h).read L) x ↔ W.Assigns (fun _ => P.env) x ∧
      ∀ a, ∀ s ∈ slots a, ∀ b i,
      L.RealizesProfile W (.full (P.angle.side b)) ((P.angle.leaf s.band).up 0 h)
        (fun k w => s.σ⁻¹ • P.sig a b i (x k w)) := by
  rw [P.sees_markers_iff]
  exact and_congr_right fun hx => by simp only [P.sees_marker, hx, true_and]

end OAI.NumberTheory.Beal.Packet
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Packet_Bounds
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Packet
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus WindowPrice

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A : Type} [Fintype A]
variable {v : FinPlace K} {κ : ℝ}
variable (P : Packet K q A) (L : ScaledModel v κ) [L.WindowLaws]
variable (a : A) (s : Slot K) {g h : ℝ}

theorem read_marker_le_tap :
    (P.marker a s h).read L ≤ Read.tap (up h) (fun _ => id) := by
  rw [P.read_marker]
  refine Finset.sup_le fun b _ => Finset.sup_le fun i _ => ?_
  refine ((P.markerWin a s b i).read_le_tap L le_rfl).trans (Read.le_iff.mpr ?_)
  intro W x hx
  rw [World.sees_tap] at hx ⊢
  exact ⟨hx.1, hx.2.map _⟩

theorem read_marker_ub (hle : g ≤ h) :
    ((P.marker a s h).read L).UB ((P.marker a s g).read L)
      (Asymptotic.const L.U (2 * q * P.angle.ω * (P.angle.leaf s.band).len * (h - g))) := by
  have hd : 2 * q * P.angle.ω * (P.angle.leaf s.band).len * (h - g) =
      ∑ b : Bool, ∑ _i : Fin q, (P.angle.side b).mass *
        (P.angle.leaf s.band).len * (h - g) := by
    simp only [Angle.mass_side, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]
  rw [P.read_marker, P.read_marker, hd, map_sum]
  refine Read.ub_finset_sup fun b _ => ?_
  rw [map_sum]
  exact Read.ub_finset_sup fun i _ => (P.markerWin a s b i).read_ub L hle

theorem read_markers_le_tap (slots : A → Multiset (Slot K)) :
    (P.markers slots h).read L ≤ Read.tap (up h) (fun _ => id) := by
  refine Read.le_iff.mpr fun _ _ hx => P.sees_markers_iff.mpr ⟨hx.assigns,
    fun _ _ _ => hx.mono (P.read_marker_le_tap _ _ _)⟩

end OAI.NumberTheory.Beal.Packet
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_SweepTag
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Calibration.Tree.Frame.slots_erase _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.down_modO _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.Jets.reduce_modO _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.Family.packet_leaf _root_.OAI.NumberTheory.Beal.Width.Family.packet_stage _root_.OAI.NumberTheory.Beal.Width.widen_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

open OAI.NumberTheory.Transcendence.Arith Sweep WindowPrice

variable [Fintype A] [DecidableEq A] [Fintype J]
variable {s : SweepData K q A J} {g : Rate}
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

variable (r : L.SweepPack s.P.angle.cut (span g) (g.r 12000))

private theorem joint (hs : s.Valid g) (a : A) :
    (s.atomTap (tile v) L.series ⊔ (tags r).single (tile v) (g.r 12000) a).cost =
      (s.atomTap (tile v) L.series).cost +
        Asymptotic.const L.U (s.P.angle.ω *
          ∑ j ∈ s.labels a, 2 * (s.band j).len * (g.r 12000 - s.base)) := by
  let b := (s.labels a).map (slotEmb hs)
  have hle : ∀ i ∈ b, i.band ≤ span g := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact hs.slot_le j
  have hd : (b : Set (Slot K)).Pairwise (fun i j => i.σ = j.σ →
      Disjoint (i.band : Set ℝ) (j.band : Set ℝ)) := by
    intro i hi j hj hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hj
    exact hs.slot_disjoint (fun hij => hne (congrArg _ hij))
  have h := r.joint (tile v).play (ModO.modO_rep _) hle hd hs.base_nonneg hs.base.2
  simp only [b, Finset.sup_map, Finset.sum_map, Angle.cut_J,
    Angle.mass_mid, mul_assoc] at h
  simp only [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
  exact h

private theorem tags_valid (hs : s.Valid g)
    (hm : ((s.P.markers s.slots s.top).read L).Bound (s.basal L.series)
      (Asymptotic.const L.U s.markerCost)) :
    (tags r).Valid (tile v) (g.r 12000) where
  markers := hm
  supply {W x} hx {a j} ha {d} hd i := by
    have hread := (s.P.sees_markers).mp hx
    have hmem : (s.reb j).slot ∈ s.slots a := by
      rw [hs.slots_eq]
      exact Multiset.mem_sum.mpr ⟨j, ha, by simp⟩
    have hfeed := s.P.feeds_out x a
      (show 4 * d ≤ s.top from le_trans (by gcongr; exact hd.2) hs.spacious)
      (hread.2 a _ hmem) i
    exact r.supply _ hfeed (hs.slot_le j) (hs.base_nonneg.trans hd.1) hd.2
  joint := joint r hs
  ceil j _ hd := r.ceil _ (hs.slot_le j) (hs.base_nonneg.trans hd.1) hd.2
  stable j _ hd a := r.stable _ a (hs.slot_le j) (hs.base_nonneg.trans hd.1) hd.2
  defect j d hd := by
    refine (r.defect _ (hs.slot_le j) (hs.base_nonneg.trans hd.1) hd.2 le_rfl).le.trans ?_
    simp [band, mul_assoc]

private theorem marker_bound [L.WindowLaws] (hs : s.Valid g) :
    ((s.P.markers s.slots s.top).read L).Bound (s.basal L.series)
      (Asymptotic.const L.U s.markerCost) := by
  refine Read.UB.bound (Read.UB.mono ?_ le_rfl (s.P.read_markers_le_tap L s.slots))
  simp only [hs.markers_eq, Test.read_sum, markerCost, Finset.mul_sum,
    map_sum, ← mul_assoc]
  exact Read.ub_finset_sup fun _ _ =>
    Read.ub_finset_sup fun _ _ => s.P.read_marker_ub L _ _ hs.base_le_top

theorem tagEstimate (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [JetAPI K] (g : Rate) : TagEstimate K g := by
  intro q A J _ _ _ s hs v hp hu κ hk L
  obtain ⟨r⟩ := JetAPI.sweep L hk hu s.P.angle.cut (span g) (span_simple hp)
    (g.r 12000) (g.r_pos _)
  exact ⟨tags r, tags_valid r hs (marker_bound hs), rfl⟩

end SweepData
end OAI.NumberTheory.Beal.Calibration
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_SweepBasis
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open NumberField Module Real Filter

variable (K : Type) [Field K] [NumberField K]

/-- For large enough `d`, switching between sup norm on embeddings and
sup norm on integral coordinates costs at most `exp d`. -/
theorem sweep_basis : ∀ᶠ d in atTop, ∃ b : Basis (K →+* ℂ) ℤ (𝓞 K),
    (∀ (x : 𝓞 K) r, (∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp r) →
      ∀ i, |(b.equivFun x i : ℝ)| ≤ exp (r + d)) ∧
    ∀ (x : 𝓞 K) r, (∀ i, |(b.equivFun x i : ℝ)| ≤ exp r) →
      ∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp (r + d) := by
  classical
  let b := (RingOfIntegers.basis K).reindex (equivReindex K).symm
  obtain ⟨c,hc⟩ : ∃ c, ∀ (x : 𝓞 K) i, |(b.equivFun x i : ℝ)| ≤ c * house (x : K) := by
    -- Conversion as in Mathlib.NumberTheory.NumberField.House
    obtain ⟨c, h⟩ : ∃ c : ℝ, ∀ (α : 𝓞 K) (i : K →+* ℂ),
        ‖(((((integralBasis K).reindex (equivReindex K).symm).repr (α : K)) i : ℚ) : ℂ)‖ ≤
          c * house (algebraMap (𝓞 K) K α) := ⟨_, house.basis_repr_norm_le_const_mul_house K⟩
    refine ⟨c, fun x i => ?_⟩
    have hx := h x i
    rw [Basis.repr_reindex_apply] at hx
    have e : (integralBasis K).repr (x : K) ((equivReindex K).symm.symm i)
        = ((RingOfIntegers.basis K).repr x ((equivReindex K).symm.symm i) : ℚ) :=
      integralBasis_repr_apply K x _
    rw [e] at hx
    simpa [b, Basis.equivFun_apply, Basis.repr_reindex_apply, Complex.norm_intCast] using hx
  filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop c),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (ModO.repConstant b))] with d hd hd'
  refine ⟨b,fun x r h i => ?_, fun x r h σ => ?_⟩
  · have hx : house (x : K) ≤ exp r := (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr h
    rw [add_comm, exp_add]
    exact (hc x i).trans (mul_le_mul hd hx (house_nonneg _) (exp_pos _).le)
  · rw [add_comm, exp_add]
    exact (ModO.norm_le b x σ (exp_pos _).le h).trans
      (mul_le_mul_of_nonneg_right hd' (exp_pos _).le)

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_SweepPrice
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Cone Real
open scoped BigOperators

open Equiv

private theorem zig_bound (n : ℤ) : (intEquivNat n : ℝ) ≤ 2 * |(n : ℝ)| := by
  have h : (intEquivNat n : ℤ) ≤ 2 * |n| := by
    cases n with
    | ofNat k =>
      change ((2 * k : ℕ) : ℤ) ≤ _
      simp
    | negSucc k =>
      change ((2 * k + 1 : ℕ) : ℤ) ≤ _
      rw [abs_of_neg (Int.negSucc_lt_zero k)]
      omega
  exact_mod_cast h

-- We compare to the probability (1-q) q^k for k the zigzag encoding.
private theorem charge_kraft (s : ℝ) (t : Finset ℤ) :
    ∑ n ∈ t, exp (-charge s n) ≤ 1 := by
  let E := exp (-s)
  let q := exp (-E)
  have hq : 0 ≤ q := (exp_pos _).le
  have hq' : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (exp_pos _))
  have h1q := sub_pos.mpr hq'
  have hs := intEquivNat.hasSum_iff.mpr
    ((hasSum_geometric_of_lt_one hq hq').mul_right (1-q))
  rw [inv_mul_cancel₀ h1q.ne'] at hs
  simp only [Function.comp_def] at hs
  refine le_trans ?_ (sum_le_hasSum t (by intros; positivity) hs)
  have h : q * E ≤ 1-q := by
    rw [le_sub_iff_add_le, ← mul_add_one]
    exact (mul_le_mul_of_nonneg_left (add_one_le_exp E) hq).trans
      (le_of_eq (by simp [q, ← exp_add]))
  refine Finset.sum_le_sum fun n _ => le_trans ?_ (mul_le_mul_of_nonneg_left h (pow_nonneg hq _))
  unfold q
  rw [show -charge s n = intEquivNat n * -E + (-E + -s) by unfold charge E; ring,
    exp_add, exp_nat_mul, exp_add]

private theorem charge_le {s : ℝ} (hs : 0 ≤ s) (z : ℂ) :
    charge s ⌊z.re + z.im⌋ ≤ (s + 5) + ‖z‖^2 * (2 * exp (-s)^2) := by
  have hf : |(⌊z.re + z.im⌋ : ℝ)| ≤ 2 * ‖z‖ + 1 := by
    have hr := abs_le.mp (Complex.abs_re_le_norm z)
    have hi := abs_le.mp (Complex.abs_im_le_norm z)
    rw [abs_le]
    constructor
    · linarith [Int.lt_floor_add_one (z.re + z.im)]
    · linarith [Int.floor_le (z.re + z.im)]
  unfold charge
  calc
    _ ≤ s + (2 * (2 * ‖z‖ + 1) + 1) * exp (-s) := by
      grw [zig_bound, hf]
    _ ≤ _ := by
      have he : exp (-s) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hs)
      linear_combination 3 * he + 2 * (sq_nonneg (‖z‖ * exp (-s) - 1))

theorem tap_floor_bound {ι : Type} {u : Ultrafilter ι} (L : Series u)
    {X : Type} [Fintype X] [Nonempty X] {E : Env X} {J : Sector}
    {a b s : ℝ} (hab : a ≤ b) (hs : 0 ≤ s) (z : X → ℂ)
    (ht : E.Typed J z) (hm : (𝔼 x, ‖z x‖^2) ≤ exp s ^ 2) :
    let f : ι → X → ℤ := fun _ x => ⌊(z x).re + (z x).im⌋
    (Read.tap (up b) f : Read L (fun _ => E)).Bound (Read.tap (up a) f)
      (Asymptotic.const u (J.mass * (b - a) * (s + 7))) := by
  refine (Read.tap_bound _ _ (.of_forall fun _ => ht.post (fun v => ⌊v.re + v.im⌋))
    (fun _ => charge s) (.of_forall fun _ t _ => charge_kraft s t)).weaken ?_
  simp only [temp_up, max_eq_left (sub_nonneg.mpr hab), Sector.width_const, tsum_fintype,
    Nat.card_eq_fintype_card, Asymptotic.mk_const, Asymptotic.const_le]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg J.mass_pos.le (sub_nonneg.mpr hab))
  rw [← Finset.card_univ, ← Finset.expect_eq_sum_div_card]
  refine (Finset.expect_le_expect fun x _ => charge_le hs (z x)).trans ?_
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.expect_mul]
  grw [hm]
  rw [mul_left_comm, ← mul_pow, ← exp_add, add_neg_cancel, exp_zero]
  linarith

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_SweepRecover
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.Feeds.zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap.Residual

open Cone NumberField
open scoped Matrix

variable {K : Type} [Field K] [NumberField K] {A : Type} [Fintype A]
variable {B : Matrix A A (𝓞 K)} {h w : A → ℝ} {len : (K →+* ℂ) → A → ℝ}
variable (r : Residual B h w len)

theorem value_eq_sum (a : A) (σ : K →+* ℂ) (y : A → 𝓞 K) :
    r.value a σ y = ∑ b, (r.lo σ * B.map (fun x => σ x)) a b * σ (y b) := by
  simp [value, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_comm]

private theorem lattice {x : 𝓞 K} (hx : ∀ σ : K →+* ℂ, |(σ x).re + (σ x).im| < 1) :
    x = 0 := by
  by_contra hn
  obtain ⟨σ,hσ⟩ := exists_conjugate_one_le_norm hn
  have hp := abs_lt.mp (hx σ)
  have hn := abs_lt.mp (hx ((starRingEnd ℂ).comp σ))
  simp only [RingHom.comp_apply, Complex.conj_re, Complex.conj_im] at hn
  refine (hσ.trans (Complex.norm_le_abs_re_add_abs_im _)).not_gt ?_
  rw [abs_eq_max_neg, abs_eq_max_neg, max_add, add_max, add_max, max_lt_iff, max_lt_iff,
    max_lt_iff]
  exact ⟨⟨hp.2,hn.2⟩,⟨by linarith, by linarith⟩⟩

private theorem inject {y z : A → 𝓞 K} {d : ℝ}
    (hc : ∀ a, d ≤ h a → ∀ σ, r.code a σ y = r.code a σ z)
    (a : A) (ha : d ≤ h a) :
    (B *ᵥ y) a = (B *ᵥ z) a := by
  induction a using (measure r.rank).wf.induction with
  | h a ih =>
    refine sub_eq_zero.mp (lattice fun σ => ?_)
    have he : r.value a σ y - r.value a σ z = σ ((B *ᵥ y) a - (B *ᵥ z) a : 𝓞 K) := by
      rw [value, value, ← Finset.sum_sub_distrib, Finset.sum_eq_single a]
      · simp [r.diag]
      · intro b _ hba
        by_cases hn : r.lo σ a b = 0
        · simp [hn]
        obtain ⟨hlt,hle⟩ := (r.tri σ a b hn).resolve_left (Ne.symm hba)
        rw [ih b hlt (ha.trans hle), sub_self]
      · simp
    rw [← he, Complex.sub_re, Complex.sub_im, sub_add_sub_comm]
    exact Int.abs_sub_lt_one_of_floor_eq_floor (hc a ha σ)

/-- Literal taps on codes recover literal taps on rows, at the same depths. -/
theorem recover {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {W : World L} {y : W.Val (fun _ => A → 𝓞 K)}
    (hc : ∀ a σ, W.At (up (h a)) (fun i v => r.code a σ (y i v))) (a : A) :
    W.At (up (h a)) (fun i v => (B *ᵥ y i v) a) := by
  have hat : W.At (up (h a))
      (fun i v (b : {b // h a ≤ h b}) σ => r.code b.val σ (y i v)) :=
    World.at_pi.mpr fun b => World.at_pi.mpr fun σ =>
      (hc b.val σ).cool (fun _ => by simpa using b.property)
  exact hat.of_factors (.of_forall fun _ _ _ he =>
    r.inject (fun b hb σ => congrFun (congrFun he ⟨b,hb⟩) σ) a le_rfl)

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap.Residual
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_SweepRaise
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap.Residual

open Cone Real NumberField
open scoped BigOperators Matrix

variable {X A : Type}

section Moment
variable [Fintype X]

private theorem flip_pair (f g : X → ℂ) (e : X ≃ X)
    (hf : ∀ x, f (e x) = f x) (hg : ∀ x, g (e x) = -g x) :
    (𝔼 x, ‖g x + f x‖^2) = (𝔼 x, ‖g x‖^2) + 𝔼 x, ‖f x‖^2 := by
  simp_rw [add_comm (g _) (f _)]
  rw [add_comm]
  have h : (𝔼 x, ‖f x - g x‖^2) = (𝔼 x, ‖f x + g x‖^2) :=
    Fintype.expect_equiv e _ _ fun x => by rw [hf, hg, sub_eq_add_neg]
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [two_mul]
  nth_rw 2 [← h]
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib, Finset.mul_expect]
  exact Finset.expect_congr rfl fun x _ => parallelogram_law_with_norm ℝ (f x) (g x)

private theorem flip_sum (f : X → A → ℂ)
    (hf : ∀ a, ∃ e : X ≃ X, (∀ x, f (e x) a = -f x a) ∧
      (∀ x b, b ≠ a → f (e x) b = f x b)) (s : Finset A) :
    (𝔼 x, ‖∑ a ∈ s, f x a‖^2) = ∑ a ∈ s, 𝔼 x, ‖f x a‖^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨e,he,h⟩ := hf a
    simp only [Finset.sum_insert ha]
    rw [← ih]
    exact flip_pair _ _ e (fun x => Finset.sum_congr rfl fun b hb =>
      h x b (ne_of_mem_of_not_mem hb ha)) he

end Moment

variable {K : Type} [Field K] [NumberField K] [Fintype A] [Nonempty X]
variable {B : Matrix A A (𝓞 K)} {h w : A → ℝ} {len : (K →+* ℂ) → A → ℝ}
variable (r : Residual B h w len)

private theorem moment [Fintype X] (y : X → A → 𝓞 K) (q : ℝ)
    (hy : ∀ a, ∃ e : X ≃ X, (∀ x, y (e x) a = -y x a) ∧
      (∀ x b, b ≠ a → y (e x) b = y x b))
    (hn : ∀ x (σ : K →+* ℂ) a, ‖σ (y x a)‖ ≤ exp (w a + q))
    (a : A) (σ : K →+* ℂ) :
    (𝔼 x, ‖r.value a σ (y x)‖^2) ≤ exp (len σ a + q)^2 := by
  simp_rw [value_eq_sum]
  rw [flip_sum]
  · rw [← exp_nat_mul, Nat.cast_ofNat, mul_add, exp_add]
    grw [← r.norm_sq σ a]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_assoc, ← exp_add, ← mul_add, two_mul, exp_add, ← pow_two]
    exact Finset.expect_le Finset.univ_nonempty (fun x _ => by
      rw [norm_mul, mul_pow]
      gcongr
      exact hn x σ b)
  · intro b
    obtain ⟨e,h₁,h₂⟩ := hy b
    exact ⟨e,fun x => by simp [h₁], fun x c h => by rw [h₂ x c h]⟩

variable {ι : Type} {u : Ultrafilter ι} [Finite X]
include r

/-- Sweep cost bound for literal taps on sign-symmetric input. -/
theorem literal_bound (L : Series u) {E : Env X} {J : Sector}
    {t q : ℝ} (ht : ∀ a, t ≤ h a) (hq : 0 ≤ q) {y : X → A → 𝓞 K}
    (hy : E.Typed J y)
    (hflip : ∀ a, ∃ e : X ≃ X, (∀ x, y (e x) a = -y x a) ∧
      (∀ x b, b ≠ a → y (e x) b = y x b))
    (hn : ∀ x (σ : K →+* ℂ) a, ‖σ (y x a)‖ ≤ exp (w a + q)) :
    (Finset.univ.sup (fun a => Read.tap (up (h a)) (fun _ x => (B *ᵥ y x) a)) :
      Read L (fun _ => E)).Bound (Read.tap (up t) (fun _ => y))
      (Asymptotic.const u (J.mass * ∑ a, (h a - t) *
        ((∑ σ, len σ a) + Module.finrank ℚ K * (q + 7)))) := by
  let := Fintype.ofFinite X
  let p (a : A) (σ : K →+* ℂ) := J.mass * (h a - t) * (len σ a + q + 7)
  let R (d : ℝ) (a : A) (σ : K →+* ℂ) : Read L (fun _ => E) :=
    Read.tap (up d) fun _ x => r.code a σ (y x)
  have hb :
      (Finset.univ.sup fun a => Finset.univ.sup (R (h a) a)).Bound
        (Finset.univ.sup fun a => Finset.univ.sup (R t a))
        (∑ a, ∑ σ, Asymptotic.const u (p a σ)) :=
    Read.bound_finset_sup fun a _ => Read.bound_finset_sup fun σ _ =>
      tap_floor_bound L (ht a) (add_nonneg (r.nonneg σ a) hq) _
        (hy.post (r.value a σ)) (r.moment y q hflip hn a σ)
  have hp : (∑ a, ∑ σ, p a σ) =
      J.mass * ∑ a, (h a - t) * ((∑ σ, len σ a) + Module.finrank ℚ K * (q + 7)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold p
    rw [← Finset.mul_sum, mul_assoc]
    simp_rw [add_assoc (len _ _)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Embeddings.card]
  rw [← hp]
  simp only [← map_sum] at hb
  refine hb.mono (Read.le_iff.mpr fun W x => ?_) ?_
  · simp only [R, World.sees_finset_sup_q852, Finset.mem_univ, forall_true_left, World.sees_tap]
    rintro ⟨hx,hc⟩
    exact ⟨hx,fun a => ⟨hx, r.recover (fun b σ => ((hc b).2 σ).2) a⟩⟩
  · refine Finset.sup_le fun a _ => Finset.sup_le fun σ _ =>
      Read.le_iff.mpr fun W x => ?_
    simp only [R, World.sees_tap]
    exact fun ⟨hx,hy⟩ => ⟨hx, hy.map _⟩

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap.Residual
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SectorTap_Sweep
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.Feeds.zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Cone Filter NumberField Real
open scoped Matrix

section
variable {K : Type} [Field K] [NumberField K] {A : Type} [Fintype A]
variable {B : Matrix A A (𝓞 K)} {h : A → ℝ}
variable {ι : Type} {u : Ultrafilter ι} [Fact (¬ CountableInterFilter u.toFilter)] {L : Series u}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {c : Cut} {t H δ : ℝ} {E : Env X} {F : Env Y}

private theorem transfer {f : A → X → 𝓞 K} {proj : Y → X} {y : Y → A → 𝓞 K}
    {e : Read L (fun _ => F)} {p : ℝ}
    (ht : t ≤ H) (hh : ∀ a, h a ≤ H)
    (hf : ∀ a, E.Typed c.I (f a)) (hy : F.Typed c.J y)
    (k : Extension E proj e δ)
    (hs : ∀ (W : World L) z, W.Sees e z → ∀ a, W.HasTapMod c H 0
      (fun i v => f a (proj (z i v)) - y (z i v) a))
    (hb : (Finset.univ.sup (fun a => Read.tap (up (h a)) (fun _ x => (B *ᵥ y x) a)) :
      Read L (fun _ => F)).Bound (Read.tap (up t) (fun _ => y)) (Asymptotic.const u p)) :
    (Finset.univ.sup (fun a => Read.tapMod c (h a) 0 (fun x => ∑ b, B a b * f b x)) :
      Read L (fun _ => E)).Bound (Finset.univ.sup fun a => Read.tapMod c t 0 (f a))
      (Asymptotic.const u (p + δ)) := by
  rw [map_add]
  refine k.bound ((hb.sup_right e).mono (Read.le_iff.mpr fun W z => ?_)
    (Read.le_iff.mpr fun W z => ?_))
  · rw [World.sees_sup, k.sees, World.sees_finset_sup_q852, World.sees_finset_sup_q852]
    rintro ⟨⟨hz,hr⟩,he⟩
    have hp := hz.map k.loc_ev
    refine ⟨hz,hp,fun a ha => ?_⟩
    have ht' : E.Typed c.I (fun x => ∑ b, B a b * f b x) := fun _ _ hx =>
      Finset.sum_congr rfl fun b _ => by rw [hf b hx]
    refine World.sees_tapMod_of ht' hp ?_
    have h1 : W.HasTapMod c (h a) 0 (fun i v => (B *ᵥ y (z i v)) a) :=
      (World.hasTapMod_iff_at
        (hz.typed (.of_forall fun _ => hy.post (fun v => (B *ᵥ v) a)))
        (hz.zero.map _)).mpr (World.sees_tap.mp (hr a ha)).2
    have h2 := World.hasTapMod_pointwise_sum (s := Finset.univ) (fun b _ =>
      ((hs W z he b).mono (hh a)).mul_left (B a b))
    refine (h2.add h1).congr (.of_forall fun _ => funext fun _ => ?_)
    simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  · rw [k.sees_sup, World.sees_sup, World.sees_tap, World.sees_finset_sup_q852]
    rintro ⟨⟨-,hr⟩,he⟩
    refine ⟨⟨he.assigns, World.at_pi.mpr fun a => ?_⟩, he⟩
    have h1 := ((World.sees_tapMod (hf a)).mp (hr a (Finset.mem_univ a))).2
    have h2 : W.HasTapMod c t 0 (fun i v => y (z i v) a) :=
      (h1.sub_q852 ((hs W z he a).mono ht)).congr (.of_forall fun _ => funext fun _ => by simp)
    exact h2.at_exact (he.assigns.typed (.of_forall fun _ => hy.post (fun v => v a)))

end

private theorem fee_small {d R H n m : ℝ}
    (hd : 50 ≤ d) (hm : 8 * m ≤ d) (hR : d ≤ R) (hH : 0 ≤ H)
    (hn : 0 ≤ n) (hm0 : 0 ≤ m) :
    2 * fee (n * m) H 2 (3 * R) d ≤ n * (d * H * R * exp (-d/4)) := by
  have hR0 : 0 ≤ R := by linarith
  calc
    _ ≤ 2 * (H * (n*m) * (4*R) * exp (-d/4)) := by
      unfold fee
      gcongr
      linarith
    _ = n * ((8*m) * H * R * exp (-d/4)) := by ring
    _ ≤ _ := by gcongr

private theorem overhead {d m : ℝ} (hd : 50 ≤ d) (hm : 8 * m ≤ d) (hm0 : 0 ≤ m) :
    m * (5 * d + 7) ≤ d ^ 2 := by
  have hd0 : 0 ≤ d := by linarith
  calc
    _ ≤ m * (8 * d) := by gcongr; linarith
    _ = (8*m) * d := by ring
    _ ≤ d * d := by gcongr
    _ = _ := by ring

/-- Sweep entropy bound for sufficiently large slack. -/
theorem sweep_entropy (K : Type) [Field K] [NumberField K] :
    ∀ᶠ d in atTop, SweepEntropy K d := by
  filter_upwards [sweep_basis K, eventually_ge_atTop 50,
    eventually_ge_atTop (8 * (Module.finrank ℚ K : ℝ))] with d hb hd hm
  obtain ⟨b,hbin,hbout⟩ := hb
  have hd0 : 0 ≤ d := le_trans (by norm_num) hd
  intro ι u _ L A _ B h w len r c t H R hc ht htH hh hR hw X _ _ E f hf hn
  have hH := ht.trans htH
  have hR0 := hd0.trans hR
  -- Cast shadows: two expansions of log-radius by d.
  let rad (a : A) := w a + d + d
  have hr (a) : 0 ≤ rad a := add_nonneg (add_nonneg (hw a).1 hd0) hd0
  have hr' (a) : rad a ≤ 3 * R := by
    unfold rad
    linarith only [(hw a).2, hR]
  have hfv : E.Typed c.I (fun x a => f a x) := fun _ _ hx => funext fun a => hf a hx
  obtain ⟨Y,_,_,G,e,proj,k,hs⟩ := exists_cast L b hc hH (by positivity) hd0 hfv hr hr'
    (fun x a => hbin _ _ (fun σ => hn σ a x))
  let Z := Box (K →+* ℂ) (fun a => rad a + d + d)
  let y (x : Y × Z) := Box.val b x.2
  have hy : (G.prod (Env.atom c.J Z)).Typed c.J y :=
    (Env.local_atom.mp Env.local_snd).post (Box.val b)
  -- Symmetry and size of shadows.
  have hflip (a) : ∃ g : Y × Z ≃ Y × Z, (∀ x, y (g x) a = -y x a) ∧
      (∀ x b, b ≠ a → y (g x) b = y x b) := by
    obtain ⟨g,hg,hg'⟩ := Box.exists_flip (r := fun a => rad a + d + d) b a
    exact ⟨(Equiv.refl Y).prodCongr g, fun x => hg x.2, fun x => hg' x.2⟩
  have hyn (x) (σ : K →+* ℂ) (a) : ‖σ (y x a)‖ ≤ exp (w a + 5*d) := by
    rw [show w a + 5*d = rad a + d + d + d by unfold rad; ring]
    exact hbout _ _ (Box.val_bound b x.2 a) σ
  -- Literal bound and transfer.
  have hlit := r.literal_bound L (fun a => (hh a).1) (by positivity) hy hflip hyn
  refine (transfer htH (fun a => (hh a).2) hf hy k hs hlit).weaken
    (Asymptotic.const_le.mpr (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (overhead hd hm (by positivity)))
        (sub_nonneg.mpr (hh a).1)) c.J.mass_pos.le
  · rw [Nat.card_eq_fintype_card, Fintype.card_prod, Embeddings.card, Nat.cast_mul]
    exact fee_small hd hm hR hH (by positivity) (by positivity)

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_Sweep
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open Filter

theorem sweepUpper (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [JetAPI K] (S : WindowPrice.System K) :
    ∀ᶠ g in atTop, SweepUpper K g S.C.cost :=
  SweepData.sweepUpper_of_estimates S
    (SweepData.noiseEstimate K (ProbeCalculus.SectorTap.sweep_entropy K))
    (.of_forall (SweepData.tagEstimate K))

end OAI.NumberTheory.Beal.Calibration
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_TreeFrame
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.ScaledModel.Feeds.zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Tree

open Real NumberField
open scoped BigOperators Classical Kronecker

variable {K : Type} [Field K] [NumberField K]

variable {A A' J J' : Type}

namespace Frame

variable [Fintype A] [Fintype A'] [DecidableEq A] [DecidableEq A']
variable (x : Frame K A J) (y : Frame K A' J')

variable {x y}

private theorem valid_passive (hx : x.Sound) (z : Slot K) :
    (x.passive z).Valid x.mat x.h where
  factor := one_mul _
  inv := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hx.unit)
  active_C := fun _ _ _ _ => Finset.mem_univ _
  active_D := fun _ _ _ _ => Finset.mem_univ _
  tri := by
    intro a _ b h
    have : a = b := by simpa [passive, Matrix.one_apply] using h
    cases this; exact le_rfl

private theorem valid_tensorReb {l : Rebate K A} {r : Rebate K A'}
    (hl : l.Valid x.mat x.h) (hr : r.Valid y.mat y.h) :
    (tensorReb l r).Valid (x.tensor y).mat (x.tensor y).h := by
  constructor
  · simp only [tensor, tensorReb, ← Matrix.mul_kronecker_mul, hl.factor, hr.factor]
  · simp only [tensorReb, ← Matrix.mul_kronecker_mul, hl.inv, hr.inv,
      Matrix.one_kronecker_one]
  all_goals
    rintro ⟨a,a'⟩ ha ⟨b,b'⟩ hab
    simp only [tensorReb, Matrix.kronecker_apply, mul_ne_zero_iff] at hab
    obtain ⟨ha₁,ha₂⟩ := Finset.mem_product.mp ha
  · exact Finset.mem_product.mpr ⟨hl.active_C _ ha₁ _ hab.1, hr.active_C _ ha₂ _ hab.2⟩
  · exact Finset.mem_product.mpr ⟨hl.active_D _ ha₁ _ hab.1, hr.active_D _ ha₂ _ hab.2⟩
  · exact add_le_add (hl.tri _ ha₁ _ hab.1) (hr.tri _ ha₂ _ hab.2)

theorem sound_tensor (hx : x.Sound) (hy : y.Sound) : (x.tensor y).Sound where
  unit := by
    simp only [tensor]
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker]
    exact (((Matrix.isUnit_iff_isUnit_det _).mp hx.unit).pow _).mul
      (((Matrix.isUnit_iff_isUnit_det _).mp hy.unit).pow _)
  diag := by
    rintro σ ⟨a,a'⟩
    simp only [tensor, Matrix.kronecker_apply, hx.diag, hy.diag, mul_one]
  tri := by
    rintro σ ⟨a,a'⟩ ⟨b,b'⟩ h
    simp only [tensor, Matrix.kronecker_apply, mul_ne_zero_iff] at h ⊢
    rcases hx.tri _ _ _ h.1 with rfl | ⟨hlt,hle⟩ <;>
      rcases hy.tri _ _ _ h.2 with rfl | ⟨hlt',hle'⟩
    · exact .inl rfl
    · exact .inr ⟨by omega, add_le_add le_rfl hle'⟩
    · exact .inr ⟨by omega, add_le_add hle le_rfl⟩
    · exact .inr ⟨by omega, add_le_add hle hle'⟩
  total := by
    intro σ
    simp only [tensor, Fintype.sum_prod_type, Finset.sum_add_distrib, hy.total,
      Finset.sum_const, ← Finset.smul_sum, hx.total]
  rebate := by
    rintro (j|j)
    · exact valid_tensorReb (hx.rebate j) (valid_passive hy _)
    · exact valid_tensorReb (valid_passive hx _) (hy.rebate j)
  norm_sq := by
    rintro σ ⟨a,a'⟩
    have hmap :
        (x.mat ⊗ₖ y.mat).map (fun w => σ w) =
        x.mat.map (fun w => σ w) ⊗ₖ y.mat.map (fun w => σ w) := by
      ext ⟨i,i'⟩ ⟨j,j'⟩
      simp
    simp only [tensor, hmap, ← Matrix.mul_kronecker_mul, Fintype.sum_prod_type,
      Matrix.kronecker_apply, norm_mul, mul_pow, mul_add, exp_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul (hx.norm_sq σ a) (hy.norm_sq σ a')
      (by positivity) (exp_pos _).le)
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

variable (x y)
variable [Fintype J] [Fintype J']

theorem slots_tensor (a : A × A') :
    (x.tensor y).slots a = x.slots a.1 + y.slots a.2 := by
  simp only [slots, tensor, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    tensorReb, passive, Finset.mem_product, Finset.mem_univ, and_true, true_and]

omit [Fintype A] in
theorem card_slots (a : A) :
    (x.slots a).card = ∑ j, if a ∈ (x.reb j).active then 1 else 0 := by
  simp [slots, Multiset.card_sum, apply_ite]

omit [Fintype A] in
theorem card_slots_le (a : A) :
    (x.slots a).card ≤ Fintype.card J := by
  rw [x.card_slots, Finset.sum_boole, Nat.cast_id]
  exact Finset.card_filter_le ..

omit [Fintype A] in
theorem of_mem_slots {a : A} {z : Slot K} (hz : z ∈ x.slots a) :
    ∃ j, z = (x.reb j).slot := by
  obtain ⟨j,_,h⟩ := Multiset.mem_sum.mp hz
  split at h
  · exact ⟨j, Multiset.mem_singleton.mp h⟩
  · simp at h

theorem row_tensor (top : ℝ) (a : A × A') :
    (x.tensor y).row top a = x.row top a.1 + y.row top a.2 +
      (x.slope a.1 * y.h a.2 + x.h a.1 * y.slope a.2) := by
  simp only [row, slope, tensor, Fintype.sum_sum_type, Finset.sum_add_distrib,
    Sum.elim_inl, Sum.elim_inr, tensorReb, passive,
    Finset.mem_product, Finset.mem_univ, and_true, true_and]
  have l (p : Prop) [Decidable p] (b f : ℝ) :
      (if p then b * (top - (f + y.h a.2)) else (0 : ℝ)) =
      (if p then b * (top - f) else 0) - (if p then b else 0) * y.h a.2 := by
    split <;> ring
  have r (p : Prop) [Decidable p] (b f : ℝ) :
      (if p then b * (top - (x.h a.1 + f)) else (0 : ℝ)) =
      (if p then b * (top - f) else 0) - (if p then b else 0) * x.h a.1 := by
    split <;> ring
  simp only [l, r, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

theorem pred_tensor [Nonempty A] (top : ℝ) :
    Fintype.card A' * ((x.tensor y).pred top - x.pred top) =
      (∑ i, y.row top i)
      + (𝔼 a, x.slope a) * (∑ i, y.h i)
      + (𝔼 a, x.h a) * (∑ i, y.slope i) := by
  unfold pred
  rw [← Finset.univ_product_univ, Finset.expect_product, mul_sub, Finset.mul_expect]
  simp only [Fintype.card_mul_expect]
  simp only [row_tensor, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Finset.expect_add_distrib]
  rw [Fintype.expect_const]
  simp only [← Finset.mul_expect, ← Finset.expect_mul]
  ring

omit [Fintype A] in
theorem active_const (a : A) (c : ℝ) :
    (∑ j, if a ∈ (x.reb j).active then c else 0) = c * (x.slots a).card := by
  rw [x.card_slots, Nat.cast_sum, Finset.mul_sum]
  simp [mul_ite]

theorem mean_slope (hx : x.Sound) (B : ℝ)
    (hb : ∀ j, (x.reb j).slot.band.len = B) :
    (𝔼 a, x.slope a) = Module.finrank ℚ K * (𝔼 a, x.scale a)
      - 2 * B * (𝔼 a, ((x.slots a).card : ℝ)) := by
  simp only [slope, hb, x.active_const, Finset.expect_sub_distrib, ← Finset.mul_expect]
  apply congrArg (· - _)
  rw [Finset.expect_sum_comm]
  have hm (σ) : (𝔼 a, x.len σ a) = 𝔼 a, x.scale a := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hx.total]
  simp only [hm, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Embeddings.card]

omit [Fintype J] in
theorem sound_erase (hx : x.Sound) : x.erase.Sound where
  unit := hx.unit
  diag := hx.diag
  tri := hx.tri
  total := hx.total
  norm_sq := hx.norm_sq
  rebate := fun j => Empty.elim j

theorem pred_erase (top B H : ℝ) (hB : 0 ≤ B)
    (hb : ∀ j, (x.reb j).slot.band.len = B)
    (hh : ∀ j a, (x.reb j).f a ≤ H) :
    x.erase.pred top ≤ x.pred top -
      2 * B * (top - H) * (𝔼 a, ((x.slots a).card : ℝ)) := by
  rw [le_sub_iff_add_le, Finset.mul_expect]
  unfold pred
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro a _
  rw [← x.active_const, row, row]
  simp only [Fintype.sum_empty, add_zero, erase]
  apply add_le_add le_rfl
  refine Finset.sum_le_sum ?_
  intro j _
  rw [hb]
  split
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hh _ _) _) (by positivity)
  · exact le_rfl

theorem sound_root (H w : ℝ) : (root (K := K) H w).Sound where
  unit := isUnit_one
  diag _ _ := Matrix.one_apply_eq _
  tri _ _ _ _ := .inl (Subsingleton.elim ..)
  total _ := rfl
  norm_sq σ a := by
    cases a
    simp [root]
  rebate := fun j => Empty.elim j

theorem pred_root (top H w : ℝ) :
    (root (K := K) H w).pred top = H * (Module.finrank ℚ K * w) := by
  simp [pred, row, root, Embeddings.card]

end Frame

end OAI.NumberTheory.Beal.Calibration.Tree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_TreeMove
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.ScaledModel.Feeds.zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One-letter frames

How to turn an action with its volume certificate (`Act.Vol`) into
a frame, with optional markers. See `TreeFrame.lean` for context.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Tree

open Real NumberField
open scoped BigOperators Classical Kronecker

variable {K : Type} [Field K] [NumberField K]

open Spectral Filter
variable {m : ℕ}

theorem shift_eq (D : ℕ) (i : Letter m) :
    shift D i = 4 * log D + Act.logScale (-2 * log D) i := by
  cases i <;> simp only [shift, inc, Act.logScale, Sum.elim_inl, Sum.elim_inr] <;>
    push_cast <;> ring

namespace Move

variable {s : Input K} {D : ℕ}
variable (a : Move s D) (b : Band)

theorem sound : (a.frame b).Sound where
  unit := a.unit
  diag := a.vol.diag
  tri := a.vol.tri
  total := by
    intro σ
    simp only [frame, shift_eq, Finset.sum_add_distrib, a.vol.total]
  rebate := by
    intro τ
    simp only [frame]
    constructor <;> dsimp
    · exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp a.unit)
    · exact one_mul _
    · simp [Matrix.one_apply]
    · simp [Matrix.one_apply]
    · intro i hi
      by_cases h : a.mark
      · simp [active, h] at hi
        subst i; apply a.cover h
      · simp [active, h] at hi
  norm_sq := by
    intro σ i
    simp only [frame, shift_eq, mul_add, exp_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (a.vol.norm_sq σ i) (exp_pos _).le)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem slots (i : Letter s.m) :
    (a.frame b).slots i = if a.mark then currentSlots s b i else 0 := by
  by_cases h : a.mark
  · simp only [Frame.slots, frame, active, h, ite_true, if_true, Finset.mem_singleton, currentSlots]
    rw [← Finset.sum_filter]
    refine Eq.trans ?_ (Multiset.sum_map_singleton _)
    rw [Multiset.map_map]
    rfl
  · simp [Frame.slots, frame, active, h]

section Galois
variable [IsGalois ℚ K]

theorem count :
    (∑ i, ((a.frame b).slots i).card) =
      if a.mark then Module.finrank ℚ K else 0 := by
  simp only [Frame.card_slots]
  rw [Finset.sum_comm]
  have : Fintype.card Gal(K/ℚ) = Module.finrank ℚ K :=
    (Nat.card_eq_fintype_card.symm.trans (IsGalois.card_aut_eq_finrank _ _))
  by_cases h : a.mark <;> simp [frame, active, h, this]

theorem sum_row (top : ℝ) :
    (∑ i, (a.frame b).row top i) =
      Module.finrank ℚ K * (4 * log D) * (∑ i, a.act.h i) + a.vol.pred
        + (if a.mark then 2 * b.len * (top - a.t) * Module.finrank ℚ K else 0) := by
  simp only [Frame.row, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum, Act.Vol.pred, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [frame, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Embeddings.card]
    ring
  · change (∑ i, ∑ j, if i ∈ ((a.frame b).reb j).active then
        2 * b.len * (top - a.t) else 0) = _
    simp only [Frame.active_const, ← Finset.mul_sum, ← Nat.cast_sum, a.count]
    split <;> simp

theorem sum_slope :
    (∑ i, (a.frame b).slope i) =
      Module.finrank ℚ K * (∑ i : Letter s.m, shift D i)
        - (if a.mark then 2 * b.len * Module.finrank ℚ K else 0) := by
  rw [← Fintype.card_mul_expect, Frame.mean_slope _ (a.sound b) b.len (fun _ => rfl),
    mul_sub, mul_left_comm _ (Module.finrank ℚ K : ℝ), mul_left_comm _ (2 * b.len)]
  simp only [Fintype.card_mul_expect, ← Nat.cast_sum, a.count]
  simp [frame, mul_ite]

end Galois

theorem small_eventually : ∀ᶠ g in atTop, a.Small g := by
  filter_upwards [eventually_all.mpr (fun i => Rate.big_r |a.act.h i|),
    eventually_all.mpr (fun σ => eventually_all.mpr (fun i =>
      Rate.big_r |4 * log D + a.vol.len σ i|)), Rate.big_r |a.t|] with g h l r
  exact ⟨h,l,r⟩

end Move

end OAI.NumberTheory.Beal.Calibration.Tree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_TreeClose
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Packet.fee_taps _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.Packet.scale_tap _root_.OAI.NumberTheory.Beal.Packet.scale_taps _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField Module Spectral WindowPrice
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
variable {s : Input K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}
variable {A : Type}

open Filter OAI.NumberTheory.Transcendence.Arith

variable {U t : ℝ}

section Algebra

variable {q : ℕ} [Fintype A] {S : State s q A} {base : ℝ}

private theorem lower [Nonempty A] (h : Sharp S C D g ε base)
    (pol : Polar s C) (T : Trans s) (m : ℕ)
    (hD : (D^2) ≠ 0) (hdvd : m * T.N ∣ D^2)
    (ht : 0 ≤ t) (htu : t ≤ U) (hU : g.r 12000 + U ≤ g.r 500000)
    (htaper :
      S.resNet C (.pure s U t) m (g.r 500000) + markers S t - g.r (-10000) ≤
        S.cost C (S.pureTest U t))
    (V : (Act.neg s U t T).Vol (-2 * log D))
    (hp : V.pred ≤ (U-t) * finrank ℚ K * (2 * log T.N - s.j) + ε / 7)
    (hm : (Move.neg V).Small g)
    (he : g.r (-1500) ≤ ε / 7) :
    base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7) := by
  have : NeZero q := ⟨((g.n_pos _).trans_le h.q_lo).ne'⟩
  have hpol := pol S U t T m (D^2) (g.r 500000) ht htu
    (fun a => (add_le_add_left (h.d_bounds a).2 U).trans hU) hD hdvd
  have hn := h.upper _ hm
  simp only [Move.test, Move.charge, Move.neg, Bool.false_eq_true, ite_false, if_false, Act.neg_h,
    Finset.sum_neg_distrib, Act.pure_h_sum] at hn
  have e : g.r (-10000) ≤ g.r (-1500) := g.r_strictMono.monotone (by decide)
  unfold target
  linear_combination 2*h.lower + hpol + hn + hp + htaper + 4*he + e

private theorem pure_charge (htu : t ≤ U)
    (V : (Act.pure s U t).Vol (-2 * log D))
    (hp : V.pred = (U-t) * finrank ℚ K * s.j) :
    (Move.pure htu V).charge S = target S U t := by
  rw [target, markers]
  simp only [Move.charge, Move.pure, ite_true, if_true, Act.pure_h_sum, hp]

private theorem minus (h : Sharp S C D g ε base)
    (hl : base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7))
    (he : g.r (-1500) ≤ ε / 7)
    (w : ℝ) (ht : t - w ≤ U)
    (V : (Act.pure s U (t - w)).Vol (-2 * log D))
    (hp : V.pred = (U-(t-w)) * finrank ℚ K * s.j)
    (hm : (Move.pure ht V).Small g) :
    S.cost C (S.pureTest U (t - w)) ≤
      S.cost C (S.pureTest U t) -
        w * (2 * S.b - finrank ℚ K * (s.j + 2 * s.band.len)) + ε := by
  have hh := h.upper _ hm
  rw [pure_charge _ V hp] at hh
  change S.cost C (S.pureTest U (t - w)) ≤ _ at hh
  unfold target markers at hh hl
  linear_combination hh + hl + 2*he + (g.r_pos (-1500)).le

private theorem pureBare (h : Sharp S C D g ε base)
    (hl : base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7))
    (htu : t ≤ U)
    (V : (Act.pure s U t).Vol (-2 * log D))
    (hp : V.pred = (U-t) * finrank ℚ K * s.j)
    (hm : (Move.pure htu V).Small g)
    (hg : g.r 30000 + 5 * (ε / 7) ≤ g.r 40000) :
    S.cost C (S.taps (.pure s U t)) ≤
      S.cost C (S.pureTest U t) - S.budget + g.r 40000 := by
  have hh := h.bare _ hm rfl
  rw [pure_charge _ V hp] at hh
  change S.cost C (S.taps (.pure s U t)) ≤ _ at hh
  linear_combination hh + hl + hg

private theorem idle (h : Sharp S C D g ε base)
    (he : g.r (-1500) ≤ ε / 7)
    (hm : (Move.idle s D).Small g) :
    S.cost C (S.oldMarks + S.taps .idle) +
        S.resCost .idle (D^2) (g.r 500000) ≤
      S.cost C (S.oldMarks + S.taps .idle + S.reserve .idle (D^2) (g.r 500000)) + ε := by
  have hl := h.lower
  have hh := h.upper _ hm
  have hid : (Move.idle s D).charge S = 0 := by
    simp only [Move.charge, Move.idle, Bool.false_eq_true, ite_false, if_false, Act.idle_pred]
    simp [Act.idle]
  rw [hid] at hh
  change S.cost C (S.oldMarks + S.taps .idle) ≤ _ at hh
  unfold State.resNet at hl
  linear_combination hh + hl + 7*he + 5*(g.r_pos (-1500)).le

private theorem mixed (h : Sharp S C D g ε base)
    (hl : base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7))
    (he : g.r (-1500) ≤ ε / 7)
    (v : FinPlace K)
    (ht : 0 ≤ t - (s.flag v).w / 2) (htu : t + (s.flag v).w / 2 ≤ U)
    (V : (Act.mix s U t v).Vol (-2 * log D))
    (hp : V.pred ≤ (U-t) * finrank ℚ K * s.j +
      finrank ℚ K * (s.flag v).w * s.S v + ε / 7)
    (hm : (Move.mix ht htu V).Small g)
    (hg : g.r 30000 + (gap s t v + 6 * (ε / 7)) ≤ g.r 40000) :
    S.cost C (S.mixTest U t v) ≤ S.cost C (S.pureTest U t) + gap s t v + ε ∧
    S.cost C (S.taps (.mix s U t v)) ≤ S.cost C (S.pureTest U t) - S.budget + g.r 40000 := by
  have hv : (Move.mix ht htu V).charge S ≤ target S U t + gap s t v + ε / 7 := by
    unfold target markers gap
    simp only [Move.charge, Move.mix, Act.mix_h_sum, ite_true, if_true]
    linear_combination hp
  constructor
  · have hh := h.upper _ hm
    change S.cost C (S.mixTest U t v) ≤ _ at hh
    linear_combination hh + hv + hl + he
  · have hh := h.bare _ hm rfl
    change S.cost C (S.taps (.mix s U t v)) ≤ _ at hh
    linear_combination hh + hv + hl + hg

end Algebra

private theorem absorb {i j : ℤ} (x : ℝ) (hi : 1 ≤ i) (hij : i < j) :
    ∀ᶠ g : Rate in atTop, g.r i + x ≤ g.r j := by
  filter_upwards [Rate.big_r x, Rate.big_r 2] with g hx h2
  calc g.r i + x
    _ ≤ g.r i + g.r i := add_le_add le_rfl (hx.trans (g.r_strictMono.monotone hi))
    _ = g.r i * 2 := (mul_two _).symm
    _ ≤ g.r i * g.r 1 := mul_le_mul_of_nonneg_left h2 (g.r_pos _).le
    _ ≤ g.r j := by rw [← g.r_add]; exact g.r_strictMono.monotone (by omega)

private theorem multiple {P : ℕ → Prop} {m : ℕ} (hm : 0 < m) (h : ∀ᶠ d in atTop, P d) :
    ∃ D : ℕ, m ∣ D ∧ 1 < D ∧ 1 ≤ log D ∧ P D := by
  have hl : Tendsto (fun d : ℕ => log d) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨d,hd⟩ := eventually_atTop.mp
    ((eventually_gt_atTop 1).and ((hl.eventually (eventually_ge_atTop 1)).and h))
  exact ⟨m*d, dvd_mul_right .., hd (m*d) (Nat.le_mul_of_pos_left _ hm)⟩

theorem calibration_of_selection (sel : Selection s C) (mv : MovesAPI s) (pol : Polar s C)
    (tap : Taper s C.cost) : Calibrated s C := by
  intro U t hwt htu hv hva small M hM
  have ht : 0 ≤ t := (s.band.width_pos.trans hwt).le
  have hw := (sub_le_self t s.band.width_pos.le).trans htu.le
  have h₁ := fun v => sub_nonneg.mpr (hv v).le
  have h₂ := fun v => (hva v).le
  refine .of_forall fun r => ?_
  let ε := r.r (-500)
  have hε : 0 < ε := r.r_pos _
  have hε' : ε ≤ 1 := r.r_zero ▸ r.r_strictMono.monotone (by decide)
  have he : 0 < ε / 7 := by positivity
  -- Choose a negative move and a taper modulus; then the width step.
  obtain ⟨T,hT⟩ := mv.neg U t _ ht htu.le he
  obtain ⟨p,hp,htap⟩ := tap
  obtain ⟨D,hD,hD1,hDl,hMix⟩ := multiple
      (Nat.mul_pos hM (Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hp) 2) T.pos))
      (eventually_all.mpr (fun v : ↥small => mv.mix U t v _ (h₁ v) (h₂ v) he))
  choose V hV using hMix
  obtain ⟨N,hN⟩ := hT (-2 * log D)
  obtain ⟨P,hP⟩ := mv.pure U t ht htu.le (-2 * log D)
  obtain ⟨B,hB⟩ := mv.pure U _ (sub_nonneg.mpr hwt.le) hw (-2 * log D)
  -- All required moves are fixed before g.
  filter_upwards [sel D hD1 hDl ε hε, htap, Rate.small he, Rate.big_r U,
    absorb U (by decide : (1:ℤ) ≤ 12000) (by decide : (12000:ℤ) < 500000),
    (Move.idle s D).small_eventually, (Move.neg N).small_eventually,
    (Move.pure htu.le P).small_eventually, (Move.pure hw B).small_eventually,
    absorb (i := 30000) (j := 40000) (5 * (ε / 7)) (by decide) (by decide),
    eventually_all.mpr (fun v : ↥small =>
      ((Move.mix (h₁ v) (h₂ v) (V v)).small_eventually).and
       (absorb (i := 30000) (j := 40000) (gap s t v + 6 * (ε / 7)) (by decide) (by decide)))]
    with g hs htap' he' hU hU' i n p' b hb m
  have herr : g.r (-1500) ≤ ε / 7 := (g.r_strictMono.monotone (by decide)).trans he'
  have hpos : 0 < D^2 := pow_pos (Nat.zero_lt_one.trans hD1) _
  have hdvd : p^2 * T.N ∣ D := (dvd_mul_left ..).trans hD
  have hdvdp : p ∣ D := dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _) hdvd
  obtain ⟨q,A,f,ne,S,base,h⟩ := hs
  refine ⟨q,A,f,ne,S,D^2,hpos,dvd_pow ((dvd_mul_right ..).trans hD) (by decide),?_⟩
  -- Match the polar lower bound with markers using tapering.
  have hδ : ∃ n : ℕ, (p : 𝓞 K) ∣ S.P.stage.δ ^ n := by
    obtain ⟨k,hk⟩ := h.dvd_pow
    exact ⟨k,(Nat.cast_dvd_cast hdvdp).trans hk⟩
  have hl := lower h pol T (p^2) hpos.ne' (dvd_pow hdvd (by decide)) ht htu.le hU'
    (htap' p hp dvd_rfl S hε' h.toRegular hδ ht htu.le
      (hU.trans (g.r_strictMono.monotone (by decide))))
    N hN n herr
  have hm := fun v : ↥small =>
    mixed h hl herr v (h₁ v) (h₂ v) (V v) (hV v) (m v).1 (m v).2
  exact ⟨h.toRegular, minus h hl herr _ hw B hB b, fun v hv => (hm ⟨v,hv⟩).1,
    pureBare h hl htu.le P hP p' hb, fun v hv => (hm ⟨v,hv⟩).2, idle h herr i⟩

end OAI.NumberTheory.Beal.Calibration.Tree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_TreePrice
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ScaledModel.Feeds.zero _root_.OAI.NumberTheory.Beal.Width.widen_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField Module Spectral WindowPrice
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
variable {s : Input K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}
variable {A J : Type} {l : ℕ}

namespace Run

variable (r : Run s C D g ε)

lemma q_pos : 0 < r.fam.q := lt_of_lt_of_le (g.n_pos _) r.good.q_lo

lemma denom_pos (A : Type) [Fintype A] [Nonempty A] : 0 < r.denom A :=
  mul_pos (mul_pos r.fam.angle.omega_pos (Nat.cast_pos.mpr r.q_pos)) (by positivity)

lemma width_add (n k : ℕ) :
    (r.fam.leaf (n + k)).width = (r.fam.leaf n).width + k * log D := by
  rw [r.good.width_eq, r.good.width_eq n, Nat.cast_add]; ring

lemma root_gap : -g.r (-10000) ≤ r.gap r.root := by
  rw [gap, le_sub_iff_add_le, price, le_div_iff₀ (r.denom_pos Unit)]
  have hx := r.good.launch (g.n 500000)
    (g.n_strictMono.monotone (by decide)) (g.r 11000) (g.r_pos _).le
    (g.r_strictMono.monotone (by decide))
  have hs : (r.data r.root).slots = 0 := by
    funext a
    simp [data, Frame.slots]
  rw [SweepData.test, hs, Packet.markers_zero, zero_add]
  refine Eq.trans_le ?_ hx
  simp only [root, Frame.pred_root, denom, Fintype.card_unit, Nat.cast_one]
  ring

variable [Fintype A] [DecidableEq A] [Fintype J]

/-! ### Across one width step -/

section Widen

variable (x : Node K A J)

private lemma div_transfer {a b c d : ℝ} (hd : 0 < d) (h : a + d * c ≤ b) :
    a / d + c ≤ b / d := by
  simpa only [add_div, mul_div_cancel_left₀ _ hd.ne'] using
    (div_le_div_of_nonneg_right h hd.le)

variable [Nonempty A]

private lemma step (w : A → ℕ) (hx : x.f.Sound)
    (hh : ∀ i, x.f.h i ≤ g.r 500000) :
    r.basic x w + ((𝔼 i, x.f.h i) * finrank ℚ K * (2 * log D) - g.r (-10000)) ≤
      r.net x (fun i => w i + 1) := by
  have h := div_transfer (r.denom_pos A)
    (r.good.step w _ hx.unit x.f.slots (g.r 200000) (g.r_strictMono.monotone (by decide)) _ hh)
  rw [net, le_sub_iff_add_le, ← Finset.expect_mul, Finset.expect_sub_distrib,
    Fintype.expect_const]
  refine Eq.trans_le ?_ h
  rw [basic, Nat.cast_pow, log_pow]
  ring

private lemma div_transfer' {a b c d : ℝ} (hd : 0 < d) (h : a ≤ b + d * c) :
    a / d - c ≤ b / d := by
  rw [sub_le_iff_le_add]
  simpa only [add_div, mul_div_cancel_left₀ _ hd.ne'] using
    (div_le_div_of_nonneg_right h hd.le)

private lemma net_le_basic (w : A → ℕ) (hh : ∀ i, x.f.h i ≤ g.r 500000) :
    r.net x w ≤ r.basic x w := by
  have hD : D ≠ 0 := (Nat.zero_lt_one.trans r.one).ne'
  rw [net, basic]
  apply div_transfer' (r.denom_pos A)
  rw [denom, mul_assoc (_ * _) (Fintype.card A : ℝ), Fintype.card_mul_expect]
  exact r.width.reserve _ _ _ _ _ hh _ (pow_ne_zero _ hD)

private lemma net_lower (hx : x.f.Sound) (hh : ∀ i, x.f.h i ≤ g.r 500000)
    (i : Letter s.m) :
    r.price x + ((𝔼 a, x.f.h a) * finrank ℚ K * shift D i - 2 * g.r (-10000)) ≤
      r.net x (fun a => x.ix a + inc i) := by
  change r.basic x x.ix + _ ≤ _
  have h₁ := r.step x x.ix hx hh
  cases i with
  | inl _ =>
    refine le_trans ?_ (r.step x (fun a => x.ix a + 1) hx hh)
    simp only [shift, inc, Sum.elim_inl, Nat.cast_ofNat]
    linear_combination h₁.trans (r.net_le_basic x _ hh)
  | inr _ =>
    refine le_trans ?_ h₁
    simp only [shift, inc, Sum.elim_inr, Nat.cast_one]
    linear_combination g.r_pos (-10000)

lemma idle_lower (l : ℕ) (hx : x.f.Sound) (hh : ∀ i, x.f.h i ≤ g.r 500000) :
    r.refPrice x - Fintype.card (Letter s.m) * (2 * g.r (-10000)) ≤
      (r.snap l x).resNet C .idle (D^2) (g.r 500000) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => r.net_lower x hx hh i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [← Finset.mul_sum] at h
  rw [refPrice, add_sub_assoc]
  refine h.trans (le_of_eq ?_)
  rw [State.resNet, State.cost, State.taps, State.oldMarks, State.reserve, State.resCost,
    Act.idle]
  simp only [add_zero]
  unfold State.oldSlots
  rw [r.width.slice_reserve, Finset.sum_div, Finset.expect_sum_comm,
    ← Finset.sum_sub_distrib]
  rfl

end Widen

/-! ### Prediction along an edge -/

variable {r} {x : Node K A J}

omit [Fintype J] in
lemma Valid.band_of_label (hx : r.Valid l x) (j : J) :
    ∃ t < l, (x.f.reb j).slot.band = band s g t := by
  obtain ⟨_,h,_⟩ := hx.tags
  exact ⟨_, h j⟩

omit [Fintype J] in
lemma Valid.band_len (hx : r.Valid l x) (j : J) :
    (x.f.reb j).slot.band.len = s.band.len := by
  obtain ⟨t, _, h⟩ := hx.band_of_label j
  rw [h]
  exact Band.len_scale ..

variable [Nonempty A]

private lemma slope_b (hx : r.Valid l x) :
    (𝔼 i, x.f.slope i) = (r.snap l x).b - finrank ℚ K * (4 * log D) := by
  rw [x.f.mean_slope hx.sound _ hx.band_len, State.b, State.width, State.h]
  simp only [snap, Width.Family.packet_leaf, inc, Sum.elim_inl, r.width_add,
    Finset.expect_add_distrib, Fintype.expect_const, hx.scale, ← Finset.mul_expect,
    Nat.cast_ofNat]
  ring

variable (a : Move s D)

private theorem pred_bridge [IsGalois ℚ K] (hx : r.Valid l x) :
    Fintype.card (Letter s.m) *
      ((r.child l x a).f.pred (g.r 200000) + r.gap x) =
    r.refPrice x + a.charge (r.snap l x) := by
  rw [gap, ← add_sub_assoc, add_sub_right_comm, mul_add]
  change _ * ((x.f.tensor (a.frame (r.snap l x).band)).pred _ - x.f.pred _) + _ = _
  rw [Frame.pred_tensor, slope_b hx, a.sum_row, a.sum_slope]
  rw [refPrice, Move.charge, State.band, Band.len_scale]
  simp only [Move.frame, snap]
  split <;> ring

variable (r l x)

omit [Nonempty A] [DecidableEq A] in
private lemma price_scale_aux (z : ℝ) :
    z / r.denom A = Fintype.card (Letter s.m) * (z / r.denom (A × Letter s.m)) := by
  rw [denom, denom, Fintype.card_prod, Nat.cast_mul, ← mul_assoc,
    ← div_div _ _ (Fintype.card (Letter s.m) : ℝ), mul_div_cancel₀ _ (by positivity)]

omit [Nonempty A] in
private lemma price_child :
    (r.snap l x).cost C (a.test (r.snap l x)) =
      Fintype.card (Letter s.m) * r.price (r.child l x a) := by
  let S := r.snap l x
  have slots : (r.data (r.child l x a)).slots =
      if a.mark then S.oldSlots + S.newSlots else S.oldSlots := by
    funext i
    change (x.f.tensor (a.frame S.band)).slots i = _
    rw [Frame.slots_tensor, Move.slots]
    split
    · rfl
    · rw [add_zero]; rfl
  have test : (r.data (r.child l x a)).test = a.test S := by
    rw [SweepData.test, Move.test, slots]
    split
    · rw [Packet.markers_add]; rfl
    · rfl
  rw [State.cost, price, test]
  exact r.price_scale_aux _

omit [Nonempty A] in
private lemma price_child_erase :
    (r.snap l x).cost C ((r.snap l x).taps a.act) =
      Fintype.card (Letter s.m) * r.price (r.child l x a).erase := by
  have hs : (r.data (r.child l x a).erase).slots = 0 := by
    funext i; exact Frame.slots_erase (r.child l x a).f i
  rw [State.cost, price, SweepData.test, hs, Packet.markers_zero, zero_add]
  exact r.price_scale_aux _

private theorem child_count [IsGalois ℚ K] (hm : a.mark = true) :
    Fintype.card (Letter s.m) *
      (𝔼 i, (((r.child l x a).f.slots i).card : ℝ)) =
    Fintype.card (Letter s.m) * (r.snap l x).h + finrank ℚ K := by
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.mul_expect]
  simp only [Fintype.card_mul_expect]
  simp only [child, Frame.slots_tensor, Multiset.card_add, Nat.cast_add, Finset.sum_add_distrib,
    ← Nat.cast_sum, a.count, hm, ite_true, if_true, Finset.expect_add_distrib, Fintype.expect_const]
  simp only [Nat.cast_mul, Nat.cast_id, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← Finset.mul_expect]
  rfl

variable {r l x}
variable [IsGalois ℚ K]

theorem upper_exact (hx : r.Chosen l x)
    (hy : r.Valid (l+1) (r.child l x a)) :
    (r.snap l x).cost C (a.test (r.snap l x)) ≤
      r.refPrice x + a.charge (r.snap l x) +
        Fintype.card (Letter s.m) * g.r (-2000) := by
  rw [price_child, ← pred_bridge a hx.toValid, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := hx.next _ ⟨_,_, inferInstance, inferInstance, inferInstance, inferInstance, _, hy, rfl⟩
  rw [gap, sub_le_iff_le_add'] at h
  rw [add_assoc]
  exact h

theorem bare_exact (hx : r.Chosen l x) (hm : a.mark = true)
    (hy : r.Valid (l+1) (r.child l x a))
    (hy' : r.Valid (l+1) (r.child l x a).erase)
    (hreb : ∀ j i, ((r.child l x a).f.reb j).f i ≤ g.r 12000) :
    (r.snap l x).cost C ((r.snap l x).taps a.act) ≤
      r.refPrice x + a.charge (r.snap l x) - (r.snap l x).budget +
        (Fintype.card (Letter s.m) * g.r (-2000) +
         2 * s.band.len * g.r 12000 *
           (Fintype.card (Letter s.m) * (r.snap l x).h + finrank ℚ K)) := by
  let y := r.child l x a
  have h : r.gap y.erase ≤ _ :=
    hx.next _ ⟨_,_, inferInstance, inferInstance, inferInstance, inferInstance, y.erase, hy', rfl⟩
  rw [gap, sub_le_iff_le_add'] at h
  have hp := y.f.pred_erase (g.r 200000) _ _ s.band.len_pos.le hy.band_len hreb
  rw [price_child_erase, ← pred_bridge a hx.toValid, State.budget, ← child_count l r x a hm]
  refine le_trans (mul_le_mul_of_nonneg_left (h.trans (add_le_add hp le_rfl)) (by positivity)) ?_
  apply le_of_eq
  rw [show (r.snap l x).top = g.r 200000 from rfl]
  ring

end Run
end OAI.NumberTheory.Beal.Calibration.Tree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_TreeValidity
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.ScaledModel.Feeds.zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField Module Spectral WindowPrice
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
variable {s : Input K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}
variable {A J : Type} {l : ℕ}

section Moment

variable {A' : Type} [Fintype A] [Nonempty A] [Fintype A'] [Nonempty A']

private theorem mgf_product (f : A → ℝ) (h : A' → ℝ) :
    mgf g (fun i : A × A' => f i.1 + h i.2) = mgf g f * mgf g h := by
  unfold mgf
  simp only [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_add_distrib,
    Fintype.expect_const]
  simp only [add_sub_add_comm (𝔼 i, f i), mul_add, exp_add]
  simp only [← Finset.mul_expect, ← Finset.expect_mul]

lemma step_sum {i j k : ℤ} (hi : i < k) (hj : j < k) :
    g.r i + g.r j < g.r k := by
  calc g.r i + g.r j
    _ ≤ g.r (k-1) + g.r (k-1) :=
      add_le_add (g.r_strictMono.monotone (by omega)) (g.r_strictMono.monotone (by omega))
    _ < g.r k := by
      rw [← mul_two, show g.r k = g.r (k-1) * g.r 1 by rw [← g.r_add, sub_add_cancel]]
      exact (mul_lt_mul_of_pos_left (lt_trans (by norm_num) g.big) (g.r_pos _))

private theorem mgf_point {x y : ℝ} (hx : |x| ≤ g.r 1) (hy : |y| ≤ g.r 1) :
    exp (g.r (-5200) * (x-y)) ≤ g.r (-10100) + 1 + g.r (-5200) * (x-y) := by
  have h : |g.r (-5200) * (x-y)| ≤ g.r (-5200 + 2) := by
    rw [abs_mul, abs_of_pos (g.r_pos _), g.r_add (-5200) 2]
    apply mul_le_mul_of_nonneg_left _ (g.r_pos _).le
    exact (abs_sub x y).trans ((add_le_add hx hy).trans (step_sum (by decide) (by decide)).le)
  have hh := (abs_le.mp (abs_exp_sub_one_sub_id_le
    (h.trans (g.r_zero ▸ g.r_strictMono.monotone (by decide))))).2
  rw [← sq_abs] at hh
  have h2 := hh.trans (pow_le_pow_left₀ (abs_nonneg _) h 2)
  rw [g.r_pow] at h2
  rw [add_right_comm, ← sub_le_iff_le_add, ← sub_le_iff_le_add]
  exact h2.trans (g.r_strictMono.monotone (by decide))

private theorem mgf_small (f : A → ℝ) (h : ∀ i, |f i| ≤ g.r 1) :
    mgf g f ≤ exp (g.r (-10100)) := by
  have ha : |𝔼 i, f i| ≤ g.r 1 := (Finset.abs_expect_le ..).trans
    (Finset.expect_le Finset.univ_nonempty (fun i _ => h i))
  refine le_trans (Finset.expect_le_expect (fun i _ => mgf_point ha (h i))) ?_
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib,
    Fintype.expect_const, Fintype.expect_const, sub_self, mul_zero, add_zero]
  exact add_one_le_exp _

omit [Nonempty A] in
theorem mgf_tail {f : A → ℝ} (hl : (l:ℝ) ≤ g.r 10000)
    (h : mgf g f ≤ exp (l * g.r (-10100))) :
    (𝔼 i, max ((𝔼 j, f j) - g.r 6000 - f i) 0) ≤ g.r (-9000000) := by
  apply le_of_mul_le_mul_left _ (g.r_pos (-5200))
  have hpt (x y : ℝ) : g.r (-5200) * max (x - g.r 6000 - y) 0 ≤
      exp (-g.r 800) * exp (g.r (-5200) * (x - y)) := by
    rw [← exp_add, mul_max_of_nonneg _ _ (g.r_pos _).le, mul_zero, sub_right_comm,
      mul_sub, ← g.r_add, neg_add_eq_sub (a := g.r 800)]
    refine max_le ?_ (exp_pos _).le
    exact le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)
  rw [Finset.mul_expect]
  refine le_trans (Finset.expect_le_expect (fun i _ => hpt _ _)) ?_
  rw [← Finset.mul_expect]
  refine le_trans (mul_le_mul_of_nonneg_left h (exp_pos _).le) ?_
  rw [← exp_add, ← g.r_add, ← le_log_iff_exp_le (g.r_pos _), g.log_r, neg_add_eq_sub]
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add, sub_eq_add_neg, ← neg_mul]
  have hlog := (log_le_sub_one_of_pos (g.r_pos 1)).trans (sub_le_self _ zero_le_one)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right hl (g.r_pos _).le)
     ((mul_le_mul_of_nonneg_left hlog (by norm_num)).trans (mul_le_mul_of_nonneg_right
      ((by norm_num : _ ≤ (10:ℝ)^30).trans g.big.le) (g.r_pos 1).le))) ?_
  rw [← g.r_add, ← g.r_add]
  exact (step_sum (by decide) (by decide)).le

end Moment

namespace Run

theorem valid_root (r : Run s C D g ε) : r.Valid 0 r.root where
  level := Nat.zero_le _
  sound := Frame.sound_root ..
  ix _ := ⟨le_rfl, le_rfl⟩
  scale _ := rfl
  tags := ⟨Empty.elim, fun j => Empty.elim j, fun {j} => Empty.elim j⟩
  len _ _ := by simp [root, Frame.root]
  h _ := by simp [root, Frame.root]
  rebate j := Empty.elim j
  moment := by simp [mgf, root, Frame.root]

private theorem deviation {x y b : ℝ} (hx : |x - b| ≤ l * g.r 1)
    (hy : |y| ≤ g.r 1) : |x + y - b| ≤ (↑(l+1 : ℕ) : ℝ) * g.r 1 := by
  rw [Nat.cast_add_one, add_mul, one_mul, add_sub_right_comm]
  exact (abs_add_le ..).trans (add_le_add hx hy)

lemma ix_step {n : ℕ} (hn : n ∈ Set.Icc (g.n 500000) (g.n 500000 + 2 * l))
    {m : ℕ} (i : Letter m) :
    n + inc i ∈ Set.Icc (g.n 500000) (g.n 500000 + 2 * (l+1)) := by
  have : inc i ≤ 2 := by cases i <;> simp [inc]
  rw [Set.mem_Icc] at hn ⊢
  omega

variable {r : Run s C D g ε} {x : Node K A J}
variable [Fintype A] [DecidableEq A]

theorem Valid.erase (hx : r.Valid l x) : r.Valid l x.erase := {
  hx with
  sound := x.f.sound_erase hx.sound
  tags := ⟨Empty.elim, fun j => Empty.elim j, fun {j} => Empty.elim j⟩
  rebate := fun j => Empty.elim j }

theorem Valid.child [Fintype J] [Nonempty A] (hx : r.Valid l x)
    (hl : l < g.n 10000) {a : Move s D} (ha : a.Small g) :
    r.Valid (l+1) (r.child l x a) where
  level := hl
  sound := Frame.sound_tensor hx.sound (a.sound _)
  ix i := ix_step (hx.ix i.1) i.2
  scale i := by
    change x.f.scale i.1 + shift D i.2 = 2 * (r.fam.leaf (x.ix i.1 + inc i.2)).width
    rw [hx.scale, r.width_add, mul_add]
    rfl
  len σ i := deviation (hx.len σ i.1) (ha.len σ i.2)
  h i := deviation (hx.h i.1) (ha.h i.2)
  rebate := by
    rintro (j|j) i
    · exact deviation (hx.rebate j i.1) (ha.h i.2)
    · exact deviation (hx.h i.1) ha.rebate
  moment := by
    change mgf g (fun i : A × Letter s.m => x.f.h i.1 + a.act.h i.2) ≤ _
    rw [mgf_product, Nat.cast_add_one, add_mul, one_mul, exp_add]
    exact mul_le_mul hx.moment (mgf_small _ ha.h)
      (Finset.expect_nonneg (fun _ _ => (exp_pos _).le)) (exp_pos _).le
  tags := by
    obtain ⟨tag,hb,hi⟩ := hx.tags
    refine ⟨Sum.elim tag (fun _ => l), ?_, ?_⟩
    · rintro (j|j)
      · exact ⟨(hb j).1.trans (Nat.lt_succ_self _), (hb j).2⟩
      · exact ⟨Nat.lt_succ_self _, rfl⟩
    · rintro (j|j) (k|k) h
      · exact congrArg Sum.inl (hi h)
      · exact ((hb j).1.ne (congrArg Prod.fst h)).elim
      · exact ((hb k).1.ne (congrArg Prod.fst h.symm)).elim
      · exact congrArg Sum.inr (congrArg Prod.snd h)

end Run
end OAI.NumberTheory.Beal.Calibration.Tree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_TreeSelect
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ScaledModel.Feeds.zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField Module Spectral WindowPrice
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
variable {s : Input K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}
variable {A J : Type} {l : ℕ}

namespace Run

section Estimates

variable {i j k : ℤ} {x y : ℝ}

private lemma r_mul (hx : x ≤ g.r i) (hy : y ≤ g.r j)
    (h : 0 ≤ y := by positivity) : x * y ≤ g.r (i+j) :=
  (mul_le_mul hx hy h (g.r_pos _).le).trans_eq (g.r_add ..).symm

private lemma r_two : 2 ≤ g.r 1 :=
  (show (2:ℝ) ≤ 10^30 by norm_num).trans g.big.le

private lemma grow (hx : x ≤ g.r i) (h : i ≤ k := by decide) : x ≤ g.r k :=
  hx.trans (g.r_strictMono.monotone h)

private lemma r_add (hx : x ≤ g.r i) (hy : y ≤ g.r j)
    (hi : i < k := by decide) (hj : j < k := by decide) : x + y ≤ g.r k :=
  (add_le_add hx hy).trans (step_sum hi hj).le

private lemma level_r (hl : l ≤ g.n 10000) : (l:ℝ) ≤ g.r 10000 :=
  (Nat.cast_le.mpr hl).trans_eq (g.cast_n _)

private lemma depth (hl : l ≤ g.n 10000) (h : |x - g.r 11000| ≤ l * g.r 1) :
    x ∈ Set.Icc (g.r 6000) (g.r 12000) := by
  have he := r_mul (level_r hl) (le_refl (g.r 1))
  obtain ⟨hx,hy⟩ := abs_sub_le_iff.mp (h.trans he)
  constructor
  · exact le_of_add_le_add_right
      ((step_sum (by decide) (by decide)).le.trans (sub_le_iff_le_add'.mp hy))
  · exact (sub_le_iff_le_add.mp hx).trans (step_sum (by decide) (by decide)).le

private lemma length (hl : l ≤ g.n 10000) (h : |x - 2*y| ≤ l * g.r 1)
    (hy : y ∈ Set.Icc (g.r 490000) (g.r 510000)) :
    x ∈ Set.Icc 0 (g.r 600000) := by
  have he := r_mul (level_r hl) (le_refl (g.r 1))
  obtain ⟨hx,hx'⟩ := abs_sub_le_iff.mp (h.trans he)
  have hp := (g.r_pos _).le.trans hy.1
  constructor
  · have hlow : g.r (10000+1) ≤ y := (g.r_strictMono.monotone (by decide)).trans hy.1
    linear_combination hx' + hlow + hp
  · exact (sub_le_iff_le_add.mp hx).trans (r_add le_rfl (r_mul r_two hy.2))

variable (r : Run s C D g ε)

private lemma width_bounds {n : ℕ} (hl : l ≤ g.n 10000)
    (hn : n ∈ Set.Icc (g.n 500000) (g.n 500000 + 2 * l)) :
    (r.fam.leaf n).width ∈ Set.Icc (g.r 490000) (g.r 510000) := by
  rw [r.good.width_eq]
  constructor
  · have hn' : g.r 500000 ≤ n := (g.cast_n 500000).symm.trans_le (Nat.cast_le.mpr hn.1)
    apply le_add_of_nonneg_of_le (Leaf.width_nonneg _)
    exact ((g.r_strictMono.monotone (by decide)).trans hn').trans
      (le_mul_of_one_le_right (by positivity) r.log_one)
  · have hn' : (n:ℝ) ≤ g.r 501000 := by
      refine (Nat.cast_le.mpr hn.2).trans ?_
      rw [Nat.cast_add, g.cast_n, Nat.cast_mul, Nat.cast_ofNat]
      exact r_add le_rfl (r_mul r_two (level_r hl))
    exact r_add r.good.width_zero (r_mul hn' r.bounds.step (zero_le_one.trans r.log_one))

private lemma log_lo :
    log (band s g l).lo = (g.r 10000 - l) * g.r 50000 + log s.band.lo := by
  change log (freq g l * s.band.lo) = _
  rw [freq, log_mul (exp_pos _).ne' s.band.pos.ne', log_exp]

private lemma log_hi :
    log (band s g l).hi = (g.r 10000 - l) * g.r 50000 + log s.band.hi := by
  change log (freq g l * s.band.hi) = _
  rw [freq, log_mul (exp_pos _).ne' s.band.hi_pos.ne', log_exp]

include r

private lemma band_lo (hl : l ≤ g.n 10000) :
    exp (-g.r 70000) ≤ (band s g l).lo := by
  rw [← le_log_iff_exp_le (band s g l).pos, log_lo]
  apply le_add_of_nonneg_of_le
  · exact mul_nonneg (sub_nonneg.mpr (level_r hl)) (g.r_pos _).le
  · exact (abs_le.mp (grow r.bounds.band_lo)).1

private lemma band_hi : (band s g l).hi ≤ exp (g.r 70000) := by
  rw [← log_le_iff_le_exp (band s g l).hi_pos, log_hi]
  exact r_add (r_mul (sub_le_self _ (by positivity)) le_rfl) (abs_le.mp r.bounds.band_hi).2

omit r in
private lemma separation {t : ℕ} (ht : t < l) :
    (g.r 10000 - l) * g.r 50000 + g.r 50000 ≤ (g.r 10000 - t) * g.r 50000 := by
  have h : (t:ℝ) + 1 ≤ l := by exact_mod_cast ht
  linear_combination (g.r 50000) * h

private lemma band_apart {t : ℕ} (ht : t < l) :
    (band s g l).hi ≤ (band s g t).lo := by
  rw [← log_le_log_iff (band s g l).hi_pos (band s g t).pos, log_hi, log_lo]
  have h : s.band.len ≤ g.r 50000 := grow r.bounds.band_len
  rw [s.band.len_eq] at h
  linear_combination h + separation (g := g) ht

private lemma freq_bounds {t : ℕ} (ht : t < l) (hl : l ≤ g.n 10000) :
    (band s g t).lo / freq g l ∈ Set.Icc (exp (g.r 49000)) (exp (g.r 70000)) := by
  constructor
  · rw [freq, le_div_iff₀ (exp_pos _), ← exp_add,
      ← le_log_iff_exp_le (band s g t).pos, log_lo]
    have h := step_sum (g := g) (by decide : (49000:ℤ) < 50000) (by decide : (1:ℤ) < 50000)
    linear_combination separation (g := g) ht + h.le + (abs_le.mp r.bounds.band_lo).1
  · have hp : 1 ≤ freq g l :=
      one_le_exp (mul_nonneg (sub_nonneg.mpr (level_r hl)) (g.r_pos _).le)
    exact (div_le_self (band s g t).pos.le hp).trans ((band s g t).lt.le.trans (r.band_hi))

end Estimates

variable {r : Run s C D g ε} {x : Node K A J}
variable [Fintype A] [DecidableEq A] [Fintype J] [IsGalois ℚ K]

private lemma Valid.count (hx : r.Valid l x) : Fintype.card J ≤ g.n 12000 := by
  obtain ⟨tag,h,hi⟩ := hx.tags
  let f : J → Fin l × Gal(K/ℚ) := fun j => (⟨tag j, (h j).1⟩, (x.f.reb j).slot.σ)
  have hf : Function.Injective f := fun _ _ e =>
    hi (congrArg (fun p : Fin l × Gal(K/ℚ) => ((p.1:ℕ),p.2)) e)
  apply (Fintype.card_le_of_injective f hf).trans
  rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, ← Nat.cast_le (α := ℝ), Nat.cast_mul, g.cast_n]
  exact grow (r_mul (level_r hx.level) r.bounds.degree)

variable [Nonempty A]

/-- Sweep hypotheses. -/
private theorem Valid.data_valid (hx : r.Valid l x) : (r.data x).Valid g where
  q_pos := r.q_pos
  angle := r.good.eta_eq
  tame i := r.good.tame _
  width i := r.width_bounds hx.level (hx.ix i)
  base := by
    change (𝔼 i, x.f.h i) - g.r 6000 ∈ _
    constructor
    · exact sub_nonneg.mpr (Finset.le_expect Finset.univ_nonempty
        (fun i _ => (depth hx.level (hx.h i)).1))
    · exact (sub_le_self _ (g.r_pos _).le).trans (Finset.expect_le Finset.univ_nonempty
        (fun i _ => (depth hx.level (hx.h i)).2))
  depth i := (depth hx.level (hx.h i)).2
  top := rfl
  slots _ := rfl
  rebate := hx.sound.rebate
  freq_lo j := by
    obtain ⟨t,ht,h⟩ := hx.band_of_label j
    simp only [data, h]
    exact r.band_lo (ht.le.trans hx.level)
  freq_hi j := by
    obtain ⟨t,_,h⟩ := hx.band_of_label j
    simp only [data, h]
    exact r.band_hi
  apart j k hjk := by
    obtain ⟨tag,h,hi⟩ := hx.tags
    simp only [data, (h j).2, (h k).2]
    rcases lt_trichotomy (tag j) (tag k) with h | h | h
    · exact .inr (.inr (r.band_apart h))
    · exact .inl ⟨congrArg _ h, fun e => hjk (hi (Prod.ext h e))⟩
    · exact .inr (.inl (r.band_apart h))
  count := hx.count
  diag := hx.sound.diag
  tri := hx.sound.tri
  norm_sq σ i := by
    simp only [data, Width.Family.packet_leaf, ← hx.scale]
    exact hx.sound.norm_sq σ i
  total σ := by
    simp only [data, Width.Family.packet_leaf, ← hx.scale]
    exact hx.sound.total σ
  len σ i := length hx.level (hx.len σ i)
    (r.width_bounds hx.level ⟨le_rfl, Nat.le_add_right _ _⟩)
  mean := by simp [data]
  tail := mgf_tail (level_r hx.level) hx.moment

private theorem Valid.gap_le (hx : r.Valid l x) : r.gap x ≤ g.r 7500 := by
  rw [gap, sub_le_iff_le_add', price, denom, mul_comm r.fam.angle.ω]
  exact r.sweep _ hx.data_valid

omit [Nonempty A] in
private theorem Chosen.regular (hx : r.Chosen l x) : (r.snap l x).Regular g ε where
  d_bounds i := by
    have ⟨h,h'⟩ := depth hx.level (hx.h i)
    exact ⟨(g.r_pos _).le.trans h,h'⟩
  top := rfl
  q_lo := r.good.q_lo
  q_hi := r.good.q_hi
  eta := r.good.eta_eq
  width_le i := (r.width_bounds hx.room (ix_step (hx.ix i.1) i.2)).2
  width_flat _ _ _ := rfl
  shaped i := r.good.shaped _
  count i := (x.f.card_slots_le i).trans hx.toValid.count
  len i z hz := by
    obtain ⟨j,rfl⟩ := x.f.of_mem_slots hz
    exact hx.toValid.band_len j
  freq i z hz := by
    obtain ⟨j,rfl⟩ := x.f.of_mem_slots hz
    obtain ⟨t,ht,h⟩ := hx.toValid.band_of_label j
    rw [h]
    exact r.freq_bounds ht hx.level

private theorem Chosen.sharp (hx : r.Chosen l x) :
    Sharp (r.snap l x) C D g ε (r.refPrice x) where
  toRegular := hx.regular
  dvd_pow := r.good.dvd_pow
  lower := by
    refine le_trans ?_ (r.idle_lower x l hx.sound (fun i => grow (depth hx.level (hx.h i)).2))
    exact sub_le_sub_left (grow (r_mul r.bounds.letters (r_mul r_two le_rfl))) _
  upper a ha := by
    refine (upper_exact a hx (hx.toValid.child hx.room ha)).trans ?_
    exact add_le_add le_rfl (grow (r_mul r.bounds.letters le_rfl))
  bare a ha hm := by
    have hy := hx.toValid.child hx.room ha
    refine (bare_exact a hx hm hy hy.erase
      (fun j i => (depth hy.level (hy.rebate j i)).2)).trans ?_
    have hh : (r.snap l x).h ≤ g.r 12000 :=
      Finset.expect_le Finset.univ_nonempty
        (fun i _ => (Nat.cast_le.mpr (hx.regular.count i)).trans_eq (g.cast_n _))
    have hh0 : 0 ≤ (r.snap l x).h := Finset.expect_nonneg (fun _ _ => Nat.cast_nonneg _)
    exact add_le_add le_rfl (r_add (r_mul r.bounds.letters le_rfl)
      (r_mul (r_mul (r_mul r_two r.bounds.band_len s.band.len_pos.le) le_rfl)
        (r_add (k := 13000) (r_mul r.bounds.letters hh) r.bounds.degree)))

private theorem bottleneck (s : ℕ → Set ℝ) (b τ : ℝ) (n : ℕ)
    (h₀ : ∃ x ∈ s 0, b ≤ x)
    (hn : ∀ x ∈ s n, x < b + n * τ) :
    ∃ l < n, ∃ x ∈ s l, ∀ y ∈ s (l+1), y ≤ x + τ := by
  by_contra! h
  have go (l : ℕ) (hl : l ≤ n) : ∃ x ∈ s l, b + l * τ ≤ x := by
    induction l with
    | zero => simpa using h₀
    | succ l ih =>
      obtain ⟨x,hx,hx'⟩ := ih (Nat.le_of_succ_le hl)
      obtain ⟨y,hy,hy'⟩ := h l hl x hx
      refine ⟨y,hy,le_trans ?_ hy'.le⟩
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact add_le_add hx' le_rfl
  obtain ⟨x,hx,hx'⟩ := go n le_rfl
  exact (hn x hx).not_ge hx'

private theorem exists_sharp (r : Run s C D g ε) :
    ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (S : State s q A) (base : ℝ), Sharp S C D g ε base := by
  have h₀ : ∃ y ∈ r.heights 0, -g.r (-10000) ≤ y :=
    ⟨r.gap r.root, ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,_,
      r.valid_root,rfl⟩, r.root_gap⟩
  have hn : ∀ y ∈ r.heights (g.n 10000),
      y < -g.r (-10000) + g.n 10000 * g.r (-2000) := by
    rintro _ ⟨A,J,f,d,ne,fj,x,hx,rfl⟩
    refine hx.gap_le.trans_lt ?_
    rw [g.cast_n, ← g.r_add, neg_add_eq_sub, lt_sub_iff_add_lt]
    exact step_sum (by decide) (by decide)
  obtain ⟨l,hl,_,⟨A,J,f,d,ne,fj,x,hx,rfl⟩,h⟩ := bottleneck _ _ _ _ h₀ hn
  have hc : r.Chosen l x := ⟨hx,hl,h⟩
  exact ⟨_,A,f,ne,_,_,hc.sharp⟩

end Run

open Filter

private theorem eventual_bounds (s : Input K) (D : ℕ) : ∀ᶠ g in atTop, Bounds s D g := by
  filter_upwards [Rate.big_r (Fintype.card (Letter s.m)), Rate.big_r (finrank ℚ K),
    Rate.big_r |log s.band.lo|, Rate.big_r |log s.band.hi|,
    Rate.big_r s.band.len, Rate.big_r (log D)] with g a b c d e f
  exact ⟨a,b,c,d,e,f⟩

theorem selection [IsGalois ℚ K] (s : Input K)
    (width : Width.API C.cost)
    (sweep : ∀ᶠ g in atTop, SweepUpper K g C.cost) :
    Selection s C := by
  intro D hD hL ε hε
  filter_upwards [eventual_bounds s D, sweep, width.eventual D hD ε hε]
    with g b sw f
  obtain ⟨F,hF⟩ := f
  exact Run.exists_sharp ⟨F,hF,hD,hL,b,width,sw⟩

/-- Combining all five component results via selection. -/
theorem calibrate [IsGalois ℚ K] (s : Input K) (C : TestPrice K)
    (width : Width.API C.cost)
    (sweep : ∀ᶠ g in atTop, SweepUpper K g C.cost)
    (moves : MovesAPI s)
    (polar : Polar s C)
    (taper : Taper s C.cost) :
    Calibrated s C :=
  calibration_of_selection (selection s width sweep) moves polar taper

end OAI.NumberTheory.Beal.Calibration.Tree
end
end
end

section
-- module Solutions.OAIQ852BL.WeakComposition
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Degree.Homog.idx_apply _root_.OAI.NumberTheory.Beal.Degree.Homog.mat_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open Finset Real
open scoped BigOperators

namespace OAI.Combinatorics

namespace WeakComposition

variable {n d : ℕ}

lemma le (k : WeakComposition n d) (i : Fin n) : k.val i ≤ d :=
  (single_le_sum (f := k.val) (by intros; omega) (mem_univ i)).trans_eq k.property

lemma more_injective (j : Fin n) : Function.Injective (more (d := d) j) := by
  intro k l h
  apply Subtype.ext
  exact add_right_cancel (congrArg Subtype.val h :
    k.1 + Pi.single j 1 = l.1 + Pi.single j 1)

lemma more_range (j : Fin n) (k : WeakComposition n (d+1)) (h : k.val j ≠ 0) :
    k ∈ Set.range (more j) := by
  have hle : Pi.single j 1 ≤ k.1 := by
    intro i
    by_cases hi : i = j
    · subst i
      rw [Pi.single_eq_same]
      exact Nat.pos_of_ne_zero h
    simp [hi]
  obtain ⟨f, hf⟩ := exists_add_of_le hle
  rw [add_comm _ f] at hf
  have hd := k.property
  simp only [hf, Pi.add_apply, sum_add_distrib, sum_single] at hd
  exact ⟨⟨f, add_right_cancel hd⟩, Subtype.ext hf.symm⟩

lemma sum_val (k : WeakComposition n d) : ∑ j, (k.val j : ℝ) = d := by
  exact_mod_cast k.property

lemma sum_val_add_one (k : WeakComposition n d) : ∑ j, ((k.val j : ℝ) + 1) = d + n := by
  simp [sum_add_distrib, sum_val]

lemma sum_more (F : WeakComposition n (d+1) → ℝ) :
    ∑ k : WeakComposition n d, ∑ j, ((k.val j : ℝ) + 1) * F (more j k)
    = ((d : ℝ) + 1) * ∑ k, F k := by
  have h (j : Fin n) :
      ∑ k : WeakComposition n d, ((k.val j : ℝ) + 1) * F (more j k)
      = ∑ k : WeakComposition n (d+1), (k.val j : ℝ) * F k := by
    apply Fintype.sum_of_injective (more j) (more_injective j)
    · intro k hk
      have hk' : k.val j = 0 := not_ne_iff.mp fun h => hk (more_range _ _ h)
      simp [hk']
    · intro k
      simp [more]
  rw [sum_comm]
  simp_rw [h]
  rw [sum_comm]
  simp_rw [← sum_mul, sum_val]
  rw [mul_sum, Nat.cast_add, Nat.cast_one]

/-- Pólya urn step: if we increment part `j` with probability proportional to
`kⱼ + 1` then uniformity is preserved as degree increases by one. -/
lemma expect_more [NeZero n] (F : WeakComposition n (d+1) → ℝ) :
    𝔼 k : WeakComposition n d, ∑ j, ((k.val j : ℝ) + 1) * F (more j k)
    = ((d : ℝ) + n) * 𝔼 k, F k := by
  have hc := sum_more (n := n) (d := d) (fun _ => 1)
  simp [sum_val_add_one] at hc
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, sum_more, ← mul_div_assoc]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination - (∑ k, F k) * hc

lemma expect_step (d : ℕ) (i : Fin n) (F G : ℕ → ℝ)
    (h : ∀ k : ℕ, (k+1 : ℝ) * (F (k+1) - F k) = G k) :
    𝔼 k : WeakComposition n (d+1), F (k.val i) =
      (𝔼 k : WeakComposition n d, F (k.val i)) + (𝔼 k : WeakComposition n d, G (k.val i)) / (d + n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have : NeZero n := ⟨i.pos.ne'⟩
  apply mul_left_cancel₀ (show (d : ℝ) + n ≠ 0 by positivity)
  rw [← expect_more, mul_add, mul_div_cancel₀ _ (by positivity),
    mul_expect, ← expect_add_distrib]
  apply expect_congr rfl
  intro k _
  rw [← sum_val_add_one k, sum_mul, ← sub_eq_iff_eq_add', ← sum_sub_distrib,
    sum_eq_single_of_mem i (mem_univ i)]
  · simp [more, ← mul_sub, h]
  · intro j _ hji
    simp [more, hji]

lemma expect_zero (i : Fin n) (F : ℕ → ℝ) :
    𝔼 k : WeakComposition n 0, F (k.val i) = F 0 := by
  have : NeZero n := ⟨i.pos.ne'⟩
  have z (k : WeakComposition n 0) : k.val i = 0 := by
    exact Nat.eq_zero_of_le_zero (k.le i)
  simp_rw [z]
  exact Fintype.expect_const _

/-- Each part of a uniform weak composition has mean `d / n`. -/
lemma expect_val (d : ℕ) (i : Fin n) :
    𝔼 k : WeakComposition n d, (k.val i : ℝ) = d / n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have : NeZero n := ⟨i.pos.ne'⟩
  induction d with
  | zero => rw [expect_zero]; simp
  | succ d ih =>
    rw [expect_step d i _ (fun x => (x : ℝ) + 1)]
    · rw [expect_add_distrib, ih, Fintype.expect_const]
      push_cast
      field_simp
    · intro k; push_cast <;> ring

/-- The second moment of one part of a uniform weak composition. -/
lemma expect_sq (d : ℕ) (i : Fin n) :
    𝔼 k : WeakComposition n d, (k.val i : ℝ)^2 = d / n + 2*d*((d : ℝ)-1)/(n*(n+1)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have : NeZero n := ⟨i.pos.ne'⟩
  induction d with
  | zero =>
    rw [expect_zero i (fun x => (x : ℝ)^2)]
    simp
  | succ d ih =>
    rw [expect_step d i (fun x => (x : ℝ)^2) (fun x => 2*(x : ℝ)^2 + 3*x + 1)]
    · rw [expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect,
        expect_val, Fintype.expect_const, ih]
      push_cast
      field_simp
      ring
    · intro k; push_cast <;> ring

/-- The second moment is at most `μ + 2 μ²`, where `μ = d / n`. -/
lemma expect_sq_le (d : ℕ) (i : Fin n) :
    𝔼 k : WeakComposition n d, (k.val i : ℝ)^2 ≤ d / n + 2 * ((d : ℝ) / n)^2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  rw [expect_sq]
  field_simp
  nlinarith [show (0 : ℝ) ≤ d * n by positivity]

end WeakComposition
end OAI.Combinatorics
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_MatrixApprox_PiKronecker
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite Kronecker products

Basic API for Kronecker products indexed by a finite type.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix Function

variable {ι : Type*} [Fintype ι] {μ ν κ : ι → Type*} {R S : Type*}

section
variable [CommMonoidWithZero R]

theorem piKronecker_diagonal [∀ i, DecidableEq (μ i)] (v : ∀ i, μ i → R) :
    piKronecker (fun i => diagonal (v i)) = diagonal (piKVec v) := by
  ext
  simp only [piKronecker_apply, diagonal_apply, Fintype.prod_ite_zero, ← funext_iff,
    piKVec_apply]

end

section
variable [CommSemiring R]

variable [DecidableEq ι]

theorem piKronecker_mulVec [∀ i, Fintype (ν i)]
    (A : ∀ i, Matrix (μ i) (ν i) R) (v : ∀ i, ν i → R) :
    piKronecker A *ᵥ piKVec v = piKVec (fun i => A i *ᵥ v i) := by
  funext x
  exact piKVec_dotProduct (fun i => A i (x i)) v

end

/-! ## Tensor coordinates -/

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Shared_PolyAction_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition of polynomial substitutions

Generic composition and evaluation laws, under a closure condition `ClosedOn` checking
support containment in a chosen monomial list. Their affine specializations on the
monomials of degree `≤ d` have no side conditions.

Also weight estimates for supports, including the following flag preservation. Given
weights per variable, if nonzero entries in the affine map entail input weight ≤
output weight (taking input weight zero for translations), then nonzero entries of
its monomial substitution matrix also entail input weight ≤ output weight (for
additive weights on monomials).

`AGL.sym` is the representation of the affine group on monomial values.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ υ : Type*} {R S : Type*} {I J K : Type*} {d : ℕ}

section

variable [CommMonoid R] [CommMonoid S]

lemma monoEval_prod [Fintype σ] (m : σ →₀ ℕ) (x : σ → R) :
    monoEval m x = ∏ i, (x i) ^ m i :=
  Finsupp.prod_fintype m _ (fun _ => pow_zero _)

lemma monoEval_mul (m : σ →₀ ℕ) (x y : σ → R) :
    monoEval m (x * y) = monoEval m x * monoEval m y := by
  simp [monoEval, mul_pow, Finsupp.prod, Finset.prod_mul_distrib]

end

open MvPolynomial
open scoped Matrix

variable [CommSemiring R] [CommSemiring S]

section subMat

variable (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R)

lemma map_subMat (φ : R →+* S) :
    (subMat out inp f).map φ = subMat out inp (fun i => map φ (f i)) := by
  ext i j
  rw [Matrix.map_apply, subMat_apply, ← coeff_map, map_monoEval, subMat_apply]

variable {out inp f}

variable [Fintype J]

lemma ClosedOn.sum_monomial (h : ClosedOn out inp f) (hi : Function.Injective inp) (i : I) :
    ∑ j, monomial (inp j) (subMat out inp f i j) = monoEval (out i) f :=
  sum_monomial_coeff_on inp hi _ (h i)

lemma map_subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (φ : R →+* S) (x : σ → S) :
    (subMat out inp f).map φ *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval₂Hom φ x (f k)) := by
  funext i
  rw [← map_monoEval, ← h.sum_monomial hi i, map_sum]
  simp_rw [eval₂Hom_monomial]
  rfl

lemma subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (x : σ → R) :
    subMat out inp f *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval x (f k)) :=
  map_subMat_mulVec_monoEval hi h (.id R) x

end subMat

section affine

variable [Fintype σ] (M : Matrix τ σ R) (b : τ → R)

lemma eval_affine (x : σ → R) (i : τ) :
    eval x (affine M b i) = (M *ᵥ x + b) i :=
  eval₂Hom_affine M b (.id R) x i

lemma map_affine (φ : R →+* S) (i : τ) :
    map φ (affine M b i) = affine (M.map φ) (φ ∘ b) i := by
  simp [affine]

lemma affine_diagonal [DecidableEq σ] (a : σ → R) :
    affine (Matrix.diagonal a) 0 = (C ∘ a) * X := by
  funext i
  simp [affine, Matrix.diagonal_apply, apply_ite C]

lemma monoEval_affine_diagonal [DecidableEq σ] (a : σ → R) (m : σ →₀ ℕ) :
    monoEval m (affine (Matrix.diagonal a) 0) = monomial m (monoEval m a) := by
  rw [affine_diagonal, monoEval_mul, Function.comp_def, ← map_monoEval, monoEval_X,
    C_mul_monomial, mul_one]

end affine

end OAI.NumberTheory.Transcendence.PolyAction

/-!
## Affine group on monomials

The representation on monomial evaluations and its polynomial formula.
In positive characteristic, still uses ordinary monomials (do not identify
it with a symmetrized tensor power via division).
-/
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Action
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open OAI.Combinatorics

open OAI.NumberTheory.Transcendence.PolyAction Matrix

variable {n : ℕ}
variable {R S : Type} [CommSemiring R] [CommSemiring S]

namespace Homog

variable {d : ℕ}

variable (d) (A B : Matrix (Fin n) (Fin n) R)

theorem mat_map (φ : R →+* S) : (mat d A).map φ = mat d (A.map φ) := by
  simp [mat, map_subMat, map_affine, Function.comp_def]
  rfl

theorem monoEval_idx (x : Fin n → R) (m : WeakComposition n d) :
    monoEval (idx m) x = mon d x m := monoEval_prod _ _

theorem action (x : Fin n → R) : mat d A *ᵥ mon d x = mon d (A *ᵥ x) := by
  have e := subMat_mulVec_monoEval idx_inj (closed d A) x
  simp_rw [monoEval_idx, eval_affine, add_zero] at e
  exact e

theorem mat_diagonal (x : Fin n → R) :
    mat d (diagonal x) = diagonal (mon d x) := by
  ext a b
  simp [mat, subMat_apply, monoEval_affine_diagonal, monoEval_idx,
    MvPolynomial.coeff_monomial, idx_inj.eq_iff, diagonal_apply]

variable [NeZero n]

theorem mon_zero (x : Fin n → R) : mon d x (hub d) = x 0 ^ d := by
  simp [mon, hub, Pi.single_apply]

theorem mon_single : mon d (Pi.single (0 : Fin n) (1 : R)) = Pi.single (hub d) 1 := by
  funext m
  by_cases hm : m = hub d
  · rw [hm, Pi.single_eq_same, mon_zero, Pi.single_eq_same, one_pow]
  rw [Pi.single_eq_of_ne hm]
  obtain ⟨i, hi, hp⟩ : ∃ i ≠ 0, m.val i ≠ 0 := by
    by_contra! h
    apply hm
    have e : m.val 0 = d :=
      (Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (fun _ _ hi => h _ hi)).symm.trans m.2
    exact Subtype.ext (funext fun i => by
      by_cases hi : i = 0 <;> simp [hub, hi, e, h])
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Pi.single_eq_of_ne hi, zero_pow hp])

theorem toHub (h : ∀ i, A i 0 = 1) (m : WeakComposition n d) :
    mat d A m (hub d) = 1 := by
  have e := congrFun (action d A (Pi.single 0 1)) m
  rw [mon_single] at e
  simpa [mon, h] using e

open MvPolynomial in
theorem fromHub (h : ∀ i, A 0 i = 1) (m : WeakComposition n d) :
    mat d A (hub d) m = (Nat.multinomial Finset.univ m.val : R) := by
  have ha : affine A 0 0 = ∑ i, X i := by simp [affine, h]
  rw [mat, subMat_apply, monoEval_idx, mon_zero, ha]
  rw [coeff_sum_X_pow_of_fintype,
    Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [idx_apply, m.property, ↓reduceIte]
  rw [← Finsupp.multinomial_of_support_subset (Finset.subset_univ _)]
  rfl

end Homog

open OAI.NumberTheory.Transcendence.MatrixApprox

variable {I : Type} [Fintype I] (d : I → ℕ)
variable (G : I → GL (Fin n) R)

variable [DecidableEq I]

theorem rep_apply (m l : Keys n d) :
    rep d G m l = ∏ i, Homog.mat (d i) (G i).val (m i) (l i) := rfl

theorem rep_action (x : I → Fin n → R) :
    (rep d G).val *ᵥ blockMon d x = blockMon d (fun i => (G i).val *ᵥ x i) := by
  have e := piKronecker_mulVec (fun i => Homog.mat (d i) (G i).val)
    (fun i => Homog.mon (d i) (x i))
  simp_rw [Homog.action] at e
  exact e

theorem rep_diagonal (x : I → Fin n → R) (hg : ∀ i, (G i).val = diagonal (x i)) :
    (rep d G).val = diagonal (blockMon d x) := by
  change piKronecker (fun i => Homog.mat (d i) (G i).val) = _
  simp_rw [hg, Homog.mat_diagonal]
  exact piKronecker_diagonal _

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_LegSum
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_power _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_tap _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.Leg.power_const _root_.OAI.NumberTheory.Beal.Cone.Leg.power_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero _root_.OAI.NumberTheory.Beal.Degree.Lines.act_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
namespace OAI.NumberTheory.Beal.Cone.Leg

variable {L : PriceModel} {X Y : Type} {ι : Type*}

theorem space_sum (s : Finset ι) (M : ι → Leg L X) :
    (∑ i ∈ s, M i).space = ∏ i ∈ s, (M i).space := by
  classical
  induction s using Finset.induction_on <;> simp [*]

-- See also `BoseSlice.atSite_sum`.
theorem place_sum (s : Finset ι) (M : ι → Leg L X) (a : Plane) :
    (∑ i ∈ s, M i).atSite a = ∑ i ∈ s, (M i).atSite a :=
  map_sum (⟨⟨fun m : Leg L X => m.atSite a, atSite_zero _⟩,
    fun _ _ => atSite_add ..⟩ : Leg L X →+ Body L X) M s

theorem prod_mem_sum (s : Finset ι) {M : ι → Leg L X} {f : ι → X → L.K}
    (hf : ∀ i ∈ s, f i ∈ (M i).space) :
    ∏ i ∈ s, f i ∈ (∑ i ∈ s, M i).space := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one _
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, space_add]
    exact Submodule.mul_mem_mul (hf a (Finset.mem_insert_self ..))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

open scoped Pointwise in
theorem gen_sum {I : Type} [Fintype I] {M : I → Leg L X} {D : I → Type}
    {f : ∀ i, D i → X → L.K}
    (h : ∀ i, (M i).Gen (f i)) :
    (∑ i, M i).Gen (fun k : ∀ i, D i => ∏ i, f i (k i)) := by
  rw [Gen, space_sum]
  unfold Gen at h
  simp_rw [← h]
  rw [Submodule.prod_span]
  congr 1
  ext u
  rw [Set.mem_finsetProd]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨fun i => f i (k i), fun _ => ⟨_,rfl⟩, rfl⟩
  · rintro ⟨g,hg,rfl⟩
    choose k hk using fun i => Set.mem_range.mp (hg (Finset.mem_univ i))
    exact ⟨k, Finset.prod_congr rfl (fun i _ => hk i)⟩

end OAI.NumberTheory.Beal.Cone.Leg
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_PowerBody
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Degree.Lines.act_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone.Body
open Real

variable {L : PriceModel} {X Y : Type} [Finite X] {f : X → L.K}

/-- Sending powers, frame form. -/
theorem wire_power [Costs] {v : X → Y} {s : ℝ}
    (hv : ∀ x y, v x = v y → f x = f y)
    (hs : 0 < s) (hf : ∀ x, L.av (f x) ≤ exp (-s)) (a p : Plane) :
    (tap L a v + (Leg.power L f).atSite p).FrameLE (tap L a v)
      (boseCost (dist a p) s) := by
  by_cases h : a = p
  · subst p
    rw [dist_self, boseCost_zero_left]
    apply frameLE_of_le
    rw [← Leg.tap_atSite, ← Leg.atSite_add]
    exact Leg.atSite_mono ((Leg.closed_tap v).add_le le_rfl (Leg.power_le_tap hv)) _
  have g := Leg.gen_power_card (fun x => (hf x).trans (exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)))
  refine (Costs.wire g v ?_ (fun i => i.val * s) ?_ h).mono ?_
  · intro x y e i
    simp only [Pi.pow_apply, hv x y e]
  · intro i x
    rw [Pi.pow_apply, map_pow, ← mul_neg, exp_nat_mul]
    exact pow_le_pow_left₀ (L.av.nonneg _) (hf x) _
  · simpa only [← Fin.sum_univ_eq_sum_range] using geom_le_boseCost
      (d := dist a p) dist_nonneg hs (Nat.card X)

section
omit [Finite X]

/-- Simultaneous summation under common context, each estimate assuming that context. -/
theorem frameLE_context_sum {I : Type*} (S : Finset I) (b : Body L X)
    {f g : I → Body L X} {e : I → ℝ}
    (h : ∀ i ∈ S, (b + f i).FrameLE (b + g i) (e i)) :
    (b + ∑ i ∈ S, f i).FrameLE (b + ∑ i ∈ S, g i) (∑ i ∈ S, e i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ _ _ _ _
    simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ← add_assoc,
      ← add_assoc b]
    refine ((h a (Finset.mem_insert_self ..)).add_right _).trans ?_
    rw [add_comm b (g a), add_assoc, add_assoc]
    exact (ih fun i hi => h i (Finset.mem_insert_of_mem hi)).add_left _

/-- Summing simultaneous additions under a common context. -/
theorem frameLE_pay_sum {I : Type*} (S : Finset I) (b : Body L X)
    {f : I → Body L X} {e : I → ℝ}
    (h : ∀ i ∈ S, (b + f i).FrameLE b (e i)) :
    (b + ∑ i ∈ S, f i).FrameLE b (∑ i ∈ S, e i) := by
  simpa using frameLE_context_sum S b (f := f) (e := e) (g := fun _ => 0)
    (fun i hi => (add_zero b).symm ▸ h i hi)

end

end OAI.NumberTheory.Beal.Cone.Body
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_SingularValues
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree

open Real Matrix

variable {K n : Type} [Field K]

/-- Finite sum version of the ultrametric bound. -/
theorem av_sum_le {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {s : Finset n} {f : n → K} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ s, v (f i) ≤ r) :
    v (∑ i ∈ s, f i) ≤ r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa
  · exact (hv.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

variable (v : AbsoluteValue K ℝ)

section log

theorem exp_sp (x : Kˣ) : exp (sp v x) = v x := exp_log (v.pos x.ne_zero)

theorem sp_mul (x y : Kˣ) : sp v (x*y) = sp v x + sp v y := by
  apply exp_injective
  rw [exp_add, exp_sp, exp_sp, exp_sp, Units.val_mul, map_mul]

theorem sp_inv (x : Kˣ) : sp v x⁻¹ = -sp v x :=
  eq_neg_of_add_eq_zero_left (by rw [← sp_mul, inv_mul_cancel, sp_one])

theorem sp_prod (s : Finset n) (d : n → Kˣ) : sp v (∏ i ∈ s, d i) = ∑ i ∈ s, sp v (d i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, sp_one]
  | @insert i s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, sp_mul, ih]

theorem sp_surjective (h : ∀ x : ℝ, 0 < x → ∃ a, v a = x) :
    Function.Surjective (sp v) := by
  intro x
  obtain ⟨a, ha⟩ := h _ (exp_pos x)
  exact ⟨Units.mk0 a (v.pos_iff.mp <| ha.symm ▸ exp_pos x), exp_injective ((exp_sp ..).trans ha)⟩

end log

variable [DecidableEq n] [Fintype n]

theorem exp_lcd (A : GL n K) : exp (lcd v A) = v A.val.det := exp_sp ..

theorem lcd_mul (A B : GL n K) : lcd v (A*B) = lcd v A + lcd v B := by
  unfold lcd
  rw [map_mul, sp_mul]

theorem lcd_inv (A : GL n K) : lcd v A⁻¹ = -lcd v A := by
  unfold lcd
  rw [map_inv, sp_inv]

theorem dia_val (d : n → Kˣ) : (dia d).val = diagonal (fun i => (d i : K)) := rfl

theorem dia_mul (d : n → Kˣ) (A : GL n K) (i j : n) :
    (dia d * A) i j = d i * A i j :=
  diagonal_mul ..

theorem mul_dia (A : GL n K) (d : n → Kˣ) (i j : n) :
    (A * dia d) i j = A i j * d j :=
  mul_diagonal ..

theorem lcd_dia (d : n → Kˣ) : lcd v (dia d) = ∑ i, sp v (d i) := by
  apply exp_injective
  rw [exp_lcd, dia_val, det_diagonal, map_prod, exp_sum]
  exact Finset.prod_congr rfl fun i _ => (exp_sp ..).symm

/-- Column Hadamard bound. -/
theorem av_det_le (hv : IsNonarchimedean v) (A : Matrix n n K)
    (b : n → ℝ) (h : ∀ i j, v (A i j) ≤ b j) :
    v A.det ≤ ∏ j, b j := by
  rw [det_apply']
  apply av_sum_le hv (Finset.prod_nonneg fun i _ => (v.nonneg _).trans (h i i))
  intro σ _
  have : v (σ.sign : ℤ) = 1 := by
    rcases Int.units_eq_one_or (σ.sign) with h | h <;> rw [h] <;> simp [v.map_neg]
  rw [map_mul, this, one_mul, map_prod]
  exact Finset.prod_le_prod (fun i _ => v.nonneg _) fun i _ => h _ _

variable {v} {A B : GL n K} {a b : ℝ}

theorem Size.det_le (hA : Size v A a) (hv : IsNonarchimedean v) :
    exp (lcd v A) ≤ a ^ Fintype.card n := by
  rw [exp_lcd]
  simpa only [Finset.prod_const, Finset.card_univ] using av_det_le v hv _ (fun _ => a) hA

theorem Size.mul (hA : Size v A a) (hv : IsNonarchimedean v) (hB : Size v B b) :
    Size v (A * B) (a * b) := by
  intro i j
  rw [Units.val_mul, Matrix.mul_apply]
  have ha : 0 ≤ a := (v.nonneg _).trans (hA i j)
  have hb : 0 ≤ b := (v.nonneg _).trans (hB i j)
  apply av_sum_le hv (mul_nonneg ha hb)
  intro k _
  rw [map_mul]
  exact mul_le_mul (hA i k) (hB k j) (v.nonneg _) ha

theorem size_one : Size v (1 : GL n K) 1 := by
  intro i j
  rw [Units.val_one, Matrix.one_apply]
  split <;> simp

theorem size_dia (d : n → Kˣ) (h : ∀ i, sp v (d i) ≤ b) :
    Size v (dia d) (exp b) := by
  intro i j
  rw [dia_val, diagonal_apply]
  split
  · rw [← exp_sp, exp_le_exp]
    exact h i
  · rw [map_zero]; exact (exp_pos _).le

theorem iso_one : Iso v (1 : GL n K) := ⟨size_one, inv_one (G := GL n K) ▸ size_one⟩

theorem Iso.inv (hA : Iso v A) : Iso v A⁻¹ := ⟨hA.2, inv_inv A ▸ hA.1⟩

theorem Iso.mul (hA : Iso v A) (hv : IsNonarchimedean v) (hB : Iso v B) : Iso v (A * B) := by
  constructor
  · simpa only [one_mul] using hA.1.mul hv hB.1
  · rw [_root_.mul_inv_rev]
    simpa only [one_mul] using hB.2.mul hv hA.2

theorem Iso.lcd_zero (hA : Iso v A) (hv : IsNonarchimedean v) : lcd v A = 0 :=
  le_antisymm (by simpa only [one_pow, exp_le_one_iff] using hA.1.det_le hv)
    (by simpa only [one_pow, exp_le_one_iff, lcd_inv, neg_nonpos] using hA.2.det_le hv)

theorem Iso.mk (hv : IsNonarchimedean v) (hA : Size v A 1) (h : v A.val.det = 1) : Iso v A := by
  refine ⟨hA, ?_⟩
  intro i j
  rw [← mul_one (v _), ← h, ← map_mul]
  have Hd := det_updateCol_sum A.val i (fun k => (A⁻¹) k j)
  rw [← smul_eq_mul, ← Hd]
  rw [h, ← Finset.prod_const_one (s := Finset.univ (α := n))]
  apply av_det_le v hv _ (fun _ => 1)
  intro k l
  rw [updateCol_apply]
  split
  · have hone : (A * A⁻¹) k j = ∑ i, (A⁻¹) i j • A k i := by
      rw [Units.val_mul, Matrix.mul_apply]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)
    rw [← hone, mul_inv_cancel]
    exact size_one k j
  · exact hA k l

theorem Tri.det {ρ : n → ℕ} {M : Matrix n n K} (h : Tri ρ M) :
    M.det = ∏ i, M i i := by
  rw [det_apply', Finset.sum_eq_single_of_mem (1 : Equiv.Perm n) (Finset.mem_univ _) ?_]
  · simp
  intro σ _ hσ
  apply mul_eq_zero_of_right
  by_contra! hn
  apply hσ
  have hm (i) := h (σ i) i (Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ _))
  ext i
  change σ i = i
  by_contra hi
  apply (Equiv.sum_comp σ ρ).not_lt
  exact Finset.sum_lt_sum
    (fun i _ => (hm i).elim (fun e => le_of_eq (congrArg ρ e)) le_of_lt)
    ⟨i, Finset.mem_univ _, (hm i).resolve_left hi⟩

section echelon

private theorem mul_swap_col (A : GL n K) (i j k l : n) :
    (A * GeneralLinearGroup.swap K i j) k l = A k (Equiv.swap i j l) :=
  congrFun (vecMul_swap i j (A k)) l

private theorem iso_swap (i j : n) : Iso v (GeneralLinearGroup.swap K i j) := by
  have H : Size v (GeneralLinearGroup.swap K i j) 1 := by
    intro k l
    rw [← one_mul (GeneralLinearGroup.swap K i j), mul_swap_col]
    exact size_one k _
  exact ⟨H, H⟩

/-- Add multiples of column i to each column. -/
private theorem shear (hv : IsNonarchimedean v) (i : n) (x : n → K)
    (h : ∀ j, v (x j) ≤ 1) (h0 : x i = 0) :
    ∃ Q : GL n K, Iso v Q ∧ ∀ (A : GL n K) k l, (A*Q) k l = A k l + A k i * x l := by
  let Y : Matrix n n K := .of fun k l => if k = i then x l else 0
  let M : Matrix n n K := 1 + Y
  have hd : M.det = 1 := by
    have ht : Tri (fun j => if j = i then 0 else 1) M := by
      intro k l hn
      refine or_iff_not_imp_left.mpr fun hkl => ?_
      by_cases hk : k = i
      · subst k; simp [Ne.symm hkl]
      · exact (hn (by simp [M, Y, hkl, hk])).elim
    rw [ht.det]
    exact Finset.prod_eq_one fun k _ => by
      by_cases hk : k = i
      · subst k; simp [M, Y, h0]
      · simp [M, Y, hk]
  let Q := GeneralLinearGroup.mkOfDetNeZero M (hd ▸ one_ne_zero)
  refine ⟨Q, Iso.mk hv ?_ ?_, ?_⟩
  · intro k l
    have hY : v (Y k l) ≤ 1 := by
      dsimp [Y]
      split
      · exact h _
      · simp
    exact (hv _ _).trans (max_le (@size_one _ _ _ v _ _ k l) hY)
  · change v M.det = 1
    rw [hd, map_one]
  · intro A k l
    change (A.val * (1 + Y)) k l = _
    rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply]
    simp [Y]

/-- One pivot on a trailing square s, not affecting earlier columns. -/
private theorem pivot (hv : IsNonarchimedean v) (A : GL n K)
    (s : Finset n) (hs : s.Nonempty)
    (hzero : ∀ k l, k ∉ s → l ∈ s → A k l = 0) :
    ∃ i ∈ s, ∃ Q : GL n K, Iso v Q ∧
      (∀ k l, l ∉ s → (A*Q) k l = A k l) ∧
      (∀ k l, k ∉ s → l ∈ s → (A*Q) k l = 0) ∧
      (∀ l ∈ s, i ≠ l → (A*Q) i l = 0) ∧
      (∀ k, v ((A*Q) k i) ≤ v ((A*Q) i i)) := by
  obtain ⟨⟨i,j⟩, hij, hmax⟩ :=
    Finset.exists_max_image _ (fun r : n × n => v (A r.1 r.2)) (hs.product hs)
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  have perm {l} (hl : l ∈ s) : Equiv.swap i j l ∈ s := by
    by_cases hil : l = i
    · rw [hil, Equiv.swap_apply_left]; exact hj
    by_cases hjl : l = j
    · rw [hjl, Equiv.swap_apply_right]; exact hi
    rwa [Equiv.swap_apply_of_ne_of_ne hil hjl]
  let W := GeneralLinearGroup.swap K i j
  let B := A * W
  have b k l : B k l = A k (Equiv.swap i j l) := mul_swap_col ..
  have bz k l hk hl : B k l = 0 := (b k l).trans (hzero _ _ hk (perm hl))
  have bm k l (hl : l ∈ s) : v (B k l) ≤ v (B i i) := by
    by_cases hk : k ∈ s
    · rw [b, b, Equiv.swap_apply_left]
      exact hmax (k,Equiv.swap i j l) (Finset.mem_product.mpr ⟨hk, perm hl⟩)
    rw [bz k l hk hl, map_zero]
    exact v.nonneg _
  let x l := if l ∈ s ∧ i ≠ l then -(B i l / B i i) else 0
  have hx l : v (x l) ≤ 1 := by
    unfold x
    split
    · rename_i hl
      rw [v.map_neg, map_div₀]
      exact div_le_one_of_le₀ (bm _ _ hl.1) (v.nonneg _)
    · simp
  have xi : x i = 0 := ite_eq_right (fun h => h.2 rfl)
  obtain ⟨Y, iy, Hy⟩ := shear hv i x hx xi
  have col k l : (A*(W*Y)) k l = B k l + B k i * x l := by
    rw [← mul_assoc]; exact Hy ..
  refine ⟨i, hi, W*Y, (iso_swap ..).mul hv iy, ?_, ?_, ?_, ?_⟩
  · intro k l hl
    have : x l = 0 := ite_eq_right (fun h => hl h.1)
    rw [col, this, mul_zero, add_zero, b, Equiv.swap_apply_of_ne_of_ne]
    · exact ne_of_mem_of_not_mem hi hl |>.symm
    · exact ne_of_mem_of_not_mem hj hl |>.symm
  · intro k l hk hl
    rw [col, bz _ _ hk hl, bz _ _ hk hi, zero_mul, add_zero]
  · intro l hl hil
    rw [col]
    by_cases h : B i i = 0
    · have hm := bm i l hl
      rw [h, map_zero] at hm
      rw [h, zero_mul, add_zero]
      exact not_not.mp fun h' => (v.pos h').not_ge hm
    · dsimp only [x]
      rw [ite_eq_left (And.intro hl hil), mul_neg, mul_div_cancel₀ _ h, add_neg_cancel]
  · intro k
    rw [col, col i, xi, mul_zero, add_zero, mul_zero, add_zero]
    exact bm _ _ hi

private theorem echelon (hv : IsNonarchimedean v) (A : GL n K)
    (s : Finset n) (hzero : ∀ k l, k ∉ s → l ∈ s → A k l = 0) :
    ∃ (Q : GL n K) (ρ : n → ℕ), Iso v Q ∧ (∀ k, ρ k ≤ s.card) ∧
      (∀ k l, l ∉ s → (A*Q) k l = A k l) ∧
      (∀ k l, l ∈ s → v ((A*Q) k l) ≤ v ((A*Q) l l)) ∧
      (∀ k l, l ∈ s → (A*Q) k l ≠ 0 → k ∈ s ∧ (k = l ∨ ρ k < ρ l)) := by
  induction s using Finset.strongInductionOn generalizing A with | _ s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine ⟨1, fun _ => 0, iso_one, ?_⟩; simp
  obtain ⟨i,hi,Y,iy,yoff,yz,yz',yi⟩ := pivot hv A s hs hzero
  have hz k l (hk : k ∉ s.erase i) (hl : l ∈ s.erase i) : (A*Y) k l = 0 := by
    obtain ⟨hli,hls⟩ := Finset.mem_erase.mp hl
    by_cases e : k = i
    · subst k; exact yz' _ hls hli.symm
    · exact yz _ _ (fun h => hk (Finset.mem_erase.mpr ⟨e,h⟩)) hls
  obtain ⟨Z,ρ,iz,hρ,zoff,zb,zt⟩ := ih _ (Finset.erase_ssubset hi) (A*Y) hz
  have ρlt k : ρ k < s.card := (hρ k).trans_lt (Finset.card_erase_lt_of_mem hi)
  have ci k := zoff k i (Finset.notMem_erase _ _)
  refine ⟨Y*Z, fun k => if k=i then s.card else ρ k, iy.mul hv iz, ?_⟩
  rw [← mul_assoc]
  refine ⟨fun k => ?_, fun k l hl => ?_, fun k l hl => ?_, fun k l hl hn => ?_⟩
  · beta_reduce
    split
    · exact le_rfl
    · exact (ρlt k).le
  · exact (zoff k l (fun h => hl (Finset.mem_erase.mp h).2)).trans (yoff k l hl)
  · by_cases h : l = i
    · subst l; rw [ci, ci]; exact yi k
    · exact zb _ _ (Finset.mem_erase.mpr ⟨h,hl⟩)
  · by_cases h : l = i
    · subst l
      rw [ci] at hn
      have hk : k ∈ s := not_not.mp fun h => hn (yz _ _ h hi)
      refine ⟨hk, or_iff_not_imp_left.mpr fun h => ?_⟩
      simpa only [ite_eq_right h, ite_eq_left] using ρlt k
    · obtain ⟨hk,r⟩ := zt _ _ (Finset.mem_erase.mpr ⟨h,hl⟩) hn
      obtain ⟨hki,hks⟩ := Finset.mem_erase.mp hk
      exact ⟨hks, by simpa only [ite_eq_right hki, ite_eq_right h] using r⟩

end echelon

theorem exists_sing_tri (hv : IsNonarchimedean v) (A : GL n K) :
    ∃ d, Sing v A d ∧ TDiag v A d := by
  obtain ⟨Q,ρ,iq,_,_,hb,ht⟩ := echelon hv A Finset.univ (by simp)
  let B := A*Q
  have t : Tri ρ B.val := fun i j h => (ht i j (Finset.mem_univ _) h).2
  have hb' i j : v (B i j) ≤ v (B j j) := hb i j (Finset.mem_univ _)
  have nd : B.val.det ≠ 0 := (GeneralLinearGroup.det B).ne_zero
  rw [t.det, Finset.prod_ne_zero_iff] at nd
  let d i := Units.mk0 (B i i) (nd i (Finset.mem_univ _))
  refine ⟨d, ?_, Q, ρ, iq, t, fun _ => rfl⟩
  let P := B * dia (d⁻¹)
  have bp : P * dia d = B := by dsimp only [P]; rw [map_inv, inv_mul_cancel_right]
  have pd : P.val.det = 1 := by
    apply mul_right_cancel₀ (show (dia d).val.det ≠ 0 from (GeneralLinearGroup.det (dia d)).ne_zero)
    rw [one_mul, ← det_mul, ← Units.val_mul, bp, t.det, dia_val, det_diagonal]
    rfl
  refine ⟨P,Q⁻¹,Iso.mk hv ?_ (by rw [pd,map_one]),iq.inv,?_⟩
  · intro i j
    apply le_of_mul_le_mul_right _ (v.pos (d j).ne_zero)
    rw [one_mul, ← map_mul, ← mul_dia, bp]
    exact hb' i j
  · rw [bp]
    exact (mul_inv_cancel_right A Q).symm

variable {d : n → Kˣ}

theorem exists_sing (hv : IsNonarchimedean v) (A : GL n K) : ∃ d, Sing v A d :=
  (exists_sing_tri hv A).imp fun _ h => h.1

theorem Sing.sum (h : Sing v A d) (hv : IsNonarchimedean v) :
    ∑ i, sp v (d i) = lcd v A := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := h
  rw [lcd_mul, lcd_mul, hp.lcd_zero hv, hq.lcd_zero hv, add_zero, zero_add, lcd_dia]

theorem Sing.size (h : Sing v A d) (hv : IsNonarchimedean v)
    (hbound : ∀ i, sp v (d i) ≤ b) : Size v A (exp b) := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := h
  simpa only [one_mul, mul_one] using (hp.1.mul hv (size_dia d hbound)).mul hv hq.1

theorem Sing.left (h : Sing v A d) (hv : IsNonarchimedean v) (hB : Iso v B) :
    Sing v (B*A) d := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := h
  exact ⟨_, Q, hB.mul hv hp, hq, by simp only [mul_assoc]⟩

theorem Sing.right (h : Sing v A d) (hv : IsNonarchimedean v) (hB : Iso v B) :
    Sing v (A*B) d := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := h
  exact ⟨P, _, hp, hq.mul hv hB, mul_assoc ..⟩

theorem TDiag.left (h : TDiag v A d) (e : n → Kˣ) : TDiag v (dia e * A) (e*d) := by
  obtain ⟨Q,ρ,hq,t,hd⟩ := h
  refine ⟨Q,ρ,hq,?_,?_⟩
  · intro i j hn
    rw [mul_assoc, dia_mul] at hn
    exact t _ _ (right_ne_zero_of_mul hn)
  · intro i
    rw [mul_assoc, dia_mul, hd]
    rfl

theorem TDiag.sum (h : TDiag v A d) (hv : IsNonarchimedean v) :
    ∑ i, sp v (d i) = lcd v A := by
  obtain ⟨Q,ρ,hq,t,hd⟩ := h
  have : lcd v (A*Q) = lcd v A := by rw [lcd_mul, hq.lcd_zero hv, add_zero]
  apply exp_injective
  rw [← this, exp_sum, exp_lcd, t.det, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [exp_sp, hd]

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Determinant
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree

open Real Matrix

section hinge

variable {K n : Type} [Field K] [Fintype n] [DecidableEq n]
variable {v : AbsoluteValue K ℝ}
variable {A B : GL n K} {d e : n → Kˣ}

/--
The diagonal of a triangular representative is majorized (in log-price) by the
singular values. Replace low-price rows with diagonal rows at a price threshold
to witness the left-hand side as a determinant. After an isometric column
change the entries have column bounds giving the right-hand side.
-/
private theorem hinge_max (hv : IsNonarchimedean v)
    (hs : Sing v A d) (he : TDiag v A e) (u : Kˣ) :
    ∑ i, max (sp v (e i)) (sp v u) ≤ ∑ i, max (sp v (d i)) (sp v u) := by
  obtain ⟨R,ρ,ir,t,td⟩ := he
  let M : Matrix n n K := .of fun i j =>
    if sp v u ≤ sp v (e i) then (A*R) i j else if i=j then (u : K) else 0
  have mt : Tri ρ M := by
    intro i j
    unfold M; rw [of_apply]
    split
    · exact t i j
    · split
      · exact fun _ => Or.inl ‹_›
      · exact fun h => (h rfl).elim
  have md : v M.det = exp (∑ i, max (sp v (e i)) (sp v u)) := by
    rw [mt.det, map_prod, exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold M; rw [of_apply]
    split
    · rw [td, max_eq_left ‹_›, exp_sp]
    · rename_i h
      rw [ite_eq_left rfl, max_eq_right (le_of_not_ge h), exp_sp]
  obtain ⟨P,Q,hp,hq,hA⟩ := hs.right hv ir
  rw [← exp_le_exp, ← md, exp_sum]
  have md' : v (M * (Q⁻¹).val).det = v M.det := by
    rw [det_mul, map_mul, ← exp_lcd, hq.inv.lcd_zero hv, exp_zero, mul_one]
  rw [← md']
  apply av_det_le v hv
  intro i j
  by_cases hi : sp v u ≤ sp v (e i)
  · have heq : (M * (Q⁻¹).val) i j = (P * dia d) i j := by
      calc
        _ = (A * R * Q⁻¹) i j := by
          rw [Matrix.mul_apply, Units.val_mul, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun _ _ => by unfold M; rw [of_apply, ite_eq_left hi]
        _ = _ := by rw [hA, mul_inv_cancel_right]
    rw [heq, mul_dia, map_mul]
    apply le_trans (mul_le_of_le_one_left (v.nonneg _) (hp.1 i j))
    rw [← exp_sp]
    exact exp_le_exp.mpr (le_max_left ..)
  · have heq : (M * (Q⁻¹).val) i j = (u : K) * (Q⁻¹) i j := by
      rw [Matrix.mul_apply]
      simp [M, hi, ite_mul]
    rw [heq, map_mul]
    apply le_trans (mul_le_of_le_one_right (v.nonneg _) (hq.2 i j))
    rw [← exp_sp]
    exact exp_le_exp.mpr (le_max_right ..)

private theorem hinge (hv : IsNonarchimedean v)
    (hs : Sing v A d) (he : TDiag v A e) (u : Kˣ) :
    ∑ i, |sp v (e i) - sp v u| ≤ ∑ i, |sp v (d i) - sp v u| := by
  have h (x y : ℝ) : |x-y| = max x y + max x y - x - y := by
    rcases le_total y x with hy | hy
    · rw [abs_of_nonneg (sub_nonneg.mpr hy), max_eq_left hy]
      abel
    · rw [abs_of_nonpos (sub_nonpos.mpr hy), max_eq_right hy]
      abel
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [he.sum hv, hs.sum hv]
  have H := hinge_max hv hs he u
  exact sub_le_sub_right (sub_le_sub_right (add_le_add H H) _) _

private theorem absmid (x y z t : ℝ) (h : x + y = z + z) :
    |z-t| ≤ (|x-t| + |y-t|) / 2 := by
  rw [le_div_iff₀' (by norm_num), ← abs_of_pos (show (0 : ℝ) < 2 from zero_lt_two), ← abs_mul]
  rw [two_mul, sub_add_sub_comm, ← h, ← sub_add_sub_comm]
  exact abs_add_le ..

/-- Main energy comparison. At $u=e_j$ the midpoint hinge saves the jth shift,
so summing hinges there gains the sum of absolute shifts over all indices.
-/
private theorem mid_energy (hv : IsNonarchimedean v)
    (hs : Sing v A d) (r m : n → Kˣ) (hr : Sing v (dia r * A) d)
    (hm : ∀ i, sp v (m i) = sp v (r i) / 2)
    (he : TDiag v (dia m * A) e) :
    energy v e + ∑ i, |sp v (m i)| ≤ energy v d := by
  let a := m⁻¹ * e
  let b := r * a
  have ha := he.left m⁻¹
  rw [map_inv, inv_mul_cancel_left] at ha
  have hb := ha.left r
  let F (u : Kˣ) i := (|sp v (a i) - sp v u| + |sp v (b i) - sp v u|) / 2
  have ea i : sp v (a i) = -sp v (m i) + sp v (e i) := by
    rw [← sp_inv, ← sp_mul]; rfl
  have eb i : sp v (b i) = sp v (m i) + sp v (e i) := by
    rw [show b i = r i * a i from rfl, sp_mul, ea, hm]; ring
  have low u i : |sp v (e i) - sp v u| ≤ F u i :=
    absmid _ _ _ _ (by rw [ea, eb]; abel)
  have spike i : F (e i) i = |sp v (m i)| := by
    unfold F
    rw [ea, eb, add_sub_cancel_right, add_sub_cancel_right, abs_neg, add_self_div_two]
  have high u : ∑ i, F u i ≤ ∑ i, |sp v (d i) - sp v u| := by
    unfold F
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    exact (div_le_div_of_nonneg_right
      (add_le_add (hinge hv hs ha u) (hinge hv hr hb u)) (by norm_num)).trans_eq (add_self_div_two _)
  unfold energy
  calc
    _ ≤ ∑ j, ∑ i, F (e j) i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← le_sub_iff_add_le', ← Finset.sum_sub_distrib]
      apply le_trans _ (Finset.single_le_sum (fun i _ => sub_nonneg.mpr (low (e j) i))
        (Finset.mem_univ j))
      rw [sub_self, abs_zero, sub_zero, spike]
    _ ≤ ∑ j, ∑ i, |sp v (d i) - sp v (e j)| := Finset.sum_le_sum fun j _ => high (e j)
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ =>
        le_trans (Finset.sum_le_sum fun i _ =>
          (abs_sub_comm (sp v (d j)) _).le.trans (low (d j) i)) (high (d j))

end hinge

section SAT

variable {J K : Type} [Fintype J] [Field K]
variable {D : J → Type} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

variable {v : AbsoluteValue K ℝ} {f : (∀ j, GL (D j) K) → ℝ}

theorem MatrixPrice.iso (hf : MatrixPrice v f) (A B : ∀ j, GL (D j) K) (ha : ∀ j, Iso v (A j)) :
    f (A * B) ≤ f B := by
  simpa using hf.left A B (fun _ => 0) (fun j => exp_zero ▸ (ha j).1)

private theorem min_energy (hv : IsNonarchimedean v) (f : (∀ j, GL (D j) K) → ℝ)
    (A : ∀ j, GL (D j) K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B d, f B ≤ f A ∧ (∀ j, lcd v (B j) = lcd v (A j)) ∧
      (∀ j, Sing v (B j) (d j)) ∧
      ∀ C e, f C ≤ f B → (∀ j, lcd v (C j) = lcd v (B j)) →
        (∀ j, Sing v (C j) (e j)) → total v d ≤ total v e + δ := by
  let S : Set ℝ := {x | ∃ B d, f B ≤ f A ∧ (∀ j, lcd v (B j) = lcd v (A j)) ∧
    (∀ j, Sing v (B j) (d j)) ∧ x = total v d}
  have hn : S.Nonempty := by
    choose d hd using fun j => exists_sing hv (A j)
    exact ⟨total v d,A,d,le_rfl,fun _ => rfl,hd,rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, d, _, _, _, rfl⟩
    unfold total energy
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨_,⟨B,d,hf,hl,hd,rfl⟩,h⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right _ hδ)
  refine ⟨B,d,hf,hl,hd,fun C e hc hl' he => ?_⟩
  have heS : total v e ∈ S :=
    ⟨C,e,hc.trans hf,fun j => (hl' j).trans (hl j),he,rfl⟩
  exact h.le.trans (add_le_add_left (csInf_le hb heS) _)

/-- There is a tuple B in the given price sublevel and with fixed determinant prices that
conjugates every allowed symmetry into the exp(2δ)-ball.
-/
private theorem near_center (hv : IsNonarchimedean v) (ho : Function.Surjective (sp v))
    (hf : MatrixPrice v f) (A : ∀ j, GL (D j) K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B, f B ≤ f A ∧ (∀ j, lcd v (B j) = lcd v (A j)) ∧
      ∀ U, (∀ j, Iso v (U j)) → f (B * U) ≤ f B →
      ∀ j, Size v (B j * U j * (B j)⁻¹) (exp (2 * δ)) := by
  obtain ⟨B,d,hBA,hBl,hBd,hmin⟩ := min_energy hv f A hδ
  refine ⟨B,hBA,hBl,?_⟩
  intro U hu hu'
  choose r hr using fun j => exists_sing hv (B j * U j * (B j)⁻¹)
  choose P Q hp hq heq using hr
  choose m hm using fun j i => ho (sp v (r j i) / 2)
  let C j := dia (m j) * (Q j * B j)
  have hr j : Sing v (B j * U j * (B j)⁻¹) (r j) := ⟨_,_,hp j,hq j,heq j⟩
  have endpoint j : dia (r j) * (Q j * B j) = (P j)⁻¹ * (B j * U j) := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, ← heq, inv_mul_cancel_right]
  have hc : f C ≤ f B := by
    apply (hf.mid (Q*B) r m hm).trans
    refine max_le (hf.iso Q B hq) ?_
    rw [show (fun j => dia (r j) * (Q*B) j) = P⁻¹ * (B*U) from funext endpoint]
    exact (hf.iso P⁻¹ (B*U) (fun j => (hp j).inv)).trans hu'
  have hcl j : lcd v (C j) = lcd v (B j) := by
    have m0 : lcd v (dia (m j)) = 0 := by
      rw [lcd_dia]
      simp_rw [hm j]
      rw [← Finset.sum_div, (hr j).sum hv, lcd_mul, lcd_mul, lcd_inv, (hu j).lcd_zero hv,
        add_zero, add_neg_cancel, zero_div]
    unfold C
    rw [lcd_mul, lcd_mul, m0, (hq j).lcd_zero hv, zero_add, zero_add]
  choose e he het using fun j => exists_sing_tri hv (C j)
  let Dm j := ∑ i, |sp v (m j i)|
  have energy_ok : total v e + ∑ j, Dm j ≤ total v d := by
    unfold total
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    refine mid_energy hv ((hBd j).left hv (hq j)) (r j) (m j) ?_ (hm j) (het j)
    rw [endpoint]
    exact ((hBd j).right hv (hu j)).left hv (hp j).inv
  have cost : ∑ j, Dm j ≤ δ := by
    have := energy_ok.trans (hmin C e hc hcl he)
    exact le_of_add_le_add_left this
  intro j
  have cj : Dm j ≤ δ :=
    (Finset.single_le_sum (f := Dm)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ j)).trans cost
  refine (hr j).size hv (fun i => ?_)
  rw [← div_le_iff₀' (by norm_num), ← hm j i]
  exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |sp v (m j i)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans cj)

private theorem inv_of_span {n Γ : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (hv : IsNonarchimedean v)
    {U : Γ → GL n K} {loss : ℝ}
    (hs : SpanTest v U loss) (B : GL n K) (b : ℝ)
    (h : ∀ g, Size v (B * U g * B⁻¹) (exp b)) :
    Size v B⁻¹ (exp (b + loss - lcd v B / Fintype.card n)) := by
  obtain ⟨⟨j,i⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun p : n × n => v (B p.1 p.2)) Finset.univ_nonempty
  have hbm : Size v B (v (B j i)) := fun j i => hm (j,i) (Finset.mem_univ _)
  have lb : exp (lcd v B / Fintype.card n) ≤ v (B j i) := by
    have hn : Fintype.card n ≠ 0 := Fintype.card_ne_zero
    apply le_of_pow_le_pow_left₀ hn (v.nonneg _)
    rw [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
    exact hbm.det_le hv
  intro k l
  rw [exp_sub, le_div_iff₀' (exp_pos _)]
  apply (mul_le_mul_of_nonneg_right lb (v.nonneg _)).trans
  rw [← map_mul]
  refine hs (fun i k => B j i * (B⁻¹) k l) b ?_ i k
  intro g
  apply le_trans _ (h g j l)
  refine (congrArg v ?_).le
  rw [mul_assoc, Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Units.val_mul, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, mul_comm _ (U g i k)]

open Filter Topology

theorem det_bound [∀ j, Nonempty (D j)]
    (hv : IsNonarchimedean v) (ho : Function.Surjective (sp v)) (hf : MatrixPrice v f)
    {Γ : Type} (U : Γ → ∀ j, GL (D j) K)
    (hu : ∀ g j, Iso v (U g j)) (hi : ∀ B g, f (B * U g) ≤ f B)
    (loss : J → ℝ) (hs : ∀ j, SpanTest v (fun g => U g j) (loss j))
    (A : ∀ j, GL (D j) K) :
    f 1 + ∑ j, (lcd v (A j) / Fintype.card (D j) - loss j) ≤ f A := by
  let fees δ j := 2*δ + loss j - lcd v (A j) / Fintype.card (D j)
  let bound δ := f A + ∑ j, fees δ j
  have ct : Continuous bound :=
    continuous_const.add (continuous_finsetSum _ fun _ _ =>
      ((continuous_const.mul continuous_id').add continuous_const).sub continuous_const)
  have pos (δ : ℝ) (hδ : 0 < δ) : f 1 ≤ bound δ := by
    obtain ⟨B,hBA,hBl,hconj⟩ := near_center hv ho hf A hδ
    rw [← inv_mul_cancel B]
    refine (hf.left _ _ (fees δ) ?_).trans (add_le_add_left hBA _)
    intro j
    unfold fees
    rw [← hBl]
    apply inv_of_span hv (hs j)
    exact fun g => hconj _ (hu g) (hi B g) j
  have clim : Tendsto bound (𝓝[>] 0) (𝓝 (bound 0)) :=
    (ct.tendsto 0).mono_left nhdsWithin_le_nhds
  have atZero : f 1 ≤ bound 0 := ge_of_tendsto clim (eventually_nhdsWithin_of_forall pos)
  rw [← le_sub_iff_add_le, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simpa only [bound, fees, mul_zero, zero_add, neg_sub] using atZero

end SAT

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Tensor
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_power _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_tap _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.Leg.power_const _root_.OAI.NumberTheory.Beal.Cone.Leg.power_zero _root_.OAI.NumberTheory.Beal.Cone.PriceAt.scale_int _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Cone Real Matrix OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

variable {L : PriceModel} {X J : Type} {D E : J → Type}

section
variable [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] (f : Lines L X D)

theorem Lines.act_mul (A B : ∀ j, GL (D j) L.K) : f.act (A*B) = (f.act B).act A := by
  funext j x
  simp [act]

theorem Lines.act_dia (r : ∀ j, D j → L.Kˣ) (j : J) (x : X) (k : D j) :
    f.act (fun j => dia (r j)) j x k = r j k * f j x k := by
  simp [act, dia, mulVec_diagonal]

end

namespace Stage

variable [Fintype J] (S : Stage L X J)

section basic
variable [∀ j, Finite (D j)]

theorem total_apply [Fintype X] (f : Lines L X D) (p : S.c.idx × (∀ j, D j)) :
    (S.fam f).total p = ∑ x, S.c.coeff x p.1 * ∏ j, f j x (p.2 j) :=
  Fam.total_apply _ _

variable [Finite X] {f : Lines L X D}

theorem val_scale (f g : Lines L X D) (a : J → L.K) (ha : ∀ j, a j ≠ 0)
    (he : ∀ j x k, g j x k = a j * f j x k) :
    S.val g = S.val f + ↑(∑ j, log (L.av (a j))) := by
  let := Fintype.ofFinite X
  have e : (S.fam g).total = (∏ j, a j) • (S.fam f).total := by
    funext p
    simp [total_apply, he, Finset.prod_mul_distrib, Finset.mul_sum, mul_left_comm]
  rw [val, e, FlexPrice.val_smul, add_comm]
  congr 1
  rw [map_prod, logBot_prod, WithBot.coe_sum]
  exact Finset.sum_congr rfl fun j _ => logBot_of_ne_zero (L.av.pos (ha j)).ne'

theorem val_eq_ord [Nonempty X]
    (M : J → Leg L X) {b : Body L X} (hc : b.Gen S.c) (hb : b.Sep)
    (hf : ∀ j, (M j).Gen (fun k x => f j x k)) :
    S.val f = ↑(b + ∑ j, (M j).atSite (S.h j)).ord := by
  have g := hc.add (Body.gen_sum (fun j => (hf j).atSite (S.h j)))
  exact Proof.val_ord g (hb.add_right _)

-- Adapts (modified) `Leg.Gen.sim` to legs without unit.
theorem val_mono [∀ j, Finite (E j)] {g : Lines L X E}
    (h : ∀ j k, (fun x => f j x k) ∈
      Submodule.span L.int (Set.range (fun i x => g j x i))) :
    S.val f ≤ S.val g := by
  refine Proof.val_le_of_sim ((Fam.sim_refl S.c).tmul (Fam.Sim.tpi fun j => ?_))
  let := Fintype.ofFinite (E j)
  choose a ha using fun k => (Submodule.mem_span_range_iff_exists_fun _).mp (h j k)
  refine Fam.sim_iff.mpr ⟨(fun p => a p.2 p.1), Layout.At.pure (s := S.h j) ?_, ?_⟩
  · intro p q h; dsimp only; rw [h.1 rfl, h.2 rfl]
  · intro x k
    refine (congrFun (ha k).symm x).trans ?_
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem val_le_ord [Nonempty X]
    (M : J → Leg L X) {b : Body L X} (hc : b.Gen S.c) (hb : b.Sep)
    (hf : ∀ j k, (fun x => f j x k) ∈ (M j).space) :
    S.val f ≤ ↑(b + ∑ j, (M j).atSite (S.h j)).ord := by
  choose n g hg using fun j => (M j).exists_gen
  rw [← S.val_eq_ord (f := fun j x k => g j k x) M hc hb hg]
  exact S.val_mono (fun j k => (hg j).symm.le (hf j k))

theorem val_le_reindex {g : Lines L X D}
    (e : Equiv.Perm X)
    (hc : (S.c.comap e).Sim L.int S.c)
    (hf : ∀ j x, f j x = g j (e x)) :
    S.val f ≤ S.val g := by
  have hs : ((S.fam g).comap e).Sim L.int (S.fam f) := by
    rw [show f = fun j x => g j (e x) from funext fun j => funext (hf j)]
    exact hc.tmul (Fam.sim_refl (Fam.tpi (fun j => Fam.atom (S.h j)
      (fun k x => g j (e x) k))))
  have ht : ((S.fam g).comap e).total = (S.fam g).total := by
    let := Fintype.ofFinite X
    funext p
    rw [Fam.total_apply, Fam.total_apply]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [val, val, ← ht]
  exact Proof.val_le_of_sim hs

end basic

section proj

variable [Finite X] [∀ j, Finite (D j)]
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

/-- Find a high-priced block among those indexed by the per-line labels. -/
theorem proj {s : Finset Plane}
    (hs : s.Nonempty)
    (hc : S.c.lay.supp ⊆ s)
    (hh : ∀ j, S.h j ∈ s)
    (label : ∀ j, D j → A) (f : Lines L X D) :
    ∃ d : J → A, S.val f ≤
      S.val (fun j x k => if label j k = d j then f j x k else 0) +
      ↑(Flat.width s * log (Nat.card (J → A))) := by
  classical
  have hL : (S.fam f).lay.supp ⊆ s := by
    refine (Layout.supp_prod ..).trans (Set.union_subset hc ?_)
    refine (Layout.supp_pi ..).trans (Set.iUnion_subset fun j => ?_)
    exact (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr (hh j))
  let F (d : J → A) : Lines L X D := fun j x k =>
    if label j k = d j then f j x k else 0
  have hsum : ∑ d, (S.fam (F d)).total = (S.fam f).total := by
    let := Fintype.ofFinite X
    funext p
    refine (Finset.sum_apply p _ (fun d => (S.fam (F d)).total)).trans ?_
    rw [Finset.sum_eq_single (fun j => label j (p.2 j))]
    · simp [total_apply, F]
    · intro d _ hd
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hd.symm
      rw [total_apply]
      exact Finset.sum_eq_zero fun x _ => mul_eq_zero_of_right _
        (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj))
    · simp
  rw [Nat.card_eq_fintype_card, val, ← hsum]
  exact L.price.exists_term hs hL _

end proj

variable [Finite X] [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

theorem val_act_le (f : Lines L X D) (A : ∀ j, GL (D j) L.K) (b : J → ℝ)
    (hb : ∀ j, Size L.av (A j) (exp (b j))) :
    S.val (f.act A) ≤ S.val f + ↑(∑ j, b j) := by
  choose a ha using fun j => L.onto _ (exp_pos (b j))
  have n (j) : a j ≠ 0 := L.av.pos_iff.mp (by rw [ha]; exact exp_pos _)
  let g : Lines L X D := fun j x k => a j * f j x k
  have e := S.val_scale f g a n (fun _ _ _ => rfl)
  simp_rw [ha, log_exp] at e
  rw [← e]
  refine S.val_mono fun j k => ?_
  have hi (i) : A j k i / a j ∈ L.int := by
    rw [L.mem_int, map_div₀, ha, div_le_one (exp_pos _)]
    exact hb j k i
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨fun i => ⟨_,hi i⟩, ?_⟩
  funext x
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (A j k i / a j) * (a j * _) = _
  rw [← mul_assoc, div_mul_cancel₀ _ (n j)]

private theorem val_half {Y : Type} [Finite Y] (M : Layout Plane Y)
    (T d₀ d₁ : Y → L.K)
    (h₀ : M.Pure d₀) (h₁ : M.Pure d₁)
    (n₀ : ∀ y, d₀ y ≠ 0) (n₁ : ∀ y, d₁ y ≠ 0)
    (hn : ∀ y, log (L.av (d₀ y)) + log (L.av (d₁ y)) = 0) :
    L.price.val M T ≤ max (L.price.val M (T*d₀)) (L.price.val M (T*d₁)) := by
  by_cases h : T = 0
  · simp [h]
  obtain ⟨y,hy⟩ := Function.ne_iff.mp h
  rw [L.price.val_eq_real _ h,
    L.price.val_eq_real _ (Function.ne_iff.mpr ⟨y,mul_ne_zero hy (n₀ y)⟩),
    L.price.val_eq_real _ (Function.ne_iff.mpr ⟨y,mul_ne_zero hy (n₁ y)⟩),
    ← WithBot.coe_max, WithBot.coe_le_coe]
  have k := L.core.diag (M.map (fun a => (a,a))) T d₀ d₁
    (t := 1/2) (by constructor <;> norm_num) (h₀.map _) (h₁.map _) n₀ n₁
    (fun y => by linear_combination hn y / 2)
  simp only [← Layout.map_comp, Function.comp_def, ← add_smul,
    sub_add_cancel, one_smul, show M.map (fun x => x) = M from M.map_id] at k
  apply k.trans
  generalize L.price.real M (T * d₀) = x, L.price.real M (T * d₁) = z
  linarith only [le_max_left x z, le_max_right x z]

theorem val_mid_aux (f : Lines L X D)
    (r s : ∀ j, D j → L.Kˣ)
    (hn : ∀ j i, sp L.av (r j i) + sp L.av (s j i) = 0) :
    S.val f ≤ max (S.val (f.act (fun j => dia (r j)))) (S.val (f.act (fun j => dia (s j)))) := by
  let d (t : ∀ j, D j → L.Kˣ) (p : (S.fam f).idx) := ∏ j, (t j (p.2 j) : L.K)
  have pure (t) : (S.fam f).lay.Pure (d t) :=
    Layout.pure_prod fun j _ => Layout.At.pure (s := S.h j) fun p q h =>
      congrArg (fun k => (t j k : L.K)) (h.2 j rfl)
  have ne (t) (p) : d t p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => Units.ne_zero _)
  have e (t) : (S.fam (f.act (fun j => dia (t j)))).total = (S.fam f).total * d t := by
    let := Fintype.ofFinite X
    funext p
    rw [Pi.mul_apply, total_apply, total_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [d, Lines.act_dia, Finset.prod_mul_distrib]
    ac_rfl
  unfold val
  rw [e, e]
  apply val_half _ _ _ _ (pure r) (pure s) (ne r) (ne s)
  intro p
  unfold d
  rw [map_prod, map_prod, log_prod, log_prod, ← Finset.sum_add_distrib]
  · exact Finset.sum_eq_zero fun j _ => hn j _
  all_goals exact fun _ _ => L.av.eq_zero.not.mpr (Units.ne_zero _)

theorem val_mid (f : Lines L X D)
    (r m : ∀ j, D j → L.Kˣ)
    (hm : ∀ j i, sp L.av (m j i) = sp L.av (r j i) / 2) :
    S.val (f.act (fun j => dia (m j))) ≤
      max (S.val f) (S.val (f.act (fun j => dia (r j)))) := by
  have h := S.val_mid_aux (f.act (fun j => dia (m j))) m⁻¹ (r*m⁻¹) (by
    intro j i
    simp only [Pi.inv_apply, Pi.mul_apply, sp_inv, sp_mul, hm]
    ring)
  rw [← Lines.act_mul, ← Lines.act_mul] at h
  rw [show (fun j => dia (m⁻¹ j)) * (fun j => dia (m j)) = 1 by
        funext; simp,
      show (fun j => dia ((r*m⁻¹) j)) * (fun j => dia (m j)) = fun j => dia (r j) by
        funext; simp,
      Lines.act_one] at h
  exact h

variable {W : Type} (f : W → Lines L X D)

private theorem compare (A B : ∀ j, GL (D j) L.K) : ∃ t : ℝ, ∀ w,
    S.val ((f w).act A) ≤ S.val ((f w).act B) + ↑t := by
  have size (j) : ∃ t : ℝ, Size L.av ((A * B⁻¹) j) (exp t) := by
    obtain ⟨t,ht⟩ := (Set.finite_range (fun p : D j × D j =>
      L.av ((A * B⁻¹) j p.1 p.2))).bddAbove
    exact ⟨t, fun k i => (ht ⟨(k,i),rfl⟩).trans (add_one_le_exp t |>.trans' (by linarith))⟩
  choose b hb using size
  refine ⟨∑ j, b j, fun w => ?_⟩
  rw [← inv_mul_cancel_right A B, Lines.act_mul]
  exact S.val_act_le _ _ b hb

private theorem sup_real {w₀ : W} {A : ∀ j, GL (D j) L.K} {m : ℝ}
    (hn : S.val (f w₀) ≠ ⊥) (hm : ∀ w, S.val ((f w).act A) ≤ ↑m)
    (B : ∀ j, GL (D j) L.K) :
    ∃ t : ℝ, (∀ w, S.val ((f w).act B) ≤ ↑t) ∧
      ∀ x : ℝ, (∀ w, S.val ((f w).act B) ≤ ↑x) → t ≤ x := by
  have : Nonempty W := ⟨w₀⟩
  have hb : BddAbove (Set.range (fun w => S.val ((f w).act B))) := by
    obtain ⟨t, ht⟩ := S.compare f B A
    exact ⟨↑m + ↑t, Set.forall_mem_range.mpr (fun w =>
      (ht w).trans (add_le_add (hm w) le_rfl))⟩
  have h := isLUB_ciSup hb
  have hn' : (⨆ w, S.val ((f w).act B)) ≠ ⊥ := by
    obtain ⟨t,ht⟩ := S.compare f 1 B
    intro he
    have h0 := (ht w₀).trans (add_le_add (h.1 (Set.mem_range_self w₀)) le_rfl)
    exact hn (by simpa [he] using h0)
  obtain ⟨t,e⟩ := WithBot.ne_bot_iff_exists.mp hn'
  rw [← e] at h
  exact ⟨t, fun w => h.1 ⟨w,rfl⟩, fun x hx =>
    WithBot.coe_le_coe.mp (h.2 (Set.forall_mem_range.mpr hx))⟩

/--
Determinant price inequality with exact equivariance of a *set*
of tensors, using the envelope matrix price.
-/
theorem det [∀ j, Nonempty (D j)]
    {Γ : Type} (U : Γ → ∀ j, GL (D j) L.K)
    (hu : ∀ g j, Iso L.av (U g j))
    (hsymm : ∀ w g, ∃ w' : W, ∃ e : Equiv.Perm X,
      (S.c.comap e).Sim L.int S.c ∧ ∀ j x, (f w).act (U g) j x = f w' j (e x))
    (loss : J → ℝ) (hs : ∀ j, SpanTest L.av (fun g => U g j) (loss j))
    (A : ∀ j, GL (D j) L.K) (w₀ : W)
    {r t : ℝ}
    (lo : ↑r ≤ S.val (f w₀))
    (hi : ∀ w, S.val ((f w).act A) ≤ ↑t) :
    r + ∑ j, (lcd L.av (A j) / Fintype.card (D j) - loss j) ≤ t := by
  choose P leP Ple using S.sup_real f ((WithBot.bot_lt_coe r).trans_le lo).ne' hi
  have hP : MatrixPrice L.av P := by
    constructor
    · intro A B b hb
      refine Ple _ _ (fun w => ?_)
      rw [Lines.act_mul, WithBot.coe_add]
      exact (S.val_act_le _ A b hb).trans (add_le_add (leP B w) le_rfl)
    · intro B r m hm
      refine Ple _ _ (fun w => ?_)
      change S.val ((f w).act ((fun j => dia (m j)) * B)) ≤ _
      rw [Lines.act_mul, WithBot.coe_max]
      refine (S.val_mid _ r m hm).trans (max_le_max (leP B w) ?_)
      rw [← Lines.act_mul]
      exact leP _ w
  have rP : r ≤ P 1 :=
    WithBot.coe_le_coe.mp (lo.trans (by simpa using leP 1 w₀))
  have symm B g : P (B * U g) ≤ P B := by
    refine Ple _ _ (fun w => ?_)
    obtain ⟨w', e, he, hf⟩ := hsymm w g
    rw [Lines.act_mul]
    refine le_trans (S.val_le_reindex e he ?_) (leP B w')
    intro j x
    exact congrArg ((B j).val.mulVec ·) (hf j x)
  have ho := sp_surjective L.av L.onto
  exact (add_le_add rP le_rfl).trans ((det_bound L.ultra ho hP U hu symm loss hs A).trans
    (Ple A t hi))

end Stage
end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Block
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree

open Cone Body Real

variable {L : PriceModel} {X I J : Type} {n : ℕ}

namespace Scene
variable [Finite X] (C : Scene L X I J)

theorem sep_base : C.base.Sep := (sep_tap _).add_left _

theorem stage_gen (n : ℕ) : (copies C.base n).Gen (C.stage n).c :=
  gen_sum fun _ => C.base.out_gen.comap _

theorem copies_sep (n : ℕ) : (copies C.base n).Sep :=
  sep_pi fun _ => C.sep_base

omit [Finite X] in
theorem input_int {s : I → J → ℝ} (hs : 0 ≤ s) (j i x) : L.av (C.input s j i x) ≤ 1 :=
  L.int.mul_mem (L.scl_mem_int.mpr (hs i j)) (C.int i x)

section
variable [Fintype J]

theorem ord_copies [Costs] [Nonempty X] (n : ℕ) (M : J → Leg L X) :
    (copies C.base n + ∑ j, (copiesLeg (M j) n).atSite (C.h j)).ord =
      n * (C.body M).ord := by
  have h : (C.body M).Sep := C.sep_base.add_right _
  have e := Costs.ord_pi (fun _ : Fin n => h)
  simp only [copiesLeg, Leg.place_sum]
  rw [Finset.sum_comm]
  simpa [body, copies, Finset.sum_add_distrib] using e

end

end Scene

section
variable [Fintype I]

theorem block_eq (s : I → J → ℝ) (d : J → I → ℕ) (w : Data L X I n)
    (j : J) (x : Fin n → X) :
    block s d w j x = blockMon (d j) (fun i => L.scl (s i j) • w x i) :=
  by
    funext m
    unfold block entry blockMon
    rw [Finset.prod_comm]
    rfl

end

namespace Scene

variable [Finite X] [Fintype I] (C : Scene L X I J)
variable {s : I → J → ℝ}

private theorem gen_raw {D : Type} (n : ℕ) (j : J) (e : D → ℕ)
    (h : ∀ i, (Leg.power L (C.input s j i)).Gen (fun k => C.input s j i ^ e k)) :
    (copiesLeg (C.raw s j) n).Gen
      (fun k : Fin n → I → D => entry s j (C.data n) (fun r i => e (k r i))) := by
  have g := Leg.gen_sum fun r : Fin n =>
    (Leg.gen_sum h).comap (fun x : Fin n → X => x r)
  refine (congrArg ((copiesLeg (C.raw s j) n).Gen) ?_).mp g
  funext k x
  simp [entry, data, input, Finset.prod_apply]

variable [Fintype J] [Nonempty X]

theorem block_le [Costs] (hs : 0 ≤ s) (d : J → I → ℕ) (n : ℕ) :
    (C.stage n).val (block s d (C.data n)) ≤ ↑(n * (C.body (C.raw s)).ord) := by
  rw [← C.ord_copies]
  apply (C.stage n).val_le_ord _ (C.stage_gen n) (C.copies_sep n)
  intro j m
  exact (C.gen_raw n j id (fun i => Leg.gen_power (C.input_int hs j i))).mem (parts m)

open Filter OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

private theorem choose_n (w : ℝ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ w * log (Nat.card (J → I → Fin (n*m+1))) ≤ n * ε := by
  classical
  have h := (Gauss.tendsto_log_linear m (by positivity)).const_mul
    (w * Fintype.card J * Fintype.card I)
  rw [mul_zero] at h
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and (h.eventually
    (ge_mem_nhds hε))).exists
  refine ⟨n, hn, ?_⟩
  rw [← div_le_iff₀' (by positivity)]
  simp [Nat.card_eq_fintype_card, log_pow, ← mul_assoc]
  simpa only [← mul_div_assoc] using h

theorem good [Costs] (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ d, C.Good s ε n d := by
  classical
  let T : Finset Plane := insert 0
    (C.base.out.lay.finite_supp.toFinset ∪ Finset.univ.image C.h)
  obtain ⟨n, hn, ht⟩ := choose_n (I := I) (J := J) (Flat.width T) (Nat.card X) hε
  let S := C.stage n
  have hc : S.c.lay.supp ⊆ T := by
    refine (Layout.supp_pi ..).trans (Set.iUnion_subset fun _ => ?_)
    change C.base.out.lay.supp ⊆ T
    intro x hx
    simp [T,hx]
  have hh (j) : S.h j ∈ T := by change C.h j ∈ T; simp [T]
  let D := Fin n → I → Fin (Nat.card X)
  let f : Lines L (Fin n → X) (fun _ : J => D) := fun j x k =>
    entry s j (C.data n) (fun r i => (k r i).val) x
  let label (_ : J) (k : D) (i : I) : Fin (n * Nat.card X + 1) :=
    ⟨∑ r, (k r i).val, Nat.lt_succ_of_le (by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun r _ => (k r i).isLt.le))⟩
  obtain ⟨a,ha⟩ := S.proj (Finset.insert_nonempty ..) hc hh label f
  let d j i := (a j i).val
  have hv : S.val f = ↑(n * (C.body (C.raw s)).ord) := by
    rw [← C.ord_copies]
    apply S.val_eq_ord _ (C.stage_gen n) (C.copies_sep n)
    exact fun j => C.gen_raw n j Fin.val (fun i => Leg.gen_power_card (C.input_int hs j i))
  refine ⟨n,hn,d,?_⟩
  unfold Good
  rw [← WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := (n:ℝ) * ε)),
    ← WithBot.coe_add, mul_sub, sub_add_cancel, ← hv]
  refine ha.trans (add_le_add (S.val_mono ?_) (WithBot.coe_le_coe.mpr ht))
  intro j k
  by_cases hk : label j k = a j
  · simp only [hk, ↓reduceIte]
    let m : Keys n (d j) :=
      fun i => ⟨fun r => (k r i).val, congrArg Fin.val (congrFun hk i)⟩
    exact Submodule.subset_span ⟨m,rfl⟩
  · simp only [hk, ↓reduceIte]
    exact Submodule.zero_mem _

variable {C}

/-- The block degrees per copy give approximate negative subgradients in score. -/
theorem Good.perturb [Costs] [NeZero n] {d : J → I → ℕ} {ε : ℝ} {t : I → J → ℝ}
    (h : C.Good s ε n d) (ht : 0 ≤ t) :
    (C.body (C.raw s)).ord - ε +
      ∑ j, ∑ i, ((d j i:ℝ)/n) * (s i j - t i j) ≤ (C.body (C.raw t)).ord := by
  let c j i := L.scl (t i j) / L.scl (s i j)
  let a j := ∏ i, c j i ^ d j i
  have nc j i : c j i ≠ 0 := by simp [c]
  have na j : a j ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (nc j i))
  have be j x m : block t d (C.data n) j x m = a j * block s d (C.data n) j x m := by
    rw [block_eq, block_eq]
    unfold a blockMon
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have e : c j i ^ d j i = ∏ r, c j i ^ (m i).val r := by
      rw [Finset.prod_pow_eq_pow_sum, (m i).property]
    rw [e, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun r _ => by
      simp [← mul_pow, c, ← mul_assoc])
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have logeq j :
      (n:ℝ) * ∑ i, ((d j i:ℝ)/n) * (s i j - t i j) = log (L.av (a j)) := by
    unfold a
    rw [map_prod, log_prod, Finset.mul_sum]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold c
      rw [map_pow, map_div₀, L.av_scl, L.av_scl, ← exp_sub, log_pow,
        log_exp, ← mul_assoc, mul_div_cancel₀ _ pn.ne', neg_sub_neg]
    · exact fun i _ => L.av.eq_zero.not.mpr (pow_ne_zero _ (nc j i))
  rw [← mul_le_mul_iff_right₀ pn, mul_add, Finset.mul_sum]
  simp_rw [logeq]
  rw [← WithBot.coe_le_coe, WithBot.coe_add]
  apply le_trans _ (C.block_le ht d n)
  rw [(C.stage n).val_scale _ _ a na be]
  exact add_le_add h le_rfl

end Scene
end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Gain
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree
open Cone Body Real

variable {L : PriceModel} {X I J : Type} {n : ℕ}

namespace Load

variable [Fintype I] {M : Leg L X} {z : I → X → L.K} {pen : (I → ℕ) → ℝ}

theorem comap (h : Load M z pen) {Y : Type} (p : Y → X) :
    Load (M.comap p) (fun i => z i ∘ p) pen := by
  intro k
  refine Leg.mem_comap.mpr ⟨_,h k,?_⟩
  ext
  simp [Finset.prod_apply]

theorem translate (h : Load M z pen) (hm : Monotone pen) {E : Leg L X}
    (hc : E.Closed) {y : I → X → L.K} (hy : ∀ i, y i - z i ∈ E.space) :
    Load (M+E) y pen := by
  classical
  intro k
  let b i (m : Fin (k i + 1)) := (y i - z i) ^ (k i - m.val) * (k i).choose m.val
  have e i : y i ^ k i = ∑ m : Fin (k i + 1), z i ^ m.val * b i m := by
    simpa only [add_sub_cancel, mul_assoc, ← Fin.sum_univ_eq_sum_range] using
      add_pow (z i) (y i - z i) (k i)
  simp_rw [e]
  rw [Fintype.prod_sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [Finset.prod_mul_distrib, ← smul_mul_assoc]
  refine Submodule.mul_mem_mul
    (L.shrink_scl (hm (show (fun i => (m i).val) ≤ k from
      fun i => Nat.lt_succ_iff.mp (m i).isLt)) (h _)) ?_
  exact hc.subring.prod_mem (fun i _ => hc.mul_mem (hc.pow_mem (hy i) _) (natCast_mem hc.subring _))

end Load

theorem load_net [Fintype I] (M : Leg L X) (z : I → X → L.K)
    (s : I → J → ℝ) (g : J → (I → ℕ) → ℝ) (j : J) :
    Load M z (net s g j) ↔
    ∀ k, L.scl (-g j k) • ∏ i, (L.scl (s i j) • z i) ^ k i ∈ M.space := by
  refine forall_congr' fun k => ?_
  simp only [smul_pow]
  rw [Finset.prod_smul, smul_smul]
  have h : L.av (L.scl (net s g j k)) =
      L.av (L.scl (-g j k) * ∏ i, L.scl (s i j) ^ k i) := by
    simp [net, sub_eq_add_neg, neg_add_rev, ← Finset.sum_neg_distrib, exp_add, exp_sum,
      ← exp_nat_mul]
  exact ⟨L.shrink h.ge, L.shrink h.le⟩

theorem tap_pi (L : PriceModel) {Y : I → Type} [Fintype I] [∀ i, Finite (Y i)] (d : Plane) :
    ∑ i, tap L d (fun x : ∀ i, Y i => x i) = tap L d id := by
  unfold tap
  rw [← view_join]
  exact congrArg _ (OAI.NumberTheory.ExtendedRiemannHypothesis.View.ext (fun _ _ _ =>
    ⟨fun h ha => funext fun i => h i ha, fun h i ha => congrFun (h ha) i⟩))

namespace Scene

variable (C : Scene L X I J)

variable [Finite X]

theorem copies_base (n : ℕ) :
    copies C.base n = copies C.c n + tap L C.d id := by
  simp [copies, base, Finset.sum_add_distrib, tap_pi]

variable [Fintype I]

variable {C} {s : I → J → ℝ} {g : J → (I → ℕ) → ℝ} {q : ℝ} {w : Data L X I n}

theorem Near.mem_plus (hw : C.Near q w) (hq : 0 < q) (j : J) (M : Leg L X)
    (h : Load M C.z (net s g j)) (hm : Monotone (net s g j))
    (k : Fin n → I → ℕ) :
    (fun x => (factor L g j k : L.K) * entry s j w k x) ∈ (C.plus M w).space := by
  let obs (r : Fin n) (i : I) : (Fin n → X) → L.K := fun x => w x i r
  have e : (fun x => (factor L g j k : L.K) * entry s j w k x) =
      ∏ r, L.scl (-g j (k r)) • ∏ i, (L.scl (s i j) • obs r i) ^ k r i := by
    ext
    simp [factor, entry, obs, Finset.prod_apply, Finset.prod_mul_distrib]
  rw [e, plus, copiesLeg, ← Finset.sum_add_distrib]
  refine Leg.prod_mem_sum _ (fun r _ => (load_net _ _ _ _ _).mp ?_ (k r))
  apply (h.comap _).translate hm (Leg.Closed.sum (fun _ _ => Leg.closed_power ..))
  intro i
  have hl : Leg.power L (C.err w r i) ≤ ∑ i, Leg.power L (C.err w r i) :=
    Finset.single_le_sum (fun i _ => Leg.nonneg (Leg.power L (C.err w r i))) (Finset.mem_univ i)
  exact hl (Leg.mem_power fun x => (hw x i r).trans (by simpa using hq.le))

open Matrix

variable [Fintype J]

variable [Costs] [Nonempty X]

theorem Near.plus_bound (hw : C.Near q w) (hq : 0 < q) (M : J → Leg L X) :
    (copies C.base n + ∑ j, (C.plus (M j) w).atSite (C.h j)).ord ≤
      n * ((C.body M).ord + budget I C.d C.h q) := by
  let T := tap L C.d (id : (Fin n → X) → _)
  have he : (T + ∑ j, ∑ r, ∑ i, (Leg.power L (C.err w r i)).atSite (C.h j)).FrameLE
      T (∑ j, ∑ _ : Fin n, ∑ _ : I, boseCost (dist C.d (C.h j)) q) := by
    refine frameLE_pay_sum _ _ fun j _ => frameLE_pay_sum _ _ fun r _ =>
      frameLE_pay_sum _ _ fun i _ =>
      wire_power (fun _ _ e => congrArg _ e) hq (fun x => hw x i r) _ _
  let B := copies C.base n + ∑ j, (copiesLeg (M j) n).atSite (C.h j)
  have hT : B + T = B := by
    unfold B T
    rw [C.copies_base, add_right_comm, add_assoc (copies C.c n), tap_add_self]
  have h := he id B ((C.copies_sep n).add_right _)
  rw [comap_id, comap_id, ← add_assoc, hT] at h
  simp only [plus, Leg.atSite_add, Leg.place_sum, Finset.sum_add_distrib]
  rw [← add_assoc, mul_add, ← C.ord_copies]
  simpa [B, budget, Finset.mul_sum] using h

variable [DecidableEq I]

theorem Near.val_bound (hw : C.Near q w) (hq : 0 < q) (M : J → Leg L X)
    (h : ∀ j, Load (M j) C.z (net s g j))
    (hm : ∀ j, Monotone (net s g j))
    (d : J → I → ℕ) :
    (C.stage n).val ((block s d w).act (mat L g n d)) ≤
      ↑(n * ((C.body M).ord + budget I C.d C.h q)) := by
  apply le_trans _ (WithBot.coe_le_coe.mpr (hw.plus_bound hq M))
  apply (C.stage n).val_le_ord _ (C.stage_gen n) (C.copies_sep n)
  intro j m
  unfold mat
  simp only [Lines.act_dia]
  exact hw.mem_plus hq j _ (h j) (hm j) (parts m)

end Scene
end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Interpolation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open Real Finset
open scoped Classical

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {S : Subring K}

private theorem Spread.union {q : ℝ} {s t : Finset K}
    (hs : Spread v q s) (ht : Spread v q t) (h : Disjoint s t)
    (hd : ∀ x ∈ s, ∀ y ∈ t, v (x-y) = 1) : Spread v q (s ∪ t) := by
  intro x hx
  rw [erase_union_distrib, prod_union (h.mono (erase_subset _ _) (erase_subset _ _))]
  rcases mem_union.mp hx with hx | hx
  · rw [prod_eq_one (s := t.erase x) fun y hy => hd x hx y (mem_of_mem_erase hy), mul_one]
    exact hs x hx
  · have e (y) (hy : y ∈ s.erase x) : v (x-y) = 1 := by
      rw [← neg_sub y, v.map_neg, hd y (mem_of_mem_erase hy) x hx]
    rw [prod_eq_one e, one_mul]
    exact ht x hx

private theorem tighten
    (hs : ∀ x ∈ S, v x ≤ 1)
    {ϖ : K} (hϖ : ϖ ∈ S) (hp : 0 < v ϖ) (hl : v ϖ < 1) {d : ℕ}
    (hn : ∃ s : Finset K, #s = d+1 ∧ (∀ x ∈ s, x ∈ S) ∧ Spread v (v ϖ ^ d) s)
    {z : K} (hz : z ∈ S) {m : ℕ} (hm : d+d ≤ m) :
    ∃ t : Finset K, #t = d+1 ∧ (∀ x ∈ t, x ∈ S) ∧ Spread v (v ϖ ^ m) t ∧
      ∀ x ∈ t, v (x-z) < 1 := by
  obtain ⟨s,hsd,hsm,hsp⟩ := hn
  let e : K ↪ K := ⟨fun x => z + ϖ*x, fun _ _ h =>
    mul_left_cancel₀ (v.pos_iff.mp hp) (add_left_cancel h)⟩
  refine ⟨s.map e, by rw [card_map, hsd], ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact S.add_mem hz (S.mul_mem hϖ (hsm x hx))
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    have ee t : v (e x - e t) = v ϖ * v (x - t) := by
      rw [← map_mul, mul_sub]; congr 1; exact add_sub_add_left_eq_sub ..
    rw [← map_erase, prod_map]
    simp_rw [ee]
    rw [prod_mul_distrib, prod_const, card_erase_of_mem hx, hsd, Nat.add_sub_cancel]
    apply (pow_le_pow_of_le_one hp.le hl.le hm).trans
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (hsp x hx) (pow_nonneg hp.le _)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    change v (z + ϖ*x - z) < 1
    rw [add_sub_cancel_left, map_mul]
    exact (mul_le_of_le_one_right hp.le (hs x (hsm x hx))).trans_lt hl

private theorem norm_one (hv : IsNonarchimedean v) {x : K} (h : v (x-1) < 1) : v x = 1 := by
  simpa using hv.add_eq_right_of_lt (x := x-1) (y := (1 : K)) (by simpa using h)

private theorem tree (hv : IsNonarchimedean v)
    (hs : ∀ x ∈ S, v x ≤ 1)
    {ϖ : K} (hϖ : ϖ ∈ S) (hp : 0 < v ϖ) (hl : v ϖ < 1) (d : ℕ) :
    ∃ s : Finset K, #s = d+1 ∧ (∀ x ∈ s, x ∈ S) ∧ Spread v (v ϖ ^ d) s := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    obtain rfl | hd := d.eq_zero_or_pos
    · exact ⟨{0}, by simp [Spread]⟩
    obtain ⟨s₁, hc₁, hm₁, hp₁, hn₁⟩ :=
      tighten hs hϖ hp hl (ih (d/2) (by omega)) S.one_mem (m := d) (by omega)
    obtain ⟨s₀, hc₀, hm₀, hp₀, hn₀⟩ :=
      tighten hs hϖ hp hl (ih ((d-1)/2) (by omega)) S.zero_mem (m := d) (by omega)
    simp only [sub_zero] at hn₀
    have hx x (h : x ∈ s₁) := norm_one hv (hn₁ x h)
    have dis : Disjoint s₁ s₀ := disjoint_left.mpr fun x h k => (hn₀ x k).ne (hx x h)
    refine ⟨s₁ ∪ s₀, ?_, ?_, hp₁.union hp₀ dis ?_⟩
    · rw [card_union_of_disjoint dis, hc₁, hc₀]; omega
    · exact fun x h => (mem_union.mp h).elim (hm₁ x) (hm₀ x)
    · intro x h y k
      rw [sub_eq_add_neg, hv.add_eq_left_of_lt, hx x h]
      rw [v.map_neg, hx x h]; exact hn₀ y k

open Polynomial in
private theorem extract1 (hv : IsNonarchimedean v) (hs : ∀ x ∈ S, v x ≤ 1)
    {a : ℝ} (ha : 0 < a) (hu : ∃ ϖ ∈ S, v ϖ = exp (-a)) (d : ℕ) :
    ∃ (s : Finset K) (w : s → K),
      (∀ x : s, (x : K) ∈ S ∧ v x = 1) ∧
      (∀ x, v (w x) ≤ exp (2*a*d)) ∧
      ∀ m ≤ d, ∑ x : s, (x : K)^m * w x = if m = d then 1 else 0 := by
  obtain ⟨ϖ,hϖ,e⟩ := hu
  have hp : 0 < v ϖ := e.symm ▸ exp_pos _
  have hl : v ϖ < 1 := by simpa [e] using ha
  obtain ⟨s,hc,hm,hsp,hn⟩ :=
    tighten hs hϖ hp hl (tree hv hs hϖ hp hl d) S.one_mem le_rfl
  refine ⟨s, fun x => (∏ y ∈ s.erase x.val, (x.val - y))⁻¹,
    fun x => ⟨hm _ x.property, norm_one hv (hn _ x.property)⟩, ?_, ?_⟩
  · intro x
    rw [map_inv₀, map_prod, ← one_div]
    apply (one_div_le_one_div_of_le (pow_pos hp _) (hsp _ x.property)).trans
    rw [e, ← exp_nat_mul, one_div, ← exp_neg]
    push_cast; exact (congrArg exp (by ring)).le
  · intro m hmd
    have deg : (X^m : K[X]).degree < #s := by
      rw [degree_X_pow, hc]; exact_mod_cast Nat.lt_succ_of_le hmd
    have := Lagrange.coeff_eq_sum Function.injective_id.injOn deg
    rw [← sum_attach] at this
    simpa only [eval_pow, eval_X, id_eq, div_eq_mul_inv, hc, Nat.add_sub_cancel, coeff_X_pow,
      eq_comm (a := d), attach_eq_univ] using this.symm

/-- The interpolation bound, for a sum of monomials homogeneous of degree d. -/
theorem interpolate (hv : IsNonarchimedean v) (hs : ∀ x ∈ S, v x ≤ 1)
    {a : ℝ} (ha : 0 < a) (hu : ∃ ϖ ∈ S, v ϖ = exp (-a))
    {ι M : Type} [Fintype ι] [Fintype M]
    (ν : M → ι → ℕ) (hi : Function.Injective ν)
    (d : ℕ) (hd : ∀ m, ∑ i, ν m i = d)
    (c : M → K) {b : ℝ}
    (hc : ∀ x : ι → K, (∀ i, x i ∈ S ∧ v (x i) = 1) →
      v (∑ m, c m * ∏ i, x i ^ ν m i) ≤ exp b)
    (m : M) :
    v (c m) ≤ exp (b + 2*a*d) := by
  choose s w hx hw he using fun i => extract1 hv hs ha hu (ν m i)
  have test (l : M) :
      ∑ x : ∀ i, s i, (∏ i, (x i : K)^ν l i) * (∏ i, w i (x i)) =
        if l = m then 1 else 0 := by
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x => (x.val)^ν l i * w i x)]
    split
    · subst l
      exact prod_eq_one fun i _ => (he i _ le_rfl).trans (ite_eq_left rfl)
    · rename_i h
      obtain ⟨i,hil⟩ : ∃ i, ν l i < ν m i := by
        by_contra! hh
        have e := (sum_eq_sum_iff_of_le (fun i _ => hh i)).mp ((hd m).trans (hd l).symm)
        exact h (hi (funext fun i => (e i (mem_univ i)).symm))
      exact prod_eq_zero (mem_univ i) ((he i _ hil.le).trans (ite_eq_right hil.ne))
  have formula :
      ∑ x : ∀ i, s i, (∑ l, c l * ∏ i, (x i : K)^ν l i) * ∏ i, w i (x i) = c m := by
    simp_rw [sum_mul, mul_assoc]
    rw [sum_comm]
    simp [← mul_sum, test]
  rw [← formula]
  apply av_sum_le hv (exp_pos _).le
  intro x _
  rw [map_mul, exp_add]
  refine mul_le_mul (hc _ fun i => hx i _) ?_ (v.nonneg _) (exp_pos _).le
  rw [map_prod, ← hd m, Nat.cast_sum, mul_sum, exp_sum]
  exact Finset.prod_le_prod (fun _ _ => v.nonneg _) (fun i _ => hw i _)

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Multinomial
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open Real

variable {p : ℕ}

section
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

theorem av_eq_one_of_coprime (hv : IsNonarchimedean v) (hp : v p < 1)
    {m : ℕ} (h : p.Coprime m) : v m = 1 := by
  apply (hv.apply_natCast_le_one).eq_or_lt.resolve_right
  intro hm
  obtain ⟨x,y,e⟩ := h.isCoprime
  have e' : (x:K) * p + y * m = 1 := by simpa using congrArg (Int.cast (R := K)) e
  have small (a : ℤ) {b : K} (hb : v b < 1) : v ((a:K)*b) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) (hv.apply_intCast_le_one)).trans_lt hb
  have := (hv _ _).trans_lt (max_lt (small x hp) (small y hm))
  simp [e'] at this

theorem av_nat (hv : IsNonarchimedean v) (hp : p.Prime) (hl : v p < 1)
    {m : ℕ} (hm : m ≠ 0) : v m = v p ^ padicValNat p m := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e,k,hk,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  rw [padicValNat.mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm),
    padicValNat.pow, padicValNat.self hp.one_lt, padicValNat.eq_zero_of_not_dvd hk,
    mul_one, add_zero, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow,
    av_eq_one_of_coprime hv hl (hp.coprime_iff_not_dvd.mpr hk), mul_one]

end

private theorem defect_nonneg (hp : p.Prime) (m : ℕ) : 0 ≤ defect p m := by
  have : Fact p.Prime := ⟨hp⟩
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [defect, sub_nonneg, le_div_iff₀' (sub_pos.mpr h)]
  obtain rfl | hm := m.eq_zero_or_pos
  · simp
  · rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.one_lt.le]
    exact_mod_cast (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hm.ne').le

private theorem defect_step (hp : p.Prime) (m : ℕ) :
    defect p m ≤ defect p (m/p) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hm : (m:ℝ) + 1 ≤ (p:ℝ) + p * ((m/p:ℕ):ℝ) := by
    exact_mod_cast (show m + 1 ≤ p + p*(m/p) by
      have := Nat.mod_lt m hp.pos; have := Nat.mod_add_div m p; omega)
  rw [defect, ← padicValNat_mul_div_factorial, padicValNat_factorial_mul, Nat.cast_add, defect]
  have := sub_pos.mpr h
  field_simp
  linarith

private theorem defect_le_nat (hp : p.Prime) (m s : ℕ) :
    defect p m ≤ s + (m:ℝ)/(s+1) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  induction s generalizing m with
  | zero =>
    simpa only [Nat.cast_zero, zero_add, div_one] using
      (show defect p m ≤ m from
        (sub_le_self _ (by positivity)).trans (div_le_self (by positivity) (by linarith)))
  | succ s ih =>
    calc
      _ ≤ defect p (m/p) + 1 := defect_step hp m
      _ ≤ _ := by
        have halve : (((m/p:ℕ):ℝ))/(s+1) ≤ m/(s+1+1:ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hm : ((m/p:ℕ):ℝ)*2 ≤ m := by
            exact_mod_cast (Nat.mul_le_mul_left (m/p) hp.two_le).trans (Nat.div_mul_le_self m p)
          apply le_trans _ (mul_le_mul_of_nonneg_right hm (by positivity))
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        rw [Nat.cast_succ]
        linarith only [ih (m/p), halve]

private theorem defect_le (hp : p.Prime) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    defect p m ≤ t + (m:ℝ)/t :=
  (defect_le_nat hp m ⌊t⌋₊).trans (add_le_add (Nat.floor_le ht.le)
    (div_le_div_of_nonneg_left (by positivity) ht (Nat.lt_floor_add_one t).le))

open Finset

theorem vp_multinomial_le (hp : p.Prime) {ι : Type} (s : Finset ι) (f : ι → ℕ)
    {t : ℝ} (ht : 0 < t) :
    (padicValNat p (Nat.multinomial s f):ℝ) ≤ #s * t + (∑ i ∈ s, (f i:ℝ))/t := by
  have e := congrArg (fun n => n.factorization p) (Nat.multinomial_spec s f)
  have hne (i) (_ : i ∈ s) := Nat.factorial_ne_zero (f i)
  rw [Nat.factorization_mul (prod_ne_zero_iff.mpr hne) (Nat.multinomial_pos ..).ne',
    Finsupp.add_apply, Nat.factorization_prod_apply hne] at e
  simp only [Nat.factorization_def _ hp] at e
  have e' := congrArg (Nat.cast (R := ℝ)) e
  push_cast at e'
  calc
    _ ≤ ∑ i ∈ s, defect p (f i) := by
      simp only [defect, sum_sub_distrib, ← sum_div]
      have := defect_nonneg hp (∑ i ∈ s, f i)
      rw [defect, Nat.cast_sum] at this
      linarith only [this, e']
    _ ≤ _ := by
      simpa [sum_add_distrib, ← sum_div] using sum_le_sum (s := s) (fun i _ => defect_le hp (f i) ht)

theorem av_multinomial {K : Type} [Field K] [CharZero K] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (hp : p.Prime) (hl : v p < 1)
    {ι : Type} (s : Finset ι) (f : ι → ℕ)
    {t : ℝ} (ht : 0 < t) :
    exp ((#s * t + (∑ i ∈ s, (f i:ℝ))/t) * log (v p)) ≤ v (Nat.multinomial s f) := by
  have hvp := v.pos (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [av_nat hv hp hl (Nat.multinomial_pos ..).ne']
  have := mul_le_mul_of_nonpos_right (vp_multinomial_le hp s f ht) (log_nonpos hvp.le hl.le)
  simpa only [exp_nat_mul, exp_log hvp] using exp_le_exp.mpr this

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Span
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree

open OAI.Combinatorics
open Matrix Real

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {I : Type} {n : ℕ} {S : Subring K}

theorem Mixes.mul {G H : I → GL (Fin n) K}
    (hg : Mixes v S G) (hv : IsNonarchimedean v) (hh : Mixes v S H) :
    Mixes v S (G * H) :=
  fun i => ⟨(hg i).1.mul hv (hh i).1, fun _ _ => by
    rw [Pi.mul_apply, Units.val_mul, Matrix.mul_apply]
    exact S.sum_mem (fun _ _ => S.mul_mem ((hg i).2 ..) ((hh i).2 ..))⟩

private theorem mat_mem (A : Matrix (Fin n) (Fin n) K) (ha : ∀ a b, A a b ∈ S)
    (d : ℕ) (a b : WeakComposition n d) : Homog.mat d A a b ∈ S := by
  let B : Matrix (Fin n) (Fin n) S := of fun i j => ⟨A i j, ha i j⟩
  change Homog.mat d (B.map S.subtype) a b ∈ S
  rw [← Homog.mat_map, Matrix.map_apply]
  exact (Homog.mat d B a b).property

theorem rep_iso [Fintype I] [DecidableEq I] (O : Subring K)
    (ho : ∀ x, x ∈ O ↔ v x ≤ 1)
    (d : I → ℕ) (G : I → GL (Fin n) K) (hg : ∀ i, Iso v (G i)) :
    Iso v (rep d G) := by
  have h (H : I → GL (Fin n) K) (hh : ∀ i, Size v (H i) 1) : Size v (rep d H) 1 := by
    intro a b
    rw [← ho, rep_apply]
    exact O.prod_mem (fun i _ => mat_mem _ (fun p q => (ho _).mpr (hh i p q)) _ _ _)
  refine ⟨h G (fun i => (hg i).1), ?_⟩
  rw [← map_inv]
  exact h _ (fun i => (hg i).2)

/-! ## Matrices for hub transitions -/

private theorem mixes_involution (hs : ∀ x ∈ S, v x ≤ 1)
    (A : Matrix (Fin n) (Fin n) K) (ha : A*A = 1) (hm : ∀ i j, A i j ∈ S) :
    ∃ G : Mixers v S I n, ∀ i, (G.val i).val = A := by
  let U : GL (Fin n) K := ⟨A,A,ha,ha⟩
  have h : Size v U 1 := fun i j => hs _ (hm i j)
  exact ⟨⟨fun _ => U, fun _ => ⟨⟨h,h⟩,hm⟩⟩, fun _ => rfl⟩

private theorem hub_actions [NeZero n] (hs : ∀ x ∈ S, v x ≤ 1) :
    ∃ G H : Mixers v S I n, (∀ i a, G.val i a 0 = 1) ∧ (∀ i a, H.val i 0 a = 1) := by
  let A : Matrix (Fin n) (Fin n) K :=
    of fun i j =>
      (if 0 = j then 1 + (if i = 0 then 1 else 0) else 0) - (if i = j then 1 else 0)
  have am i j : A i j ∈ S := by
    simp only [A, of_apply]
    apply S.sub_mem
    · split
      · apply S.add_mem S.one_mem
        split <;> simp
      · exact S.zero_mem
    · split <;> simp
  have aa : A*A = 1 := by
    have row j : A 0 j = if 0 = j then 1 else 0 := by by_cases h : 0 = j <;> simp [A,h]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    conv_lhs => enter [2,k,1]; unfold A; rw [of_apply]
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [row]
    simp [A]
  have col i : A i 0 = 1 := by simp [A]
  obtain ⟨G,hg⟩ := mixes_involution (I := I) hs A aa am
  obtain ⟨H,hh⟩ := mixes_involution (I := I) hs Aᵀ
    (by rw [← transpose_mul, aa, transpose_one]) (fun _ _ => am ..)
  exact ⟨G,H,by simp [hg,col], by simp [hh,col]⟩

private theorem diag_action (hv : IsNonarchimedean v)
    (x : I → Fin n → K) (hx : ∀ i j, x i j ∈ S ∧ v (x i j) = 1) :
    ∃ G : Mixers v S I n, ∀ i, (G.val i).val = diagonal (x i) := by
  let D i := dia fun j => Units.mk0 (x i j) (v.pos_iff.mp (by rw [(hx i j).2]; norm_num))
  have hd i : (D i).val = diagonal (x i) := rfl
  refine ⟨⟨D,fun i => ⟨Iso.mk hv ?_ ?_, ?_⟩⟩,hd⟩
  · intro j k
    rw [hd, diagonal_apply]
    split
    · exact (hx i j).2.le
    · simp
  · rw [hd, det_diagonal, map_prod]
    exact Finset.prod_eq_one fun j _ => (hx i j).2
  · intro j k
    rw [hd, diagonal_apply]
    split
    · exact (hx i j).1
    · exact S.zero_mem

variable [Fintype I] [DecidableEq I]
variable (hv : IsNonarchimedean v)
variable (hs : ∀ x ∈ S, v x ≤ 1)
variable {a : ℝ} (ha : 0 < a) (hu : ∃ uniformizer ∈ S, v uniformizer = exp (-a))
variable (d : I → ℕ)

include hv hs ha hu

private theorem select (c : Keys n d → K) {b : ℝ}
    (hc : ∀ (G : I → GL (Fin n) K) (w : Keys n d → K), Mixes v S G →
      (rep d G).val = diagonal w → v (∑ i, c i * w i) ≤ exp b)
    (m : Keys n d) :
    v (c m) ≤ exp (b + 2*a*∑ i, (d i:ℝ)) := by
  rw [← Nat.cast_sum]
  refine interpolate hv hs ha hu (fun i (j : I × Fin n) => (i j.1).val j.2)
    ?_ _ ?_ c ?_ m
  · intro i k h
    exact funext fun j => Subtype.ext (funext fun l => congrFun h (j,l))
  · intro i
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => (i j).property
  · intro x hx
    obtain ⟨G,hg⟩ := diag_action hv (fun i j => x (i,j)) (fun i j => hx (i,j))
    simp_rw [Fintype.prod_prod_type]
    exact hc _ _ G.property (rep_diagonal d _ _ hg)

private theorem pick
    (z : Keys n d → Keys n d → K) {b : ℝ}
    (hz : ∀ G : Mixers v S I n, v (∑ i, ∑ j, z i j * rep d G.val i j) ≤ exp b)
    (m l h : Keys n d) (G H : Mixers v S I n) :
    v (z m l * (rep d G.val m h * rep d H.val h l)) ≤ exp (b + 6*a*∑ i, (d i:ℝ)) := by
  let δ := 2*a*∑ i, (d i:ℝ)
  have row F (hf : Mixes v S F) :
      v (∑ j, z m j * rep d F m j) ≤ exp (b + δ) := by
    refine select hv hs ha hu d (fun i => ∑ j, z i j * rep d F i j) ?_ m
    intro D w hd he
    apply le_trans _ (hz ⟨_, hd.mul hv hf⟩)
    dsimp only
    rw [map_mul, Units.val_mul, he]
    refine le_of_eq (congrArg v (Finset.sum_congr rfl fun i _ => ?_))
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [diagonal_mul, mul_assoc, mul_comm (w i)]
  have col F (hf : Mixes v S F) :
      v (z m l * rep d F m l) ≤ exp (b + δ + δ) := by
    refine select hv hs ha hu d (fun j => z m j * rep d F m j) ?_ l
    intro D w hd he
    apply le_trans _ (row _ (hf.mul hv hd))
    rw [map_mul, Units.val_mul, he]
    simp [mul_assoc]
  rw [show b + 6*a*∑ i, (d i:ℝ) = b + δ + δ + δ by unfold δ; ring]
  refine select hv hs ha hu d (fun i => z m l * (rep d G.val m i * rep d H.val i l)) ?_ h
  intro D w hd he
  apply le_trans _ (col _ (G.property.mul hv (hd.mul hv H.property)))
  rw [map_mul (rep d), map_mul (rep d), Units.val_mul, Units.val_mul, he, Matrix.mul_apply, Finset.mul_sum]
  refine le_of_eq (congrArg v (Finset.sum_congr rfl fun i _ => ?_))
  rw [diagonal_mul]
  ring

theorem rep_span [CharZero K] [NeZero n] {p : ℕ} (hp : p.Prime) (hl : v p < 1)
    {t : ℝ} (ht : 0 < t) :
    SpanTest v (fun G : Mixers v S I n => rep d G.val)
      (∑ i, (6*a*d i - (n*t + d i / t) * log (v p))) := by
  intro z b hz m l
  obtain ⟨G,H,hg,hh⟩ := hub_actions (I := I) (n := n) hs
  let h : Keys n d := fun i => Homog.hub (d i)
  have left : rep d G.val m h = 1 := by
    rw [rep_apply]
    exact Finset.prod_eq_one fun i _ => Homog.toHub _ _ (hg i) _
  have right : exp (∑ i, (n*t + d i / t) * log (v p)) ≤ v (rep d H.val h l) := by
    rw [rep_apply, map_prod, exp_sum]
    apply Finset.prod_le_prod (fun _ _ => (exp_pos _).le)
    intro i _
    rw [show h i = Homog.hub (d i) from rfl, Homog.fromHub _ _ (hh i)]
    simpa only [Finset.card_univ, Fintype.card_fin, WeakComposition.sum_val] using
      av_multinomial hv hp hl Finset.univ (l i).val ht
  have e := pick hv hs ha hu d z hz m l h G H
  rw [left, one_mul, map_mul] at e
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← add_sub_assoc, exp_sub, le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left right (v.nonneg _)).trans e

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_OrdinaryDeterminant
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.PriceAt.scale_int _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Cone Real Matrix
open scoped BigOperators

variable {L : PriceModel} {X I J : Type} {n : ℕ}

/-- Isometries are nonexpanding. -/
theorem close_mul {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v)
    {M : GL (Fin n) K} (hm : Iso v M) {x y : Fin n → K} {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ r, v (x r - y r) ≤ t) (r : Fin n) :
    v ((M.val *ᵥ x) r - (M.val *ᵥ y) r) ≤ t := by
  rw [← Pi.sub_apply, ← mulVec_sub]
  unfold mulVec dotProduct
  refine av_sum_le hv ht (fun i _ => ?_)
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (hm.1 _ _)).trans (h i)

namespace Scene
variable [Finite X] (C : Scene L X I J)

variable {C} {q : ℝ} {S : Subring L.K} {w : Data L X I n}
variable [Fintype I] [DecidableEq I]

theorem Symmetry.act (h : C.Symmetry q S) (hw : C.Near q w)
    (s : I → J → ℝ) (d : J → I → ℕ) (G : Mixers L.av S I n) :
    ∃ w' : {w : Data L X I n // C.Near q w}, ∃ e : Equiv.Perm (Fin n → X),
      ((C.stage n).c.comap e).Sim L.int (C.stage n).c ∧
      ∀ j x, (block s d w).act (fun j => rep (d j) G.val) j x =
        block s d w'.val j (e x) := by
  obtain ⟨e,he,hg⟩ := h n G
  let m i := (G.val i).val
  let w' : Data L X I n := fun x i => m i *ᵥ w (e.symm x) i
  have ne : C.Near q w' := by
    intro y i r
    obtain ⟨x,rfl⟩ := e.surjective y
    unfold w'
    rw [e.symm_apply_apply, ← sub_add_sub_cancel _ ((m i *ᵥ C.data n x i) r)]
    exact (L.ultra _ _).trans (max_le
      (close_mul L.ultra (G.2 i).1 (exp_pos _).le (hw x i) _) (hg x i r))
  have g := C.stage_gen n
  refine ⟨⟨w',ne⟩,e,(g.le_iff (g.comap e)).mp he,fun j x => ?_⟩
  rw [Lines.act, block_eq, block_eq, rep_action]
  simp [w',m,mulVec_smul]

end Scene

variable [Fintype I] [DecidableEq I] [NeZero n]

theorem expect_gain (d : I → ℕ) (g : (I → ℕ) → ℝ) (r : Fin n) :
    (𝔼 m : Keys n d, g (parts m r)) = mean d n g := by
  let σ := Equiv.swap 0 r
  let f (m : Keys n d) : Keys n d := fun i =>
    ⟨(m i).val ∘ σ, (Equiv.sum_comp σ (m i).val).trans (m i).property⟩
  have inv : Function.Involutive f := fun m => funext fun i =>
    Subtype.ext (funext fun r => by simp [f,σ])
  refine Fintype.expect_equiv (Function.Involutive.toPerm f inv) _ _ fun m => ?_
  change g (parts m r) = g (parts m (σ 0))
  rw [Equiv.swap_apply_left]

namespace Scene

theorem lcd_mat (d : J → I → ℕ) (g : J → (I → ℕ) → ℝ) (j : J) :
    lcd L.av (mat L g n d j) / Fintype.card (Keys n (d j)) = n * mean (d j) n (g j) := by
  rw [mat, lcd_dia, ← Fintype.expect_eq_sum_div_card]
  simp only [factor, sp_prod]
  rw [Finset.expect_sum_comm]
  simp [sp, expect_gain]

variable [Finite X] [Nonempty X] [Fintype J] [Costs] [CharZero L.K]
variable {C : Scene L X I J} {s : I → J → ℝ} {d : J → I → ℕ}

theorem Good.gain {q ε a t : ℝ}
    (h : C.Good s ε n d)
    (hq : 0 < q) {S : Subring L.K} (hs : S ≤ L.int)
    (sym : C.Symmetry q S)
    (ha : 0 < a) (hu : ∃ x ∈ S, L.av x = exp (-a))
    {p : ℕ} (hp : p.Prime) (hl : L.av p < 1)
    (ht : 0 < t)
    (M : J → Leg L X) (g : J → (I → ℕ) → ℝ)
    (load : ∀ j, Load (M j) C.z (net s g j))
    (hm : ∀ j, Monotone (net s g j)) :
    (C.body (C.raw s)).ord - ε +
      ∑ j, (mean (d j) n (g j) - loss n (d j) a t (log (L.av p))) ≤
    (C.body M).ord + budget I C.d C.h q := by
  have nw : C.Near q (C.data n) := by
    intro x i r
    simpa [data] using (exp_pos (-q)).le
  have b := (C.stage n).det
    (fun w : {w : Data L X I n // C.Near q w} => block s d w.val)
    (fun G : Mixers L.av S I n => fun j => rep (d j) G.val)
    (fun G j => rep_iso L.int (fun _ => Iff.rfl) _ _ (fun i => (G.2 i).1))
    (fun w G => sym.act w.2 s d G)
    _ (fun j => rep_span L.ultra (fun _ hx => hs hx) ha hu (d j) hp hl ht)
    (mat L g n d) ⟨_,nw⟩ h
    (fun w => Near.val_bound w.2 hq M load hm d)
  simp_rw [lcd_mat] at b
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [← mul_le_mul_iff_right₀ pn, mul_add, Finset.mul_sum]
  simp only [mul_sub (n:ℝ) (mean _ n _), loss, mul_div_cancel₀ _ pn.ne']
  exact b

end Scene
end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Rear
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.PriceAt.scale_int _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree.Rear

open Cone Body Real Matrix

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p) (k : LocalModel.ι B)

private theorem action {n : ℕ} (G : GL (Fin n) B)
    (h : Iso L.av G) (m : ∀ r s, G r s ∈ L.S k) :
    ∃ e : Equiv.Perm (Fin n → L.R k), ∀ x r,
      L.av ((G.val *ᵥ (L.lift k ∘ x)) r - L.lift k (e x r)) ≤ L.threshold k := by
  let z x := G.val *ᵥ (L.lift k ∘ x)
  have hz x r : z x r ∈ L.S k := by
    unfold z mulVec dotProduct
    exact (L.S k).sum_mem (fun s _ => (L.S k).mul_mem (m r s) (L.lift_mem (x s)))
  let f x := L.red k ∘ z x
  have hf : Function.Injective f := by
    intro x y he
    funext r
    rw [← L.red_lift (x r), ← L.red_lift (y r),
      L.red_eq_iff (L.lift_mem _) (L.lift_mem _)]
    have b s := (L.red_eq_iff (hz x s) (hz y s)).mp (congrFun he s)
    simpa [z] using close_mul L.ultra h.inv (L.threshold_pos k).le b r
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  intro x r
  exact (L.red_eq_iff (hz x r) (L.lift_mem (f x r))).mp (L.red_lift _).symm

variable {I J : Type} [Fintype I]

variable (S : I → Sector) (d : Plane) (h : J → Plane) (r : ℝ)

theorem symmetry {q : ℝ} (hq : L.threshold k ≤ exp (-q)) :
    (scene L k S d h r).Symmetry q (L.S k) := by
  intro n G
  choose g hg using fun i => action L k (G.val i) (G.2 i).1 (G.2 i).2
  let c := Equiv.piComm (fun (_ : Fin n) (_ : I) => L.R k)
  let e := c.trans ((Equiv.piCongrRight g).trans c.symm)
  refine ⟨e,?_,fun x i s => (hg i _ s).trans hq⟩
  rw [Scene.copies_base, comap_add, comap_tap]
  apply add_le_add _ (tap_mono _ _ (fun _ _ he => e.injective he))
  simp only [copies, scene, comap_view, ← view_join]
  apply view_mono
  intro a x y he s a' ha i hi
  have ee : c x i = c y i :=
    (g i).injective (funext fun t => he t a' ha i hi)
  exact congrFun ee s

variable [Fintype J]

open Filter Topology

theorem tendsto [Costs] (M : J → Leg L.lab (I → L.R k)) :
    Tendsto (fun r => ((scene L k S d h r).body M).ord - r * (rows L k S).base)
      atTop (𝓝 (cost L k S d h M)) := by
  have hF : (front L k d h M).Sep := (sep_tap _).add_right _
  refine (Costs.tendsto_cost (rows L k S) hF).congr ?_
  intro r
  simp only [Scene.body, Scene.base, scene, backed, front]
  rw [add_comm (_ + _) (view ..), add_assoc]

theorem cost_raw [Costs] (s : I → J → ℝ) (hs : 0 ≤ s) :
    cost L k S d h ((scene L k S d h r).raw s) =
      ∑ i, (oneBody L k d h (s i)).cost (Env.atom (S i) _) := by
  have hb (i) : (oneBody L k d h (s i)).Sep := (sep_tap _).add_right _
  rw [cost, ← Costs.cost_pi _ hb]
  congr 1
  simp only [front, Scene.raw, Leg.place_sum, oneBody, comap_add, comap_sum, comap_tap,
    Function.id_comp, Leg.comap_atSite, Finset.sum_add_distrib, tap_pi]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Leg.comap_power]
  · rfl
  · exact fun x => L.int.mul_mem (L.lab.scl_mem_int.mpr (hs i j)) (L.lift_av x)

end OAI.NumberTheory.Beal.Degree.Rear
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_ExposedDeterminant
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Filter Topology Cone Real

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {Ω I J : Type} [Fintype I] [Fintype J]

theorem cost_plain [Costs] (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)
    (rate : Rate u L b)
    (S : I → Sector) (d : Plane) (h : J → Plane)
    (s : I → J → ℝ) (hs : 0 ≤ s) :
    multiCost u L S d h (plain L b s) =
      ∑ i, oneCost u L b (S i) d h (s i) := by
  unfold multiCost oneCost
  rw [← Asymptotic.mk_sum]
  apply Asymptotic.mk_congr
  apply (eventually_tensor _ _).mpr
  filter_upwards [rate.1.eventually (eventually_ge_atTop 0)] with ω hb
  exact Eventually.of_forall fun k =>
    Rear.cost_raw (L ω) k S d h 0 (fun i j => s i j / b ω)
      (fun i j => div_nonneg (hs i j) hb)

private theorem expose {X : Type} {u : Filter X}
    (A : X → ℝ) {a : ℝ} {f : ℝ → ℝ} (hf : HasDerivAt f (-a) 0) (h0 : f 0 = 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ r : X → ℝ,
      Tendsto r u (𝓝 (f t)) ∧ ∀ᶠ x in u, -(A x) * t ≤ r x) :
    Tendsto A u (𝓝 a) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have e := (tendsto_order.mp hf.tendsto_slope_zero_right).2 _ (neg_lt_neg hb)
    obtain ⟨t, ht, (hp : 0 < t), r, hr, he⟩ :=
      (e.and ((eventually_mem_nhdsWithin).and (h.filter_mono nhdsWithin_le_nhds))).exists
    have fh : f t < -b*t := (div_lt_iff₀ hp).mp (by simpa [h0,div_eq_inv_mul] using ht)
    filter_upwards [he, (tendsto_order.mp hr).2 _ fh] with x hx hxe
    exact neg_lt_neg_iff.mp ((mul_lt_mul_iff_left₀ hp).mp (hx.trans_lt hxe))
  · intro b hb
    have e := (tendsto_order.mp hf.tendsto_slope_zero_left).1 _ (neg_lt_neg hb)
    obtain ⟨t, ht, (hp : t < 0), r, hr, he⟩ :=
      (e.and ((eventually_mem_nhdsWithin).and (h.filter_mono nhdsWithin_le_nhds))).exists
    have fh : f t < -b*t := (lt_div_iff_of_neg hp).mp (by simpa [h0,div_eq_inv_mul] using ht)
    filter_upwards [he, (tendsto_order.mp hr).2 _ fh] with x hx hxe
    exact neg_lt_neg_iff.mp ((mul_lt_mul_right_of_neg hp).mp (hx.trans_lt hxe))

namespace Trial

variable [DecidableEq J] (T : Trial B p Ω I J)

section
omit [Fintype I]

theorem tendsto_flat :
    Tendsto (fun z : Sample B Ω => z.1) T.full (flat B T.u) := by
  refine tendsto_def.mpr (fun s h => (eventually_tensor ..).mpr ?_)
  filter_upwards [h] with i hi
  exact Eventually.of_forall fun _ => hi

theorem tendsto_outer :
    Tendsto (fun z : Sample B Ω => z.1.1) T.full T.u := by
  refine tendsto_def.mpr (fun s h => (eventually_tensor ..).mpr ((eventually_tensor ..).mpr ?_))
  filter_upwards [h] with i hi
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => hi

theorem large : Tendsto T.zoom T.full atTop := T.rate.1.comp T.tendsto_outer

theorem pos : ∀ᶠ z in T.full, 0 < T.zoom z :=
  T.large.eventually (eventually_gt_atTop 0)

end

variable [Costs]

theorem diff_outer (M : Legs J I T.L) :
    Asymptotic.outer _ rear (T.cost M - T.cost T.raw) = Asymptotic.mk T.full (T.diff M) := by
  unfold cost multiCost
  rw [← Asymptotic.mk_sub, ← Asymptotic.pack_const]
  refine Eq.trans ?_ (Asymptotic.pack_mk _ _ (fun i r => T.diff M (i,r)))
  congr 1
  funext i
  symm
  rw [Asymptotic.mk_eq_const]
  have t := Rear.tendsto (T.L i.1) i.2 T.S T.d T.h
  refine (((t (M i)).sub (t (T.raw i))).mono_left (Ultrafilter.of_le _)).congr ?_
  intro r
  exact sub_sub_sub_cancel_right ..

theorem valid : ∃ r, T.Valid r := by
  have e : ∀ᶠ z in T.full, ∃ r : Report I J,
      (T.scene z).Good (T.scores z.1.1) (1/T.zoom z) r.n r.D := by
    filter_upwards [T.pos] with z hz
    obtain ⟨n,hn,D,hd⟩ := (T.scene z).good (s := T.scores z.1.1)
      (fun i j => div_nonneg (T.hs i j).le hz.le) (one_div_pos.mpr hz)
    let : NeZero n := ⟨hn.ne'⟩
    exact ⟨⟨n,D⟩,hd⟩
  refine ⟨fun z => Classical.epsilon _, e.mono fun z hz => Classical.epsilon_spec hz⟩

variable {T} {r : Sample B Ω → Report I J}

theorem Valid.scale (hr : T.Valid r) (i : I) (j : J) :
    Tendsto (fun z => (r z).frac (T.zoom z) j i) T.full (𝓝 (T.a i j)) := by
  classical
  obtain ⟨f,hf,h⟩ := T.ex i j
  have h0 : f 0 = 0 := by
    have e := h.self_of_nhds
    simp at e
    exact Asymptotic.const_eq_zero.mp e.symm
  apply expose _ hf h0
  have pos := T.hs i j
  filter_upwards [h, le_mem_nhds (neg_lt_zero.mpr pos)] with t ht ht'
  let s := T.s + Pi.single i (Pi.single j t)
  have hs : 0 ≤ s := by
    intro u v
    have := T.hs u v
    by_cases hi : u = i
    · by_cases hj : v = j
      · subst u v
        simpa [s] using (neg_le_iff_add_nonneg'.mp ht')
      simpa [s,hi,hj] using this.le
    simpa [s,hi] using this.le
  let M := plain T.L T.b s
  have eq : T.cost M - T.cost T.raw = Asymptotic.const _ (f t) := by
    rw [cost, cost, cost_plain _ _ _ T.rate _ _ _ _ hs,
      cost_plain _ _ _ T.rate _ _ _ _ (fun u v => (T.hs u v).le),
      ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simpa [s] using ht
    · intro u _ hu; simp [s,hu]
  have lim : Tendsto (T.diff M) T.full (𝓝 (f t)) := by
    rw [← Asymptotic.mk_eq_const, ← T.diff_outer, eq, Asymptotic.outer_const]
  refine ⟨_, add_zero (f t) ▸ lim.add (T.large.const_div_atTop 1), ?_⟩
  filter_upwards [hr, T.pos] with z hz hp
  dsimp only [diff]
  rw [sub_add, le_sub_iff_add_le']
  have p := hz.perturb (t := fun i j => s i j / T.zoom z)
    (fun i j => div_nonneg (hs i j) hp.le)
  apply le_trans _ p
  refine add_le_add le_rfl ?_
  simp only [scores, zoom, s, Pi.add_apply, add_div, sub_add_cancel_left]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [Pi.single_eq_same, Report.frac]
      exact le_of_eq (by ring)
    · intro x _ h; simp [h]
  · intro x _ h; simp [h]

variable (T)

omit [Fintype I] [Costs] in
private theorem squeeze :
    Tendsto (fun z => √(T.zoom z) * T.logp z) T.full (𝓝 0) := by
  obtain ⟨C,hC⟩ := T.rate.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_sqrt_atTop.comp T.large).const_div_atTop (-C))
    (tendsto_const_nhds (x := (0:ℝ))) ?_ ?_
  · filter_upwards [T.pos, T.tendsto_outer.eventually hC] with z hz h
    rw [Function.comp_apply, div_le_iff₀' (sqrt_pos.mpr hz),
      ← mul_assoc, mul_self_sqrt hz.le, neg_le]
    simpa only [mul_neg] using h
  · exact Eventually.of_forall fun z => mul_nonpos_of_nonneg_of_nonpos
      (sqrt_nonneg _) (log_nonpos ((T.L _).av_p_pos.le) ((T.L _).av_p_lt.le))

variable {T} in
theorem Valid.loss (hr : T.Valid r) (j : J) :
    Tendsto (T.loss r j) T.full (𝓝 0) := by
  have one (i : I) : Tendsto (fun z =>
      6 / T.zoom z * (r z).frac (T.zoom z) j i -
        (√(T.zoom z) * T.logp z) * (1 + (r z).frac (T.zoom z) j i))
      T.full (𝓝 0) := by
    simpa only [zero_mul, sub_self] using
      ((T.large.const_div_atTop 6).mul (hr.scale i j)).sub
        (T.squeeze.mul ((hr.scale i j).const_add 1))
  have h := tendsto_finsetSum Finset.univ (fun i _ => one i)
  rw [Finset.sum_const_zero] at h
  apply h.congr'
  filter_upwards [T.pos] with z hz
  have hn : 0 < ((r z).n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [Trial.loss, Scene.loss, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cut Report.frac
  field_simp
  have eq := sq_sqrt hz.le
  generalize √(T.zoom z) = t at eq ⊢
  rw [← eq]
  ring

omit [Costs] in
theorem wire : Tendsto (fun z => Scene.budget I T.d T.h (T.zoom z)) T.full (𝓝 0) := by
  simpa [Scene.budget] using tendsto_finsetSum Finset.univ
    (fun j _ => tendsto_finsetSum (Finset.univ (α := I)) (fun _ _ =>
      (boseCost_tendsto_atTop (dist T.d (T.h j))).comp T.large))

omit [Costs] [Fintype I] in
private theorem eventually_ok : ∀ᶠ z in T.full,
    let L := T.L z.1.1
    L.threshold z.1.2 ≤ exp (-T.zoom z) ∧
    ∃ x ∈ L.S z.1.2, L.av x = exp (-T.cut z) := by
  refine (eventually_tensor _ _).mpr ((eventually_tensor _ _).mpr ?_)
  filter_upwards [T.rate.1.eventually (eventually_gt_atTop 0)] with ω hb
  obtain ⟨x,hx⟩ := (T.L ω).onto _ (exp_pos (-(1 / (T.b ω)^2)))
  have hxO := (T.L ω).mem_O_of_lt (x := x) (by rw [hx, exp_lt_one_iff, neg_lt_zero]; positivity)
  filter_upwards [(T.L ω).eventually_mem_S hxO,
    (T.L ω).tendsto_threshold.eventually (ge_mem_nhds (exp_pos (-T.b ω)))] with i hi he
  exact Eventually.of_forall fun _ => ⟨he,x,hi,hx⟩

/--
Exposed-score determinant estimate. For raw bodies at fixed positive
scores `s`, the fresh cost gain of passing to legs `M` is at least the sum
of `G j` over the lines `j`, evaluated at their exposures.
Here `g` records the monomial bonuses (`Bonus`), assumed monotone-net,
and `G` lower bounds their uniform-composition expectations.
-/
theorem gain [DecidableEq I]
    (M : Legs J I T.L)
    (g : Ω → J → (I → ℕ) → ℝ) (G : J → (ℝ × (I → ℝ)) → ℝ)
    (ct : ∀ j, ContinuousAt (G j) (0, fun i => T.a i j))
    (bonus : Bonus T.u T.L T.b T.s M g)
    (ok : ∀ᶠ ω in T.u, ∀ j,
      Monotone (net (T.scores ω) (g ω) j) ∧
      ∀ (d : I → ℕ) (n : ℕ) [NeZero n],
        G j (1/T.b ω, fun i => (d i:ℝ)/n/T.b ω) ≤ mean d n (g ω j)) :
    Asymptotic.const _ (∑ j, G j (0, fun i => T.a i j)) ≤ T.cost M - T.cost T.raw := by
  obtain ⟨r,hr⟩ := T.valid
  let target j := G j (0, fun i => T.a i j)
  let term j z := G j (1/T.zoom z, (r z).frac (T.zoom z) j) - T.loss r j z
  have lim j : Tendsto (term j) T.full (𝓝 (target j)) := by
    rw [← sub_zero (target j)]
    exact ((ct j).tendsto.comp ((T.large.const_div_atTop 1).prodMk_nhds
      (tendsto_pi_nhds.mpr (fun i => hr.scale i j)))).sub (hr.loss j)
  have t := ((tendsto_finsetSum _ (fun j (_ : j ∈ Finset.univ) => lim j)).sub
    (T.large.const_div_atTop 1)).sub T.wire
  rw [sub_zero, sub_zero] at t
  change Asymptotic.const _ (∑ j, target j) ≤ _
  rw [← Asymptotic.outer_le (v := rear), Asymptotic.outer_const, diff_outer,
    ← Asymptotic.mk_eq_const.mpr t]
  apply Asymptotic.mk_mono
  filter_upwards [hr, T.pos, T.tendsto_flat.eventually bonus, T.tendsto_outer.eventually ok,
    T.eventually_ok] with z hz hp bonus ok he
  rw [diff, sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le,
    sub_add_eq_add_sub, add_comm (∑ _, _), ← sub_add_eq_add_sub]
  let L := T.L z.1.1
  let : CharZero L.lab.K := inferInstanceAs (CharZero B)
  have cut_pos : 0 < T.cut z := by unfold cut; positivity
  have bound := hz.gain hp ((L.S_le_O z.1.2).trans L.O_le_int)
    (Rear.symmetry _ _ _ _ _ _ he.1)
    cut_pos he.2 p.property L.av_p_lt (sqrt_pos.mpr hp) (M z.1) (g z.1.1)
    (fun j => (load_net ..).mpr (bonus j)) (fun j => (ok j).1)
  exact le_trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ => sub_le_sub ((ok j).2 ..)
    le_rfl)) bound

end Trial
end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Segre
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree.Segre

open OAI.Combinatorics

open Finset Real
open scoped BigOperators

section

variable {I : Type} [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

-- Variant/extension of the split calculation in Beal/Packet/API `expect_pi_eval`.
omit [∀ i, Nonempty (X i)] in
private theorem split (i : I) (f : X i → ℝ) (g : (∀ j : {j // j ≠ i}, X j) → ℝ) :
    (𝔼 x : ∀ j, X j, f (x i) * g (fun j => x j)) =
      (𝔼 y, f y) * 𝔼 z, g z := by
  refine (Fintype.expect_equiv (Equiv.piSplitAt i X) _ (fun p => f p.1 * g p.2)
    (fun _ => rfl)).trans ?_
  rw [← univ_product_univ, expect_product]
  simp only [← mul_expect, ← expect_mul]

private theorem marginal (i : I) (f : X i → ℝ) :
    (𝔼 x : ∀ j, X j, f (x i)) = 𝔼 y, f y := by
  simpa using split i f (fun _ => 1)

private theorem deviation (μ v : I → ℝ) (f : ∀ i, X i → ℝ)
    (h : ∀ i, (𝔼 y, f i y) = μ i)
    (hv : ∀ i, (𝔼 y, f i y ^ 2) - μ i ^ 2 ≤ v i) :
    (𝔼 x : ∀ j, X j, |∑ i, f i (x i)|) ≤
      √((∑ i, μ i)^2 + ∑ i, v i) := by
  apply le_sqrt_of_sq_le
  have cs := expect_mul_sq_le_sq_mul_sq univ (fun x : ∀ j, X j => |∑ i, f i (x i)|) (fun _ => 1)
  simp only [mul_one, sq_abs, one_pow, Fintype.expect_const] at cs
  apply cs.trans
  rw [← sub_le_iff_le_add']
  simp only [sq, sum_mul_sum, expect_sum_comm, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simpa only [sq, ← marginal (X := X) i] using hv i
  · intro j _ hj
    let k : {j // j ≠ i} := ⟨j,hj⟩
    rw [sub_eq_zero]
    refine (split i (f i) (fun z => f j (z k))).trans ?_
    rw [h, marginal (X := fun (j : {j // j ≠ i}) => X j) k (f j), h]

end

variable {K : ℕ}

theorem count_lip {k k' : Inputs K → ℕ} (h : k ≤ k') :
    (segreCount k' : ℝ) - segreCount k ≤
      (∑ i, (k' i : ℝ)) - ∑ i, (k i : ℝ) := by
  rw [sub_le_sub_iff]
  suffices segreCount k' + ∑ i, k i ≤ (∑ i, k' i) + segreCount k by exact_mod_cast this
  have b x : ∑ i, k (x,i) ≤ ∑ i, k' (x,i) := sum_le_sum (fun _ _ => h _)
  simp only [segreCount, Fintype.sum_prod_type, Fintype.sum_bool]
  have := b true
  have := b false
  omega

theorem count_ge (k : Inputs K → ℕ) :
    (∑ i, (k i:ℝ)) - |∑ i, sign i * k i| - 2*K ≤ 2*(segreCount k : ℝ) := by
  suffices aux : ∀ a b : ℕ, (b:ℝ) + a - |-(b:ℝ) + a| - 2*K ≤
      2*(min (a-K) b:ℕ) by
    simpa [Fintype.sum_prod_type, sign, segreCount] using
      aux (∑ i, k (false,i)) (∑ i, k (true,i))
  intro a b
  rcases le_total (a-K) b with h|h
  · rw [min_eq_left h]
    have le : (a:ℝ) ≤ ((a-K:ℕ):ℝ) + K := by exact_mod_cast (show a ≤ a-K+K by omega)
    linarith only [neg_le_abs (-(b:ℝ)+a), le]
  · rw [min_eq_right h]
    linarith only [le_abs_self (-(b:ℝ)+a), Nat.cast_nonneg (α := ℝ) K]

theorem continuous_bound (K : ℕ) (e : ℝ) : Continuous (bound (K := K) e) := by
  unfold bound
  fun_prop

variable {e b : ℝ}

theorem bound_le_mean (he : 0 ≤ e) (hb : 0 < b) (d : Inputs K → ℕ) (n : ℕ) [NeZero n] :
    bound e (1/b, fun i => (d i:ℝ)/n/b) ≤ mean d n (fun k => e/b * segreCount k) := by
  let μ i := (d i:ℝ)/n/b
  let y i (w : WeakComposition n (d i)) := (w.val 0:ℝ)/b
  have hy i : (𝔼 w, y i w) = μ i := by
    simp [y, μ, div_eq_mul_inv, ← expect_mul, WeakComposition.expect_val]
  let v i := μ i * (μ i + 1/b)
  have hv i : (𝔼 w, (sign i * y i w)^2) - (sign i * μ i)^2 ≤ v i := by
    have sq : sign i ^ 2 = 1 := by unfold sign; split <;> norm_num
    simp only [mul_pow, sq, one_mul, y, v, μ, div_pow]
    rw [← expect_div]
    rw [sub_le_iff_le_add]
    apply (div_le_div_of_nonneg_right (WeakComposition.expect_sq_le (d i) (0 : Fin n))
      (sq_nonneg _)).trans
    exact le_of_eq (by ring)
  have dev := deviation (fun i => sign i * μ i) v (fun i w => sign i * y i w)
    (fun i => by rw [← mul_expect, hy]) hv
  calc
    _ ≤ 𝔼 m : Keys n d, e/2 * ((∑ i, y i (m i)) - |∑ i, sign i * y i (m i)| - 2*K*(1/b)) := by
      rw [← mul_expect, expect_sub_distrib, Fintype.expect_const, expect_sub_distrib,
        expect_sum_comm]
      unfold bound
      apply mul_le_mul_of_nonneg_left _ (div_nonneg he (by norm_num))
      refine sub_le_sub (sub_le_sub (sum_le_sum ?_) dev) le_rfl
      exact fun i _ => ((marginal (X := fun i => WeakComposition n (d i)) i (y i)).trans (hy i)).ge
    _ ≤ _ := by
      refine expect_le_expect (fun m _ => ?_)
      let k := parts m 0
      simp only [y, ← mul_div_assoc, ← sum_div, abs_div, abs_of_pos hb, mul_one,
        ← sub_div]
      rw [mul_div_assoc]
      apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (count_ge k) hb.le)
        (div_nonneg he (by norm_num)))
      exact le_of_eq (by dsimp [k] <;> ring)

theorem bound_zero (e a : ℝ) (ha : 0 ≤ a) :
    bound (K := K) e (0, fun _ => a) = (2*(K:ℝ) - √(2*(K:ℝ)))/2 * (e*a) := by
  have h : ∑ i : Inputs K, sign i * a = 0 := by
    simp [Fintype.sum_prod_type, sign]
  simp [bound,h]
  rw [sqrt_mul_self ha]
  ring

end OAI.NumberTheory.Beal.Degree.Segre

namespace OAI.NumberTheory.Beal.Degree

open _root_.OAI.NumberTheory.Beal.Degree.Segre Cone Filter

theorem segreTheory [Costs] : SegreTheory where
  bound {B} _ _ {p} {Ω} u L b rate {J} _ _ {K} S d h s a e M hs hes he ha ex bonus := by
    let T : Trial B p Ω (Inputs K) J := ⟨u,L,b,rate,S,d,h,fun _ => s,fun _ => hs,fun _ => a,ex⟩
    let g (ω : Ω) (j : J) (k : Inputs K → ℕ) := e j / b ω * segreCount k
    rw [Finset.mul_sum]
    refine le_trans ?_ (T.gain M g (fun j => bound (e j))
      (fun _ => (continuous_bound ..).continuousAt) bonus ?_)
    · exact Asymptotic.const_le.mpr (Finset.sum_le_sum (fun j _ => (bound_zero _ _ (ha j)).ge))
    filter_upwards [rate.1.eventually (eventually_gt_atTop 0)] with ω hb
    intro j
    refine ⟨?_,fun d n _ => bound_le_mean (he j) hb d n⟩
    intro k l hkl
    simp only [net, g, Trial.scores, T, ← Finset.sum_mul]
    have hsum : 0 ≤ (∑ i, (l i:ℝ)) - ∑ i, (k i:ℝ) :=
      sub_nonneg.mpr (Finset.sum_le_sum (fun i _ => Nat.cast_le.mpr (hkl i)))
    have he0 := he j
    linear_combination e j / (b ω) * count_lip hkl +
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hes j) hb.le) hsum

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Coefficients
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Beal.Segre

variable {n : ℕ} {F : Type*} [NonUnitalNonAssocSemiring F]

lemma map_coeff {F' : Type*} [NonUnitalNonAssocSemiring F']
    {G : Type*} [FunLike G F F'] [AddMonoidHomClass G F F'] [MulHomClass G F F']
    (f : G) (x : Bool × Fin n → F) (k : ℕ) :
    f (coeff x k) = coeff (fun i => f (x i)) k := by
  simp only [coeff, map_sum, apply_ite f, map_mul, map_zero]

lemma coeff_of_ge (x : Bool × Fin n → F) {k : ℕ} (hk : 2*n-1 ≤ k) :
    coeff x k = 0 :=
  Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    ite_eq_right (by omega)

end OAI.NumberTheory.Beal.Segre
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Laws
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre

open ProbeCalculus Cone Real

lemma typed {g : Angle} {n : ℕ} {R Y : Type} (f : (Bool × Fin n → R) → Y) :
    (env g n R).Typed g.all f :=
  fun _ _ he => congrArg f <| funext fun i => he i (g.side_le i.1)

end OAI.NumberTheory.Beal.Segre
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Read
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasTapMod_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.Feeds.zero _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.widen_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre

open Cone ProbeCalculus Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable (g : Angle) (n : ℕ) {R : ι → Type}
variable [∀ i, CommRing (R i)] [∀ i, Finite (R i)]

variable {g n}

omit [∀ i, CommRing (R i)] [∀ i, Finite (R i)] in
lemma typed_input (i : Bool × Fin n) :
    ∀ᶠ z in u, (env g n (R z)).Typed (g.side i.1) (fun x => x i) :=
  Eventually.of_forall fun _ _ _ h => h i le_rfl

omit [∀ i, Finite (R i)] in
lemma typed_output (k : ℕ) :
    ∀ᶠ z in u, (env g n (R z)).Typed g.all (fun x => coeff x k) :=
  Eventually.of_forall fun _ => typed _

variable {x y : Vector W n R} {P Q : Probe L g.all R}

lemma sees_outputs :
    W.Sees (outputs g n P) x ↔ W.Assigns (envs g n R) x ∧
      ∀ k : Fin (2*n-1), W.Has P (prodCoeff W x k) := by
  rw [outputs, World.sees_finset_sup_q852]
  apply and_congr_right
  intro hx
  simp only [World.sees_read (typed_output _), hx, true_and, Finset.mem_univ, forall_true_left]

lemma sees_inputs {A : Sides L g R} :
    W.Sees (inputs g n A) x ↔ W.Assigns (envs g n R) x ∧
      ∀ i, W.Has (A i.1) (get W x i) := by
  rw [inputs, World.sees_finset_sup_q852]
  apply and_congr_right
  intro hx
  simp only [World.sees_read (typed_input _), hx, true_and, Finset.mem_univ, forall_true_left]

lemma assigns_iff :
    W.Assigns (envs g n R) x ↔
      ∀ i, W.Has (Probe.tap 0 : Probe L (g.side i.1) R) (get W x i) := by
  simp only [World.assigns_pi, World.assigns_atom, World.has_tap]

lemma outputs_sup :
    outputs g n (P ⊔ Q) = outputs g n P ⊔ outputs g n Q := by
  refine Read.ext fun W x hx => ?_
  simp only [World.sees_sup, sees_outputs, hx, true_and, World.has_sup, forall_and]

lemma outputs_le (h : P ≤ Q) : outputs g n P ≤ outputs g n Q := by
  rw [← sup_eq_right, ← outputs_sup, sup_eq_right.mpr h]

lemma outputs_cost_le (P Q : Probe L g.all R) :
    (outputs g n P).cost ≤ (outputs g n Q).cost + (2*n-1) • P.defect Q := by
  have h : (outputs g n P).UB (outputs g n Q)
      (∑ _ : Fin (2*n-1), P.defect Q) :=
    Read.ub_finset_sup (fun k _ => Probe.read_ub (typed_output k) _ _)
  simpa using h.cost

lemma inputs_tap_zero (g : Angle) (n : ℕ) :
    inputs g n (fun _ => Probe.tap 0 : Sides L g R) = ⊥ := by
  refine Read.ext fun W x _ => ?_
  rw [World.sees_bot, sees_inputs, ← assigns_iff, and_self]

lemma inputs_cost (A : Sides L g R) :
    (inputs g n A).cost = ∑ i : Bool × Fin n, (A i.1).defect (Probe.tap 0) := by
  let F (i : Bool × Fin n) : Read L (fun z => Env.atom (g.side i.1) (R z)) :=
    (A i.1).read (fun _ => id)
  have he : inputs g n A = Read.pi F := by
    unfold inputs Read.pi
    refine Finset.sup_congr rfl fun i _ => ?_
    symm
    exact Read.comap_read (B := envs g n R) (f := fun _ x => x i)
      (.of_forall fun _ _ _ _ h => h i) (.of_forall fun _ => Env.typed_atom)
      (g := fun _ => id) (A i.1)
  rw [he, Read.pi_cost]
  exact Finset.sum_congr rfl fun i _ => Probe.cost_read_id (A i.1)

/-- Supply changes of the coefficients given supply of changes of all
left-right products. -/
lemma has_coeff_diff
    (h : ∀ i j, W.Has P
      (get W x (false,i) * get W x (true,j) - get W y (false,i) * get W y (true,j))) (k : ℕ) :
    W.Has P (prodCoeff W x k - prodCoeff W y k) := by
  let p (x : Vector W n R) (i j) := get W x (false,i) * get W x (true,j)
  let q (x : Vector W n R) (i j : Fin n) := if i.val+j.val=k then p x i j else 0
  have he (x : Vector W n R) : prodCoeff W x k = ∑ i, ∑ j, q x i j := by
    funext z w
    simp only [prodCoeff, coeff, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      unfold q; split <;> rfl
  rw [he, he, ← Finset.sum_sub_distrib]
  refine World.has_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine World.has_sum fun j _ => ?_
  unfold q
  split
  · exact h i j
  · rw [sub_zero]
    exact World.has_zero

lemma has_coeff
    (h : ∀ i j, W.Has P (get W x (false,i) * get W x (true,j))) (k : ℕ) :
    W.Has P (prodCoeff W x k) := by
  have hz : prodCoeff W (0 : Vector W n R) k = 0 := by
    funext z w
    simp [prodCoeff, coeff]
  rw [← sub_zero (prodCoeff W x k), ← hz]
  apply has_coeff_diff
  intro i j
  change W.Has P (_ - 0 * 0)
  rw [mul_zero, sub_zero]
  exact h i j

lemma outputs_le_inputs (A : Sides L g R)
    (h : ∀ (W : World L) (x y : W.Val R),
      W.Has (A false) x → W.Has (A true) y → W.Has P (x*y)) :
    outputs g n P ≤ inputs g n A :=
  Read.le_iff.mpr fun W _ hx =>
    let ha := sees_inputs.mp hx
    sees_outputs.mpr ⟨ha.1, fun k => has_coeff
      (fun i j => h W _ _ (ha.2 (false,i)) (ha.2 (true,j))) k⟩

lemma inputs_ub (A : Sides L g R) :
    (inputs g n A).UB ⊥ (inputs g n A).cost := by
  rw [inputs_cost, ← inputs_tap_zero g n]
  exact Read.ub_finset_sup fun i _ => Probe.read_ub (typed_input i) _ _

end OAI.NumberTheory.Beal.Segre
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Roof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre

open Profile Filter MeasureTheory Set
open scoped Topology

variable {J : Type*} [Fintype J] [Nonempty J]
variable (h s : J → ℝ)

lemma hinge_le_roof (j : J) (r : ℝ) : max 0 (h j - s j / r) ≤ roof h s r :=
  Finset.le_sup' (fun j => max 0 (h j - s j / r)) (Finset.mem_univ j)

lemma line_le_roof (j : J) (r : ℝ) : h j - s j / r ≤ roof h s r :=
  (le_max_right ..).trans (hinge_le_roof h s j r)

lemma roof_nonneg (r : ℝ) : 0 ≤ roof h s r :=
  (le_max_left ..).trans (hinge_le_roof h s (Classical.ofNonempty) r)

lemma roof_choice (r : ℝ) : roof h s r = 0 ∨ ∃ j, roof h s r = h j - s j / r := by
  unfold roof
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => max 0 (h j - s j / r))
  rw [hj]
  rcases max_choice (0:ℝ) (h j - s j / r) with ht | ht
  · exact .inl ht
  · exact .inr ⟨j,ht⟩

lemma roof_le {r c : ℝ} (hc : 0 ≤ c) (he : ∀ j, h j - s j / r ≤ c) : roof h s r ≤ c :=
  Finset.sup'_le _ _ fun j _ => max_le hc (he j)

lemma roof_as_sup : roof h s =
    Finset.univ.sup' Finset.univ_nonempty (fun j r => max 0 (h j - s j / r)) :=
  funext fun _ => by rw [Finset.sup'_apply]; rfl

lemma radial_roof (hs : ∀ j, 0 < s j) : Radial 0 (roof h s) := by
  rw [roof_as_sup]
  exact Finset.sup'_induction _ _ (fun _ hx _ hy => hx.sup hy) (fun j _ => .hinge _ _ (hs j))

lemma measurable_roof : Measurable (roof h s) := by
  rw [roof_as_sup]
  exact Finset.sup'_induction _ _ (fun _ hx _ hy => hx.max hy)
    (fun _ _ => measurable_const.max (measurable_const.sub (measurable_const.div measurable_id')))

lemma measurable_load (j : J) : Measurable (load h s j) :=
  Measurable.ite (measurableSet_eq_fun (measurable_roof ..) (by fun_prop)) measurable_inv measurable_const

lemma load_nonneg (j : J) {r : ℝ} (hr : 0 < r) : 0 ≤ load h s j r := by
  unfold load; split
  · exact (inv_pos.mpr hr).le
  · exact le_rfl

section exposure
variable [DecidableEq J]

private lemma roof_single (j : J) (t r : ℝ) :
    roof h (s + Pi.single j t) r =
      max (rest h s j r) (h j - (s j + t)/r) := by
  unfold rest
  apply le_antisymm
  · apply roof_le _ _ (le_max_of_le_left (roof_nonneg ..))
    intro i
    rcases eq_or_ne i j with rfl | hij
    · simp
    · apply le_max_of_le_left
      refine le_trans ?_ (line_le_roof _ _ i _)
      simp [hij]
  · apply max_le
    · apply roof_le _ _ (roof_nonneg ..)
      intro i
      rcases eq_or_ne i j with rfl | hij
      · simp [roof_nonneg]
      · refine le_trans ?_ (line_le_roof _ _ i _)
        simp [hij]
    · refine le_trans ?_ (line_le_roof _ _ j _)
      simp

lemma roof_lip (j : J) (t u : ℝ) {r : ℝ} (hr : 0 < r) :
    |roof h (s + Pi.single j t) r - roof h (s + Pi.single j u) r| ≤ |t-u|/r := by
  rw [roof_single, roof_single]
  rw [max_comm, max_comm _ (h j - (s j + u) / r)]
  refine (abs_max_sub_max_le_abs ..).trans ?_
  rw [abs_sub_comm, sub_sub_sub_cancel_left, ← sub_div, add_sub_add_left_eq_sub,
    abs_div, abs_of_pos hr]

private lemma ae_no_tie_aux (a b c d : ℝ) (h : a ≠ c) :
    ∀ᵐ r ∂logHaar, a - b/r ≠ c - d/r := by
  have hn : ∀ᵐ r ∂logHaar, r ≠ (b-d)/(a-c) := by
    rw [ae_iff]; simp
  filter_upwards [hn, logHaar_ae_pos] with r hr hr'
  intro he
  field_simp at he
  exact hr ((eq_div_iff (sub_ne_zero.mpr h)).mpr (by linear_combination he))

private lemma ae_no_tie (hh : Function.Injective h) (j : J) (hp : 0 < h j) :
    ∀ᵐ r ∂logHaar, h j - s j / r ≠ rest h s j r := by
  have H : ∀ᵐ r ∂logHaar, ∀ i,
      h j - s j / r ≠ Function.update h j 0 i - Function.update s j 0 i / r := by
    apply ae_all_iff.mpr
    intro i
    apply ae_no_tie_aux
    rcases eq_or_ne i j with rfl | hij
    · simpa using hp.ne'
    · simpa [hij] using hh.ne hij.symm
  filter_upwards [H] with r hr
  unfold rest
  rcases roof_choice (Function.update h j 0) (Function.update s j 0) r with he | ⟨i,he⟩
  · rw [he]
    simpa using hr j
  · rw [he]
    exact hr i

private lemma deriv_roof (hh : Function.Injective h) (j : J) (hp : 0 < h j) :
    ∀ᵐ r ∂logHaar,
      HasDerivAt (fun t => roof h (s + Pi.single j t) r) (-load h s j r) 0 := by
  filter_upwards [ae_no_tie h s hh j hp] with r hr
  let f (t : ℝ) := h j - (s j + t)/r
  have hf : HasDerivAt f (-r⁻¹) 0 := by
    simpa using ((((hasDerivAt_id' 0).const_add (s j)).div_const r).const_sub (h j))
  have hf0 : f 0 = h j - s j / r := by simp [f]
  have he : roof h s r = max (rest h s j r) (f 0) := by
    simpa only [Pi.single_zero, add_zero, f] using roof_single h s j 0 r
  rw [load, he, ← hf0]
  rw [← hf0] at hr
  rcases hr.lt_or_gt with hr | hr
  · rw [max_eq_left hr.le, ite_eq_right hr.ne', neg_zero]
    refine (hasDerivAt_const 0 (rest h s j r)).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.eventually_lt continuousAt_const hr] with t ht
    exact (roof_single ..).trans (max_eq_left ht.le)
  · rw [max_eq_right hr.le, ite_eq_left rfl]
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hf.continuousAt hr] with t ht
    exact (roof_single ..).trans (max_eq_right ht.le)

/-- Exposure derivative, integrated against logarithmic measure. -/
lemma exposure (hh : Function.Injective h) (j : J) (hp : 0 < h j) (hs : 0 < s j) :
    Integrable (load h s j) logHaar ∧
    HasDerivAt (fun t => ∫ r, roof h (s + Pi.single j t) r - roof h s r ∂logHaar)
      (-∫ r, load h s j r ∂logHaar) 0 := by
  let l := (s j / 2) / h j
  have hl : 0 < l := div_pos (half_pos hs) hp
  rw [← integrable_neg_iff, ← integral_neg]
  refine hasDerivAt_integral_of_dominated_loc_of_lip
    (bound := (Ici l).indicator (fun r => r⁻¹))
    (s := Ici (-(s j/2))) (Ici_mem_nhds (neg_lt_zero.mpr (half_pos hs)))
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ =>
      ((measurable_roof ..).sub (measurable_roof ..)).aestronglyMeasurable
  · simp
  · exact (measurable_load ..).neg.aestronglyMeasurable
  · filter_upwards [logHaar_ae_pos] with r hr
    refine .of_dist_le_mul fun t ht u hu => ?_
    rw [dist_sub_right, Real.coe_nnabs]
    rcases lt_or_ge r l with hr' | hr'
    · have he (v) (hv : -(s j/2) ≤ v) : roof h (s + Pi.single j v) r = rest h s j r := by
        rw [roof_single]
        apply max_eq_left
        have hh' : h j ≤ (s j + v) / r := by
          refine (le_div_iff₀ hr).mpr ?_
          linarith only [(lt_div_iff₀ hp).mp hr',hv]
        exact (sub_nonpos.mpr hh').trans (roof_nonneg ..)
      rw [he _ ht, he _ hu, dist_self]
      exact mul_nonneg (abs_nonneg _) dist_nonneg
    · rw [indicator_of_mem (mem_Ici.mpr hr')]
      rw [abs_of_pos (inv_pos.mpr hr), Real.dist_eq, Real.dist_eq, mul_comm, ← div_eq_mul_inv]
      exact roof_lip _ _ _ _ _ hr
  · exact (integrable_indicator_iff measurableSet_Ici).mpr (logHaar_integrableOn_Ici_inv hl)
  · filter_upwards [deriv_roof h s hh j hp] with r hr
    exact hr.sub_const _

end exposure

end OAI.NumberTheory.Beal.Segre
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Mesh
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre

open Cone Profile MeasureTheory Set

namespace Mesh
variable (M : Mesh)

lemma sopos (j : M.J) : 0 < M.so j := by
  unfold so; linarith [M.spos j, M.ele j]

lemma radial_G : Radial 0 M.G := radial_roof M.h M.s M.spos
lemma radial_F : Radial 0 M.F := radial_roof M.h M.so M.sopos
lemma radial_G2 : Radial 0 M.G2 := by
  unfold G2
  simpa using M.radial_G.const_mul (show (0:ℝ) ≤ 2 by norm_num)

lemma radial_residual {w : ℝ → ℝ} (hw : Radial 0 w) : Radial 0 (M.residual w) := by
  have h : Radial 0 (fun r => 2 * M.F r) := by
    simpa using M.radial_F.const_mul (show (0:ℝ) ≤ 2 by norm_num)
  exact h.of_le (measurable_const.max (h.measurable.sub hw.measurable))
    (fun _ _ => le_max_left ..)
    (fun _ hr => max_le (h.le hr) (sub_le_self _ (hw.le hr)))

lemma residual_mid (w : ℝ → ℝ) (r : ℝ) :
    M.F r ≤ (1 - 1/2)*w r + (1/2)*M.residual w r := by
  linarith [show 2*M.F r - w r ≤ M.residual w r from le_max_right ..]

lemma exposure_nonneg (j : M.J) : 0 ≤ M.exposure j :=
  integral_nonneg_of_ae (logHaar_ae_pos.mono fun _ hr => load_nonneg _ _ _ hr)

lemma gap_nonneg (j : M.J) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ M.gap j r := by
  unfold gap G
  rcases hr.eq_or_lt with rfl | hr
  · simpa using (M.spos j).le
  · rw [sub_nonneg, ← div_le_iff₀' hr, sub_div, mul_div_cancel_left₀ _ hr.ne']
    exact line_le_roof ..

variable {M} {g : Angle} {D : Band} {t : ℝ}

/-- Residual-output profile is supplied by inputs at twice their roof. -/
lemma Fits.energy (h : M.Fits g D t) (K : Sector)
    {w : ℝ → ℝ} (hw : Radial 0 w)
    (ok : ∀ z ∈ K, z ∈ Ioo g.wide.lo g.wide.hi → ∀ r ∈ D, t ≤ w r) :
    EnergyLe g.left g.right K M.G2 M.G2 (M.residual w) := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  unfold residual G2
  rw [mul_max_of_nonneg _ _ hr.le, mul_zero, max_le_iff]
  have hn : 0 ≤ r₁ * (2 * M.G r₁) + r₂ * (2 * M.G r₂) :=
    add_nonneg (mul_nonneg h₁ (mul_nonneg zero_le_two (roof_nonneg ..)))
      (mul_nonneg h₂ (mul_nonneg zero_le_two (roof_nonneg ..)))
  refine ⟨hn, ?_⟩
  unfold F
  have hw0 : 0 ≤ r * w r := mul_nonneg hr.le (hw.le hr)
  rcases roof_choice M.h M.so r with he | ⟨j,he⟩
  · rw [he]
    linarith only [hw0,hn]
  have hh : 2 * M.e j ≤ 2 * (M.gap j r₁ + M.gap j r₂) + r * w r := by
    rcases lt_or_ge (M.gap j r₁ + M.gap j r₂) (M.e j) with ha | ha
    · obtain ⟨hz',hr',he'⟩ := h x hx y hy z _ _ _ h₁ h₂ hr hadd hs j ha
      exact he'.trans ((mul_le_mul_of_nonneg_left (ok z hz hz' r hr') hr.le).trans
        (le_add_of_nonneg_left (mul_nonneg zero_le_two
          (add_nonneg (M.gap_nonneg j h₁) (M.gap_nonneg j h₂)))))
    · exact (mul_le_mul_of_nonneg_left ha zero_le_two).trans (le_add_of_nonneg_right hw0)
  rw [he, mul_sub, mul_left_comm, mul_sub, mul_div_cancel₀ _ hr.ne', so]
  unfold gap at hh
  subst r
  linear_combination hh

/-- Lower bound on gain from one paying line active at each r in a band. -/
lemma gain_ge (M : Mesh) (A : Band) (c : ℝ)
    (h : ∀ r ∈ A, ∃ j, M.G r = M.h j - M.s j / r ∧ c * r ≤ M.e j) :
    A.len * c ≤ M.gain := by
  classical
  let p (j : M.J) (r : ℝ) := M.e j * load M.h M.s j r
  have hp (j) : Integrable (p j) logHaar :=
    (Segre.exposure _ _ M.inj j (M.hpos j) (M.spos j)).1.const_mul _
  have hn (j) {r : ℝ} (hr : 0 < r) : 0 ≤ p j r :=
    mul_nonneg (M.enonneg j) (load_nonneg _ _ _ hr)
  calc
    _ = ∫ r, (A : Set ℝ).indicator (fun _ => c) r ∂logHaar := by
        rw [integral_indicator A.measurableSet, setIntegral_const, A.logHaar_real, smul_eq_mul]
    _ ≤ ∫ r, ∑ j, p j r ∂logHaar := by
        apply integral_mono_ae
        · exact (integrable_indicator_iff A.measurableSet).mpr
            (integrableOn_const A.logHaar_lt_top.ne)
        · exact integrable_finsetSum _ fun j _ => hp j
        · filter_upwards [logHaar_ae_pos] with r hr
          by_cases hr' : r ∈ (A : Set ℝ)
          · obtain ⟨j,hj,hc⟩ := h r hr'
            unfold G at hj
            refine le_trans ?_ (Finset.single_le_sum (fun i _ => hn i hr) (Finset.mem_univ j))
            unfold p
            rw [indicator_of_mem hr', load, ite_eq_left hj, ← div_eq_mul_inv]
            exact (le_div_iff₀ hr).mpr hc
          · rw [indicator_of_notMem hr']
            exact Finset.sum_nonneg fun i _ => hn i hr
    _ = _ := by
        rw [integral_finsetSum _ (fun j _ => hp j)]
        simp only [p, integral_const_mul, gain, exposure]

end Mesh
end OAI.NumberTheory.Beal.Segre
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Grid
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Cone.Env.atom_rel _root_.OAI.NumberTheory.Beal.Cone.Env.local_atom _root_.OAI.NumberTheory.Beal.Cone.Env.pi_rel _root_.OAI.NumberTheory.Beal.Cone.Env.prod_rel _root_.OAI.NumberTheory.Beal.Cone.Env.rel_refl _root_.OAI.NumberTheory.Beal.Cone.Env.typed_atom _root_.OAI.NumberTheory.Beal.Cone.Rows.env_atom _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_up _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.Sector.width_const _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.typed_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.typed_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.widen_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Beal.Segre
open Real Set Filter
open scoped Topology

namespace Mesh

variable {g : Angle} {D : Band} {d t : ℝ}

private lemma margin_lo (g : Angle) : 0 < g.left.lo + g.right.lo - 2*g.wide.lo := by
  linarith [g.mean_lo]

private lemma margin_hi (g : Angle) : 0 < 2*g.wide.hi - (g.left.hi + g.right.hi) := by
  linarith [g.mean_hi]

private lemma eventually_small (g : Angle) (D : Band) : ∀ᶠ d in 𝓝[>] 0, Small g D d := by
  have H (m a : ℝ) (ha : 0 < a) : ∀ᶠ d in 𝓝[>] 0, m*d < a :=
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul m)).eventually
      (gt_mem_nhds (by simpa using ha))
  filter_upwards [self_mem_nhdsWithin,
    H 8 _ D.pos, H 16 _ (sub_pos.mpr D.lt),
    H 12 _ (mul_pos D.pos (margin_lo g)),
    H 12 _ (mul_pos D.pos (margin_hi g))] with d h1 h2 h3 h4 h5
  exact ⟨h1,h2,by linarith only [h3],h4,h5⟩

private lemma angle_ok (hd : Small g D d) {x y z r₁ r₂ r : ℝ}
    (hx : x ∈ g.left) (hy : y ∈ g.right) (hr : D.lo ≤ r)
    (he : r₁+r₂=r) (hz : r₁*x+r₂*y=r*z)
    (h : |r₁-r₂| ≤ 6*d) :
    z ∈ Ioo g.wide.lo g.wide.hi := by
  have hr' := D.pos.trans_le hr
  have hxy : |x-y| ≤ 2 := by
    obtain ⟨hx₁,hx₂⟩ := g.left_le hx
    obtain ⟨hy₁,hy₂⟩ := g.right_le hy
    rw [abs_le]
    constructor <;> linarith [g.all_lo, g.all_hi]
  have herr : |r * (2*z-(x+y))| ≤ 12*d := by
    have hId : r * (2*z-(x+y)) = (r₁-r₂)*(x-y) := by
      linear_combination (x+y)*he - 2*hz
    rw [hId, abs_mul, show 12*d = 6*d*2 by ring]
    exact mul_le_mul h hxy (abs_nonneg _) (le_trans (abs_nonneg _) h)
  rw [abs_mul, abs_of_pos hr'] at herr
  constructor
  · have h1 := herr.trans_lt hd.low
    have h2 := h1.trans_le (mul_le_mul_of_nonneg_right hr (margin_lo g).le)
    have h3 := (abs_lt.mp (lt_of_mul_lt_mul_left h2 hr'.le)).1
    linarith only [hx.1, hy.1, h3]
  · have h1 := herr.trans_lt hd.high
    have h2 := h1.trans_le (mul_le_mul_of_nonneg_right hr (margin_hi g).le)
    have h3 := (abs_lt.mp (lt_of_mul_lt_mul_left h2 hr'.le)).2
    linarith only [hx.2, hy.2, h3]

private lemma exists_grid (hd : Small g D d) (ht : 0 ≤ t) :
    Nonempty (Grid g D d t) := by
  obtain ⟨C,hC⟩ := exists_gt (max 0 (t*D.hi / d^2))
  obtain ⟨N,hN,hf,h⟩ :=
    (isCompact_Icc (a := D.lo/2) (b := D.hi/2)).finite_cover_balls hd.pos
  obtain ⟨hp,hC⟩ := max_lt_iff.mp hC
  refine ⟨hd,ht,C,hp,(div_le_iff₀ (sq_pos_of_pos hd.pos)).mp hC.le,hf.toFinset,
    by simpa using hN, ?_⟩
  intro r hr
  obtain ⟨w,hw,hwr⟩ := mem_iUnion₂.mp (h hr)
  rw [Metric.mem_ball, Real.dist_eq] at hwr
  exact ⟨⟨w,hf.mem_toFinset.mpr hw⟩,hwr.le⟩

namespace Grid
variable (G : Grid g D d t)

private lemma challenge (j k : G.net) {r : ℝ} (hr : 0 ≤ r) :
    G.C * ((r-j.val)^2 - (r-k.val)^2) ≤ G.mesh.gap j r := by
  have h : 0 ≤ r * G.mesh.G r - (r * (2*G.C*k.val) - G.C * k.val^2) :=
    G.mesh.gap_nonneg k hr
  change _ ≤ r * G.mesh.G r - (r * (2*G.C*j.val) - G.C * j.val^2)
  linear_combination h

private lemma closer (j : G.net) (hp : G.paid j) {r : ℝ} (h : 3*d ≤ |r - j.val|) :
    ∃ k : G.net, |r - k.val| + d ≤ |r - j.val| := by
  obtain ⟨hp₁,hp₂⟩ := hp
  have := G.small.pos
  rcases le_abs.mp h with h' | h'
  · obtain ⟨k,hk⟩ := G.dense (j.val + 2*d) ⟨by linarith, by linarith⟩
    obtain ⟨h1,h2⟩ := abs_le.mp hk
    refine ⟨k, le_trans ?_ (le_abs_self _)⟩
    rw [abs_of_nonneg (by linarith)]
    linarith
  · obtain ⟨k,hk⟩ := G.dense (j.val - 2*d) ⟨by linarith, by linarith⟩
    obtain ⟨h1,h2⟩ := abs_le.mp hk
    refine ⟨k, le_trans ?_ (neg_le_abs _)⟩
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma close (j : G.net) {r : ℝ} (hr : 0 ≤ r)
    (hp : G.paid j) (hg : G.mesh.gap j r < G.bonus j) :
    |r-j.val| < 3*d := by
  by_contra! h
  obtain ⟨k,hk⟩ := G.closer j hp h
  apply hg.not_ge
  refine (G.bonus_le j).trans (G.large.trans (le_trans ?_ (G.challenge j k hr)))
  apply mul_le_mul_of_nonneg_left _ G.pos.le
  have hh := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) G.small.pos.le) hk 2
  rw [add_sq, sq_abs, sq_abs] at hh
  linarith only [hh, mul_nonneg (abs_nonneg (r-k.val)) G.small.pos.le]

private lemma fits : G.mesh.Fits g D t := by
  intro x hx y hy z r₁ r₂ r h₁ h₂ _ he hz j hb
  change _ < G.bonus j at hb
  have h₁' := G.mesh.gap_nonneg j h₁
  have h₂' := G.mesh.gap_nonneg j h₂
  have hp : G.paid j := by
    by_contra hp
    rw [bonus, ite_eq_right hp] at hb
    exact hb.not_ge (add_nonneg h₁' h₂')
  obtain ⟨lo₁,hi₁⟩ := abs_lt.mp
    (G.close j h₁ hp ((le_add_of_nonneg_right h₂').trans_lt hb))
  obtain ⟨lo₂,hi₂⟩ := abs_lt.mp
    (G.close j h₂ hp ((le_add_of_nonneg_left h₁').trans_lt hb))
  have hr : r ∈ D :=
    ⟨by linarith only [lo₁,lo₂,he,hp.1], by linarith only [hi₁,hi₂,he,hp.2]⟩
  refine ⟨angle_ok G.small hx hy hr.1 he hz ?_, hr, ?_⟩
  · exact abs_le.mpr ⟨by linarith only [lo₁,hi₂], by linarith only [lo₂,hi₁]⟩
  · change 2 * G.bonus j ≤ r*t
    rw [bonus, ite_eq_left hp, mul_left_comm, mul_comm r]
    exact mul_le_mul_of_nonneg_left (by linarith only [lo₁,lo₂,he]) G.ht

private lemma active {r : ℝ} (hr : r ∈ Icc (D.lo/2) (D.hi/2)) :
    ∃ j : G.net, G.mesh.G r = G.mesh.h j - G.mesh.s j/r ∧ |r-j.val| ≤ d := by
  have hrd : d < r := by linarith [hr.1, G.small.dlo, G.small.pos]
  have hr' := G.small.pos.trans hrd
  obtain ⟨k,hk⟩ := G.dense r hr
  let : Nonempty G.mesh.J := G.mesh.ne
  rcases roof_choice G.mesh.h G.mesh.s r with hz | ⟨j,hj⟩
  · have h := line_le_roof G.mesh.h G.mesh.s k r
    rw [hz, sub_nonpos, le_div_iff₀ hr'] at h
    have hh : k.val < 2*r := by linarith [(abs_le.mp hk).1]
    apply False.elim (not_lt_of_ge h ?_)
    change G.C*k.val^2 < 2*G.C*k.val*r
    have h1 := mul_lt_mul_of_pos_left hh (mul_pos G.pos (G.positive k))
    linear_combination h1
  · refine ⟨j, hj, le_trans ?_ hk⟩
    have hh := G.challenge j k hr'.le
    rw [gap, Mesh.G, hj, mul_sub r, mul_div_cancel₀ _ hr'.ne', sub_self] at hh
    exact sq_le_sq.mp (sub_nonpos.mp (nonpos_of_mul_nonpos_right hh G.pos))

private lemma gain :
    Real.log ((D.hi/2 - 4*d)/(D.lo/2 + 4*d)) * (t * (1 - 8*d/D.lo)) ≤ G.mesh.gain := by
  let A : Band := ⟨_,_, by linarith [D.pos,G.small.pos], G.small.width⟩
  apply G.mesh.gain_ge A
  intro r hr
  obtain ⟨hlo,hhi⟩ : D.lo/2 + 4*d ≤ r ∧ r < D.hi/2 - 4*d := hr
  obtain ⟨j,hj,hclose⟩ := G.active (r:=r)
    ⟨by linarith [G.small.pos], by linarith [G.small.pos]⟩
  obtain ⟨hc,hc'⟩ := abs_le.mp hclose
  have hp : G.paid j := ⟨by linarith, by linarith⟩
  refine ⟨j,hj,?_⟩
  change _ ≤ G.bonus j
  rw [bonus, ite_eq_left hp, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ G.ht
  have h : 4*d ≤ 8*d/D.lo*r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ D.pos]
    have hh := mul_le_mul_of_nonneg_left (show D.lo ≤ 2*r by linarith [G.small.pos]) G.small.pos.le
    linear_combination 4*hh
  rw [sub_mul]
  linarith

end Grid

/-- Mesh gains can approach logarithmic band length times target height. -/
lemma exists_gain_gt (g : Angle) (D : Band) {t b : ℝ} (ht : 0 ≤ t)
    (hb : b < D.len * t) :
    ∃ M : Mesh, M.Fits g D t ∧ b < M.gain := by
  let f (d : ℝ) := Real.log ((D.hi/2 - 4*d)/(D.lo/2 + 4*d)) * (t * (1 - 8*d/D.lo))
  have hf : ContinuousAt f 0 := by
    have := D.pos
    have := D.hi_pos
    unfold f
    fun_prop (disch := simp; positivity)
  have h0 : f 0 = D.len * t := by simp [f, Band.len, div_div_div_cancel_right₀ (show (2:ℝ) ≠ 0 by norm_num)]
  obtain ⟨d,hd,h⟩ := ((eventually_small g D).and
    (hf.continuousWithinAt.eventually (lt_mem_nhds (hb.trans_eq h0.symm)))).exists
  obtain ⟨G⟩ := exists_grid hd ht
  exact ⟨G.mesh, G.fits, (show b < f d from h).trans_le G.gain⟩

end Mesh
end OAI.NumberTheory.Beal.Segre
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Hinge
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} [WindowLaws Z] [Bose]

variable {I : Sector} {t s : ℝ}

lemma realizes_hinge (hs : 0 < s)
    {u : Z.I → Z.B} (hu : ∀ᶠ i in Z.u, (Z.lab i).av (u i) = Real.exp (-(s / Z.b i)))
    {X : Z.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)}
    {x : ∀ j, X j → Z.B}
    (hx : ∀ᶠ j in Z.U, (A j).Typed I (x j) ∧ ∀ z, x j z ∈ (Z.lab j.1).S j.2) :
    ((Z.win I .id 0 (fun r => max 0 (t - s / r))).read (fun j z => Z.red j (x j z))
        : Read Z.series A).Realizes
      (fun j => (Leg.power (Z.series.lab j) (fun z => u j.1 * x j z)).atSite (up t)) := by
  rw [win_hinge hs]
  rw [← Read.pack_read
    (A := fun i k => A (i, k))
    (f := fun i k z => Z.red (i, k) (x (i, k) z))]
  · simp only [up_zero]
    refine Read.realizes_pack
      (b := fun i k => (Leg.power ((Z.lab i).series.lab k)
        (fun z => u i * x (i, k) z)).atSite (up t)) ?_
    filter_upwards [hu, Z.eventually_iff.mp hx] with i hu hx
    exact (Z.lab i).bose.realizes_read_ask hx hu (div_pos hs (Z.b_pos i)).le
  · filter_upwards [Z.eventually_iff.mp hx] with i hx
    filter_upwards [hx] with k hx
    intro z z' h
    exact congrArg _ (hx.1 h)

end OAI.NumberTheory.Beal.ScaledModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ScaledModel_Rate
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real

theorem ScaledModel.rate {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) :
    Degree.Rate L.u L.lab L.b := by
  have ht := L.tendsto_bt.mul_const (-log (v.abv v.resPrime.val))
  obtain ⟨C,hC⟩ := exists_gt (κ * (-log (v.abv v.resPrime.val)))
  have hp : 0 < v.abv v.resPrime.val :=
    v.abv.pos (Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero)
  refine ⟨L.tendsto_b, C, ?_⟩
  filter_upwards [ht.eventually (ge_mem_nhds hC)] with i hi
  rw [← map_natCast L.emb, L.av_emb, log_rpow hp, ← mul_neg, ← mul_assoc]
  exact hi

end OAI.NumberTheory.Beal
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Content
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Beal.Segre

open Submodule

variable {R : Type*} [CommRing R]

noncomputable section
variable {m n : ℕ}

private theorem elt {ι : Type*} (x : ι → R) (i : ι) : x i ∈ cont x :=
  subset_span (Set.mem_range_self i)

private theorem cont_le {ι : Type*} {x : ι → R} {C : Submodule ℤ R}
    (h : ∀ i, x i ∈ C) : cont x ≤ C :=
  span_le.mpr (Set.range_subset_iff.mpr h)

private theorem cont_zero (x : Fin 0 → R) : cont x = 0 :=
  le_antisymm (cont_le fun i => Fin.elim0 i) bot_le

private theorem cont_succ (x : Fin (m+1) → R) :
    cont x = cont (Fin.tail x) + ℤ ∙ (x 0) := by
  rw [Submodule.add_eq_sup]
  apply le_antisymm
  · refine cont_le <| Fin.cases ?_ ?_
    · exact mem_sup_right (mem_span_singleton_self _)
    · exact fun i => mem_sup_left (elt (Fin.tail x) i)
  · exact sup_le (cont_le fun i => elt x i.succ)
      ((span_singleton_le_iff_mem ..).mpr (elt x 0))

private theorem conv0_comm (x : Fin m → R) (y : Fin n → R) :
    conv0 x y = conv0 y x := by
  ext
  unfold conv0
  rw [Finset.sum_comm]
  simp [add_comm, mul_comm]

private theorem first_term (x : Fin (m+1) → R) (y : Fin (n+1) → R) :
    (ℤ ∙ (x 0)) * (ℤ ∙ (y 0)) ≤ cont (conv0 x y) := by
  have he : conv0 x y 0 = x 0*y 0 := by
    simp [conv0, Fin.sum_univ_succ]
  rw [span_mul_span, Set.singleton_mul_singleton, span_singleton_le_iff_mem, ← he]
  exact elt _ _

private theorem tail (x : Fin (m+1) → R) (y : Fin n → R) :
    cont (conv0 (Fin.tail x) y) ≤ cont (conv0 x y) + (ℤ ∙ (x 0)) * cont y := by
  refine cont_le fun k => ?_
  let c := ∑ j : Fin n, if (j:ℕ) = k+1 then x 0 * y j else 0
  have he : conv0 (Fin.tail x) y k = conv0 x y (k+1) - c := by
    unfold conv0
    rw [Fin.sum_univ_succ]
    simp [c, Fin.tail, add_right_comm _ 1]
  rw [he, Submodule.add_eq_sup]
  refine Submodule.sub_mem _ (mem_sup_left <| elt _ _) (mem_sup_right ?_)
  refine Submodule.sum_mem _ fun j _ => ?_
  split
  · exact mul_mem_mul (mem_span_singleton_self _) (elt _ _)
  · exact Submodule.zero_mem _

section
variable {S : Type*} [IdemCommSemiring S]

private theorem expand {a A A' : S} (h : A = A' + a) (k : ℕ) :
    A^(k+1) ≤ A'^(k+1) + a*A^k := by
  have h' : A' ≤ A := h ▸ le_self_add
  induction k with
  | zero => simp [h]
  | succ k ih =>
    rw [pow_succ, show A^(k+1)*A = A^(k+1)*A' + a*A^(k+1) by rw [mul_comm a, ← mul_add, h]]
    apply add_le _ le_add_self
    refine (mul_le_mul_left ih _).trans ?_
    rw [add_mul, ← pow_succ, mul_assoc, pow_succ A]
    exact add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right h' _) _)

private theorem step {A A' B B' C a b : S}
    (hA : A = A' + a) (hB : B = B' + b) (hab : a*b ≤ C)
    (ihA : A'^(n+1+1)*B ≤ A'^(n+1)*(C+a*B))
    (ihB : A^(n+1)*B' ≤ A^n*(C+b*A)) :
    A^(n+1+1)*B ≤ A^(n+1)*C := by
  have ha : a ≤ A := hA ▸ le_add_self
  have h' : A' ≤ A := hA ▸ le_self_add
  have H : A^(n+1)*(a*B) ≤ A^(n+1)*C := by
    rw [hB, mul_add, mul_add]
    apply add_le _ (mul_le_mul_right hab _)
    rw [mul_left_comm]
    refine (mul_le_mul_right ihB a).trans ?_
    rw [mul_left_comm, pow_succ, mul_assoc]
    apply mul_le_mul_right
    rw [mul_add, ← mul_assoc _ b, mul_comm (a*b)]
    exact add_le (mul_le_mul_left ha _) (mul_le_mul_right hab _)
  refine (mul_le_mul_left (expand hA (n+1)) B).trans ?_
  rw [add_mul, mul_comm a, mul_assoc]
  apply add_le _ H
  refine ihA.trans ((mul_le_mul_left (pow_le_pow_left' h' (n+1)) _).trans ?_)
  rw [mul_add]
  exact add_le le_rfl H
end

private theorem extract (x : Fin m → R) (y : Fin n → R) :
    cont x ^ (n+1) * cont y ≤ cont x ^ n * cont (conv0 x y) := by
  induction m generalizing n with
  | zero =>
    rw [cont_zero x, pow_succ, mul_zero, zero_mul]
    exact bot_le
  | succ m ih =>
    induction n with
    | zero =>
      rw [cont_zero y, mul_zero]
      exact bot_le
    | succ n ih' =>
      apply step (cont_succ x) (cont_succ y) (first_term x y)
      · exact (ih _ _).trans (mul_le_mul_right (tail x y) _)
      · refine (ih' _).trans (mul_le_mul_right ?_ _)
        rw [conv0_comm, conv0_comm x y]
        exact tail y x

section
variable {S : Type*} [IdemCommSemiring S]

private theorem extract_all {A B C c D : S} {i j d : ℕ}
    (h : A^(n+1)*B ≤ A^n*C)
    (hA : A ≤ D) (hB : B ≤ D) (hC : c*C ≤ D)
    (h1 : 1 ≤ D) (hm : D*D ≤ D)
    (hd : d ≤ min (i-n) j) :
    c^d*(A^i*B^j) ≤ D := by
  induction d generalizing i j with
  | zero =>
    have hp (x : S) (hx : x ≤ D) (l : ℕ) : x^l ≤ D := by
      induction l with
      | zero => simpa only [pow_zero]
      | succ _ ih => rw [pow_succ]; exact (mul_le_mul' ih hx).trans hm
    rw [pow_zero, one_mul]
    exact (mul_le_mul' (hp _ hA i) (hp _ hB j)).trans hm
  | succ d ih =>
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ i by omega)
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
    have hh := ih (i := n+u) (j := v) (by omega)
    rw [pow_add A] at hh
    rw [pow_succ c, pow_add A, pow_add B, pow_one, mul_mul_mul_comm _ (A^u)]
    refine (mul_le_mul_right (mul_le_mul_left h _) _).trans ?_
    refine le_of_eq_of_le ?_ ((mul_le_mul' hh hC).trans hm)
    ac_rfl

end

private theorem monomial (x : Fin n → R) (k : Fin n → ℕ) (t : Finset (Fin n)) :
    ∏ i ∈ t, (x i)^k i ∈ cont x ^ (∑ i ∈ t, k i) := by
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | @insert i t h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h, pow_add]
    exact mul_mem_mul (pow_mem_pow _ (elt _ _) _) ih

/-- If a subring contains the input coordinates and all coefficients
of their convolution paid at a bonus factor `r`, it contains each
monomial with many copies of that bonus. -/
theorem synthesize (D : Subring R) (x : Bool × Fin n → R)
    (hx : ∀ i, x i ∈ D) (r : R) (hc : ∀ i : Fin (2*n-1), r * coeff x i ∈ D)
    (k : Bool × Fin n → ℕ) {d : ℕ}
    (hd : d ≤ min ((∑ i, k (false,i))-n) (∑ i, k (true,i))) :
    r^d * ∏ i, (x i)^k i ∈ D := by
  let f (b : Bool) (i : Fin n) := x (b, i)
  let D' := AddSubgroup.toIntSubmodule D.toAddSubgroup
  have hA (b) : cont (f b) ≤ D' := cont_le fun i => hx (b, i)
  have hC : (ℤ ∙ r) * cont (coeff x) ≤ D' := by
    rw [cont, span_mul_span, span_le]
    rintro t ⟨s, hs, _, ⟨i,rfl⟩, rfl⟩
    have hs' : s = r := hs
    subst s
    change r * coeff x i ∈ D
    rcases lt_or_ge i (2*n-1) with hi | hi
    · exact hc ⟨i,hi⟩
    · rw [coeff_of_ge _ hi, mul_zero]
      exact D.zero_mem
  rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm (∏ i, _)]
  apply extract_all (extract (f false) (f true)) (hA _) (hA _) hC
      (Submodule.one_le.mpr D.one_mem)
      (Submodule.mul_le.mpr fun _ ha _ hb => D.mul_mem ha hb) hd
  exact mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) _)
    (mul_mem_mul (monomial _ _ _) (monomial _ _ _))

end
end OAI.NumberTheory.Beal.Segre
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Bonus
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre
open OAI.NumberTheory.Transcendence.Arith Cone Degree Real Filter

variable {n : ℕ}

section
variable (L : PriceModel) {X : Type}

/-- Energy discount by closed leg synthesis (`z` is the scaled input). -/
private lemma closed_discount {A : Leg L X} (hA : A.Closed)
    (e : ℝ) (z : Bool × Fin n → X → L.K) (hz : ∀ i, z i ∈ A.space)
    (hc : ∀ i : Fin (2*n-1), L.scl (-e) • coeff z i ∈ A.space)
    (k : Bool × Fin n → ℕ) :
    L.scl (-(e * segreCount k)) • ∏ i, z i ^ k i ∈ A.space := by
  apply L.shrink (b := L.scl (-e) ^ segreCount k)
  · rw [L.av_scl, map_pow, L.av_scl, neg_neg, neg_neg, ← exp_nat_mul, mul_comm]
  let r : X → L.K := fun _ => L.scl (-e)
  have p := synthesize hA.subring z hz r hc k (d := segreCount k) le_rfl
  exact p

private lemma scaled_coeff (x : Bool × Fin n → X → L.K) (u : L.K) (j : ℕ) :
    coeff (fun i => u • x i) j = u^2 • coeff x j := by
  unfold coeff
  simp_rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  split
  · rw [smul_mul_smul_comm, sq]
  · rw [smul_zero]

private lemma has_power_term {I : Type} [Fintype I] [Finite X]
    (y : I → X → L.K) (hy : ∀ i x, y i x ∈ L.int)
    {s : ℝ} (hs : 0 ≤ s) (i : I) :
    L.scl s • y i ∈ (∑ j, Leg.power L (L.scl s • y j)).space := by
  apply Leg.le_iff.mp (Finset.single_le_sum (fun _ _ => Leg.nonneg _) (Finset.mem_univ i))
  exact Leg.mem_power (fun x => L.int.mul_mem (L.scl_mem_int.mpr hs) (hy i x))

private lemma bonus_at_line [Finite X] (x : Bool × Fin n → X → L.K)
    (hx : ∀ i z, x i z ∈ L.int) (hc : ∀ i z, coeff x i z ∈ L.int)
    (s so' e : ℝ) (hs : 0 ≤ s) (ho : 0 ≤ so') (he : so' = 2*s-e)
    (k : Bool × Fin n → ℕ) :
    L.scl (-(e * segreCount k)) • ∏ i, (L.scl s • x i) ^ k i ∈
      ((∑ i, Leg.power L (L.scl s • x i)) +
        (∑ j : Fin (2*n-1), Leg.power L (L.scl so' • coeff x j))).space := by
  apply closed_discount L
  · exact (Leg.Closed.sum (fun _ _ => Leg.closed_power ..)).add
      (Leg.Closed.sum (fun _ _ => Leg.closed_power ..))
  · exact fun i => Leg.le_add_left _ _ (has_power_term L x hx hs i)
  · intro j
    apply Leg.le_add_right
    rw [scaled_coeff, smul_smul]
    apply L.shrink _ (has_power_term L (fun j : Fin (2*n-1) => coeff x j) (fun _ => hc _) ho j)
    rw [map_mul, map_pow, L.av_scl, L.av_scl, L.av_scl,
      ← exp_nat_mul, ← exp_add, exp_le_exp, he]
    push_cast
    exact le_of_eq (by ring)

end

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (Z : ScaledModel v κ)

lemma convLift_spec (z : Z.ι) (k : ℕ) (x : Bool × Fin n → Z.R z) :
    convLift Z n z k x ∈ (Z.lab z.1).S z.2 ∧
      Z.red z (convLift Z n z k x) = coeff x k := by
  let L := Z.lab z.1
  let y (i) : L.S z.2 := ⟨L.lift z.2 (x i), L.lift_mem _⟩
  have he : convLift Z n z k x = (coeff y k).val := by
    change Pi.evalRingHom _ x (convLift Z n z k) = (L.S z.2).subtype (coeff y k)
    rw [convLift, map_coeff, map_coeff]
    rfl
  rw [he]
  refine ⟨(coeff y k).prop, (L.red_coe _).trans ?_⟩
  rw [map_coeff, show (fun i => L.π z.2 (y i)) = x from funext fun i =>
    (L.red_coe _).symm.trans (L.red_lift (x i))]

namespace Mesh
variable (M : Mesh)

lemma bonus (n : ℕ) :
    Bonus Z.u Z.lab Z.b (fun _ => M.s) (M.trialLegs Z n)
      (fun z j k => M.e j / Z.b z * segreCount k) :=
  Eventually.of_forall fun z j k =>
    bonus_at_line (X := Bool × Fin n → Z.R z) (n := n) (Z.lab z.1).lab
      (fun i x => (Z.lab z.1).lift z.2 (x i))
      (fun i x => (Z.lab z.1).lift_av (x i))
      (fun i x => (Z.lab z.1).av_le_one_of_mem (convLift_spec Z z i x).1)
      (M.s j / Z.b z.1) (M.so j / Z.b z.1) (M.e j / Z.b z.1)
      (div_nonneg (M.spos j).le (Z.b_pos _).le)
      (div_nonneg (M.sopos j).le (Z.b_pos _).le)
      (by rw [so, sub_div, mul_div_assoc]) k

end Mesh
end OAI.NumberTheory.Beal.Segre
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Trial
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.Feeds.zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile ScaledModel Degree Filter MeasureTheory Real
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (g : Angle) (n : ℕ)

namespace Mesh

variable (M : Mesh) [Z.WindowLaws]

section roof
variable {I : Sector} {X : Z.ι → Type} [∀ z, Finite (X z)] [∀ z, Nonempty (X z)]
    {A : ∀ z, Env (X z)}

private lemma read_sup {J : Type} {x : ∀ z, X z → Z.R z}
    (hx : ∀ᶠ z in Z.U, (A z).Typed I (x z))
    (f : J → ℝ → ℝ) (hf : ∀ j, Radial 0 (f j)) {s : Finset J} (hs : s.Nonempty) :
    ((Z.win I .id 0 (s.sup' hs f)).read x : Read Z.series A) =
      s.sup (fun j => (Z.win I .id 0 (f j)).read x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simp
  | cons j s hj hs ih =>
    have hg : Radial 0 (s.sup' hs f) :=
      Finset.sup'_induction _ _ (fun _ hx _ hy => hx.sup hy) (fun j _ => hf j)
    rw [Finset.sup'_cons hs, Finset.sup_cons, ← ih, ← Probe.read_sup hx, win_sup (hf j) hg]
    rfl

private lemma realizes_roof [Bose] {s : M.J → ℝ} (hs : ∀ j, 0 < s j)
    (x : ∀ z, X z → Z.B) (y : ∀ z, X z → Z.R z)
    (hx : ∀ z, (A z).Typed I (x z))
    (hy : ∀ z w, x z w ∈ (Z.lab z.1).S z.2 ∧ Z.red z (x z w) = y z w) :
    ((Z.win I .id 0 (roof M.h s)).read y : Read Z.series A).Realizes
      (fun z => ∑ j, (Leg.power (Z.series.lab z)
        ((Z.series.lab z).scl (s j / Z.b z.1) • x z)).atSite (up (M.h j))) := by
  have e : (fun z w => Z.red z (x z w)) = y := funext fun z => funext fun w => (hy z w).2
  have ht : ∀ᶠ z in Z.U, (A z).Typed I (fun w => Z.red z (x z w)) :=
    .of_forall fun z _ _ h => congrArg _ (hx z h)
  rw [← e, roof_as_sup, read_sup Z ht _ (fun j => Radial.hinge _ _ (hs j))]
  exact Read.realizes_finset_sup fun j _ =>
    realizes_hinge (u := fun i => (Z.lab i).lab.scl _) (hs j)
      (.of_forall fun i => (Z.lab i).lab.av_scl _)
      (.of_forall fun z => ⟨hx z, fun w => (hy z w).1⟩)

end roof

variable [Bose]

private lemma oneCost_eq (I : Sector) {s : M.J → ℝ} (hs : ∀ j, 0 < s j) :
    oneCost Z.u Z.lab Z.b I 0 (fun j => up (M.h j)) s =
      (Z.win I .id 0 (roof M.h s)).cap 0 := by
  rw [Probe.cap, ← Probe.defect_of_ge (tap_le_win_zero (radial_roof _ _ hs)), ← Probe.cost_read_id]
  symm
  exact (realizes_roof Z M hs (fun z => (Z.lab z.1).lift z.2) (fun _ => id)
    (fun _ => Env.typed_atom) (fun z x => ⟨(Z.lab z.1).lift_mem x, (Z.lab z.1).red_lift x⟩)).cost

private lemma exposed [DecidableEq M.J] (I : Sector) :
    Exposed Z.u Z.lab Z.b I 0 (fun j => up (M.h j)) M.s (fun j => I.mass * M.exposure j) := by
  intro j
  have hd := (Segre.exposure _ _ M.inj j (M.hpos j) (M.spos j)).2.const_mul I.mass
  rw [mul_neg] at hd
  refine ⟨_,hd,?_⟩
  filter_upwards [lt_mem_nhds (neg_lt_zero.mpr (M.spos j))] with t ht
  have hs (i) : 0 < (M.s + Pi.single j t : M.J → ℝ) i := by
    rcases eq_or_ne i j with rfl | hij
    · simpa using (neg_lt_iff_pos_add'.mp ht)
    · simpa [hij] using M.spos i
  have h₁ := radial_roof M.h _ hs
  have h₂ := radial_roof M.h M.s M.spos
  have hi := h₁.logIntegrable_sub h₂ |t| fun _ hr => by
    simpa using roof_lip M.h M.s j t 0 hr
  have he :
      (Z.win I .id 0 (roof M.h (M.s + Pi.single j t))).cap 0 -
        (Z.win I .id 0 (roof M.h M.s)).cap 0 =
        Asymptotic.const Z.U (I.mass *
          ∫ r, roof M.h (M.s + Pi.single j t) r - roof M.h M.s r ∂logHaar) := by
    rw [Probe.cap, Probe.cap, sub_sub_sub_cancel_right,
      win_len_sub h₁ h₂ hi, Shape.card_id, Nat.cast_one, one_mul]
  exact (congrArg₂ (· - ·) (oneCost_eq Z M I hs) (oneCost_eq Z M I M.spos)).trans he

omit [Bose] in
private lemma batch {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X : ι → Type} [∀ z, Finite (X z)] [∀ z, Nonempty (X z)] {A : ∀ z, Env (X z)}
    {J D : Type} [Fintype J] [Fintype D] (a : J → Plane)
    {R : D → Read L A} (p : ∀ z, J → D → Leg (L.lab z) (X z))
    (h : ∀ d, (R d).Realizes (fun z => ∑ j, (p z j d).atSite (a j))) :
    (Finset.univ.sup R).Realizes (fun z => ∑ j, (∑ d, p z j d).atSite (a j)) := by
  refine (Read.realizes_finset_sup (fun d _ => h d)).congr (.of_forall fun z => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let f : Leg (L.lab z) (X z) →+ Body (L.lab z) (X z) :=
    ⟨⟨(·.atSite (a j)), Leg.atSite_zero _⟩, fun x y => x.atSite_add y _⟩
  exact (map_sum f (p z j) Finset.univ).symm

private lemma realizes_fresh :
    (fresh Z g n M.G).Realizes
      (fun z => ∑ j, (plain Z.lab Z.b (fun _ => M.s) z j).atSite (up (M.h j))) := by
  unfold fresh inputs
  refine batch (L := Z.series) (A := envs g n Z.R) (D := Bool × Fin n) (fun j => up (M.h j))
    (fun z j i => Leg.power _ (valAt Z.lab Z.b (fun _ => M.s) z j i)) fun i => ?_
  exact realizes_roof Z M (A := envs g n Z.R) (I := g.side i.1) M.spos
    (fun z x => (Z.lab z.1).lift z.2 (x i)) (fun _ x => x i)
    (fun _ _ _ he => congrArg _ (he i le_rfl))
    (fun z _ => ⟨(Z.lab z.1).lift_mem _, (Z.lab z.1).red_lift _⟩)

private lemma realizes_trial :
    (M.trial Z g n).Realizes
      (fun z => ∑ j, (M.trialLegs Z n z j).atSite (up (M.h j))) := by
  let p (z : Z.ι) (j) (k : Fin (2*n-1)) := Leg.power (Z.series.lab z)
    ((Z.series.lab z).scl (M.so j / Z.b z.1) • convLift Z n z k)
  have ho : (outputs g n (Z.win g.all .id 0 M.F)).Realizes
      (fun z => ∑ j, (∑ k, p z j k).atSite (up (M.h j))) := by
    unfold outputs
    refine batch (L := Z.series) (fun j => up (M.h j)) p fun k => ?_
    exact realizes_roof Z M (A := envs g n Z.R) (I := g.all) M.sopos (fun z => convLift Z n z k)
      (fun _ x => coeff x k) (fun _ => typed _) (fun _ => convLift_spec Z _ k)
  refine ((M.realizes_fresh Z g n).sup ho).congr (.of_forall fun z => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (Leg.atSite_add _ _ _).symm

lemma trial_lower [SegreTheory] :
    Asymptotic.const Z.U ((2*(n:ℝ) - √(2*(n:ℝ)))/2 * (g.ω * M.gain)) ≤
      (M.trial Z g n).cost - (fresh Z g n M.G).cost := by
  classical
  rw [(M.realizes_trial Z g n).cost, (M.realizes_fresh Z g n).cost, gain, Finset.mul_sum]
  simp_rw [mul_left_comm g.ω (M.e _)]
  exact SegreTheory.bound Z.u Z.lab Z.b Z.rate (fun i => g.side i.1) 0
    (fun j => up (M.h j)) M.s (fun j => g.ω * M.exposure j) M.e (M.trialLegs Z n)
    M.spos M.ele M.enonneg (fun j => mul_nonneg g.omega_pos.le (M.exposure_nonneg j))
    (fun i => by simpa only [g.mass_side] using M.exposed Z (g.side i.1)) (M.bonus Z n)

end Mesh
end OAI.NumberTheory.Beal.Segre
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Comparison
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasTapMod_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.Feeds.zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.widen_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile ScaledModel Degree Filter MeasureTheory Real
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (g : Angle) (n : ℕ) (D : Band) (t : ℝ)

lemma mainTerm_nonneg : 0 ≤ mainTerm n := by
  rcases n with _ | n
  · simp [mainTerm]
  · refine sub_nonneg.mpr ((sqrt_le_left (by positivity)).mpr ?_)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-! ## Gluing a condition (joint interpolation) across a cut -/

private lemma glue {ι : Type} {u : Ultrafilter ι} {L : Series u} {X : ι → Type}
    [∀ z, Finite (X z)] [∀ z, AddCommGroup (X z)] {A B : Sector}
    (h : B ≤ A)
    (C : Probe L A X → Prop) (mono : ∀ ⦃P Q⦄, P ≤ Q → C Q → C P)
    (sup : ∀ ⦃P Q⦄, C P → C Q → C (P ⊔ Q)) (P : Probe L A X)
    (pieces : ∀ I ≤ A, B = I ∨ B.Apart I → ∃ Q, C Q ∧ P.res I ≤ Q.res I) :
    C P := by
  suffices aux : ∀ I, B ≤ I → I ≤ A → ∃ Q, C Q ∧ P.res I ≤ Q.res I by
    obtain ⟨Q,hQ,hPQ⟩ := aux A h le_rfl
    exact mono (by simpa using hPQ) hQ
  intro I hI
  induction hI using Sector.subsector_induction with
  | self => exact fun _ => pieces B h (.inl rfl)
  | @split I J K' s hJ _ ih =>
    intro hi
    obtain ⟨Q,hQ,hPQ⟩ := ih (s.left_le.trans hi)
    obtain ⟨R,hR,hPR⟩ := pieces K' (s.right_le.trans hi) (.inr (s.apart.mono hJ le_rfl))
    refine ⟨Q ⊔ R, sup hQ hR, ?_⟩
    have hj : (P.res I).res J ≤ ((Q ⊔ R).res I).res J := by
      rw [Probe.res_res _ hi s.left_le, Probe.res_res _ hi s.left_le]
      exact hPQ.trans (Probe.res_mono (s.left_le.trans hi) le_sup_left)
    have hk : (P.res I).res K' ≤ ((Q ⊔ R).res I).res K' := by
      rw [Probe.res_res _ hi s.right_le, Probe.res_res _ hi s.right_le]
      exact hPR.trans (Probe.res_mono (s.right_le.trans hi) le_sup_right)
    rcases s with s | s
    · exact (Probe.le_split s).mpr ⟨hj,hk⟩
    · exact (Probe.le_split s).mpr ⟨hk,hj⟩

/-! ## Joint trial interpolation -/

variable [Z.WindowLaws]

private lemma half_mem : (1/2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num

namespace Mesh

private lemma fresh_interp (M : Mesh) :
    Read.Interp (1/2) ⊥ (fresh Z g n M.G2) (fresh Z g n M.G) := by
  rw [← inputs_tap_zero g n]
  unfold fresh inputs
  refine Read.interp_finset_sup fun i _ => ?_
  simpa only [win_const, up_zero] using!
    (Z.interp_win (S := .id) (.const 0) M.radial_G2 M.radial_G half_mem
      (fun _ _ => by unfold G2; exact le_of_eq (by ring)) (typed_input i))

variable {g D t} {M : Mesh}

/-- On each piece, use the target window as applicable (given by profile `w`),
then fill in the complementary endpoint using the residual-output profile. -/
private lemma piece (h : M.Fits g D t) {I} (hi : I ≤ g.all)
    {w : ℝ → ℝ} (hw : Radial 0 w)
    (ok : ∀ z ∈ I, z ∈ Set.Ioo g.wide.lo g.wide.hi → ∀ r ∈ D, t ≤ w r)
    (useWindow : Z.view ⟨_,_,hi⟩ .id 0 w ≤ window Z g D t) :
    Read.Interp (1/2) (outputs g n (window Z g D t)) (fresh Z g n M.G2)
      (outputs g n (Z.view ⟨_,_,hi⟩ .id 0 M.F)) := by
  let res := Z.view ⟨_,_,hi⟩ .id 0 (M.residual w)
  have hr := M.radial_residual hw
  have supply : outputs g n res ≤ fresh Z g n M.G2 :=
    outputs_le_inputs _ fun _ _ _ =>
      has_view_mul M.radial_G2 M.radial_G2 hr g.left_le g.right_le (h.energy I hw ok)
  refine Read.Interp.mono ?_ (outputs_le useWindow) supply le_rfl
  unfold outputs res
  exact Read.interp_finset_sup fun k _ =>
    interp_view hw hr M.radial_F half_mem (fun _ _ => M.residual_mid ..) (typed_output k)

private lemma trial_interp (h : M.Fits g D t) :
    Read.Interp (1/2) (outputs g n (window Z g D t)) (fresh Z g n M.G2) (M.trial Z g n) := by
  let C (P : Probe Z.series g.all Z.R) :=
    Read.Interp (1/2) (outputs g n (window Z g D t)) (fresh Z g n M.G2) (outputs g n P)
  suffices ho : C (Z.win g.all .id 0 M.F) by
    simpa only [bot_sup_eq, sup_idem, trial] using (fresh_interp Z g n M).sup ho
  refine glue g.wide_le C (fun _ _ he hq => hq.mono le_rfl le_rfl (outputs_le he)) ?_ _ ?_
  · unfold C
    intro P Q hp hq
    rw [outputs_sup]
    simpa only [sup_idem] using hp.sup hq
  intro I hi hi'
  refine ⟨Z.view ⟨_,_,hi⟩ .id 0 M.F, ?_, ?_⟩
  · have hw := (D.window_up 0 t).toRadial
    rcases hi' with rfl | ha
    · refine piece Z n h hi hw ?_ le_rfl
      intro _ _ _ _ hr
      rw [D.up_of_mem _ _ hr]
      exact le_max_right ..
    · refine piece Z n h hi (.const 0) ?_ ?_
      · intro z hz hzw
        rcases ha with ha | ha
        · exact False.elim (hzw.2.not_ge (ha.trans hz.1))
        · exact False.elim (hzw.1.not_ge (hz.2.trans ha))
      · rw [view_const]
        exact Z.tap_le_view (c := ⟨_,_,g.wide_le⟩) (S := .id) hw
  · exact (win_res M.radial_F hi).le.trans (view_res (c := ⟨_,_,hi⟩)).ge

private lemma fresh_cost (g : Angle) {f : ℝ → ℝ} (hf : Radial 0 f) :
    (fresh Z g n f).cost =
      ∑ i : Bool × Fin n, (Z.win (g.side i.1) .id 0 f).cap (up 0) := by
  rw [fresh, inputs_cost, up_zero]
  exact Finset.sum_congr rfl fun _ _ => Probe.defect_of_ge (Z.tap_le_win_zero (S := .id) hf)

private lemma fresh_double (g : Angle) (M : Mesh) :
    (fresh Z g n M.G2).cost = (2:ℝ) • (fresh Z g n M.G).cost := by
  rw [fresh_cost _ _ _ M.radial_G2, fresh_cost _ _ _ M.radial_G, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [win_cap_μ M.radial_G2, win_cap_μ M.radial_G]
  simp_rw [sub_zero, G2, integral_const_mul]
  exact Asymptotic.mk_const_mul 2 _

private lemma compare [Bose] [SegreTheory] (h : M.Fits g D t) :
    Asymptotic.const Z.U (mainTerm n * (g.ω * M.gain)) ≤
      (outputs g n (window Z g D t)).cost := by
  have hu := (trial_interp Z n h).cost half_mem
  rw [fresh_double, smul_smul, show (1/2:ℝ)*2=1 by norm_num, one_smul, ← sub_le_iff_le_add] at hu
  have hb := smul_le_smul_of_nonneg_left ((M.trial_lower Z g n).trans hu) (zero_le_two (α := ℝ))
  rw [smul_smul, show (2:ℝ)*(1 - 1/2)=1 by norm_num, one_smul,
    ← map_smul, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ (by norm_num)] at hb
  exact hb

end Mesh

lemma compare [Bose] [SegreTheory] (ht : 0 ≤ t) :
    Asymptotic.const Z.U (mainTerm n * (g.ω * (D.len * t))) ≤
      (outputs g n (window Z g D t)).cost := by
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  let f (b) := mainTerm n * (g.ω * b)
  have hc : ContinuousAt f (D.len * t) :=
    continuousAt_const.mul (continuousAt_const.mul continuousAt_id)
  obtain ⟨b,hb,hf⟩ := (eventually_mem_nhdsWithin.and
    ((hc.continuousWithinAt (s := Set.Iio (D.len * t))).eventually
      (lt_mem_nhds (sub_lt_self _ hε)))).exists
  obtain ⟨M,hfit,hg⟩ := Mesh.exists_gain_gt g D ht hb
  have hm : f b ≤ f M.gain := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hg.le g.omega_pos.le) (mainTerm_nonneg n)
  rw [← sub_le_iff_le_add, ← map_sub]
  exact (Asymptotic.const_le.mpr ((le_of_lt hf).trans hm)).trans (Mesh.compare Z n hfit)

end OAI.NumberTheory.Beal.Segre
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Labels
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.PriceAt.scale_int _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre
open Filter Polynomial

lemma modp_eq_zero {p : Nat.Primes} {R : Type} [CommRing R] {x : R} :
    modp p x = 0 ↔ (p.val : R) ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

private lemma map_int_eval {A R : Type} [CommRing A] [CommRing R]
    (f : A →+* R) (x : A) (g : ℤ[X]) :
    f (aeval x g) = aeval (f x) g :=
  (aeval_algHom_apply f.toIntAlgHom x g).symm

private lemma exists_model (p : Nat.Primes) (F : Type) [Field F] [Finite F] [CharP F p.val] :
    ∃ (g : ℤ[X]) (s : F → ℤ[X]), g.Monic ∧ 0 < g.natDegree ∧
      ∀ (R : Type) [CommRing R] (x : R), (p.val : R) = 0 → aeval x g = 0 →
        ∃ φ : F →+* R, ∀ y, aeval x (s y) = φ y := by
  have : Fact p.val.Prime := ⟨p.prop⟩
  let := (ZMod.castHom (dvd_refl p.val) F).toAlgebra
  let pb := Field.powerBasisOfFiniteOfSeparable (ZMod p.val) F
  have hmono := minpoly.monic pb.isIntegral_gen
  have hsurj : Function.Surjective (algebraMap ℤ (ZMod p.val)) := ZMod.intCast_surjective
  obtain ⟨g,hg,hd,hm⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts _).mpr (fun _ => hsurj _)) hmono
  have hrep (y : F) : ∃ f : ℤ[X], aeval pb.gen (f.map (algebraMap ℤ (ZMod p.val))) = y := by
    obtain ⟨r,-,hr⟩ := pb.exists_eq_aeval y
    obtain ⟨f,rfl⟩ := map_surjective _ hsurj r
    exact ⟨f,hr.symm⟩
  choose s hs using hrep
  refine ⟨g,s,hm,hd.symm ▸ minpoly.natDegree_pos pb.isIntegral_gen,?_⟩
  intro R _ x hp hx
  let := (ZMod.castHom (ringChar.dvd hp) R).toAlgebra
  have he : aeval x (minpoly (ZMod p.val) pb.gen) = 0 := by
    rw [← hg, aeval_map_algebraMap, hx]
  refine ⟨(pb.lift _ he).toRingHom, fun y => ?_⟩
  have e := pb.lift_aeval _ he ((s y).map (algebraMap ℤ (ZMod p.val)))
  rw [hs, aeval_map_algebraMap] at e
  exact e.symm

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes} (L : LocalModel B p)
variable (F : Type) [Field F] [Finite F]

private lemma small (z : L.O) (hz : modp p z = 0) : L.av z < 1 := by
  obtain ⟨z',rfl⟩ := modp_eq_zero.mp hz
  rw [Subring.coe_mul, Subring.coe_natCast, map_mul]
  exact (mul_le_of_le_one_right (L.av.nonneg _) (L.av_le_one z'.prop)).trans_lt L.av_p_lt

private lemma large (z z' : L.O) (hz : modp p z * modp p z' = 1) :
    L.av z = 1 := by
  have h := small L (z*z'-1) (by rw [map_sub, map_mul, map_one, hz, sub_self])
  change L.av ((z : B) * z' - 1) < 1 at h
  have he : L.av z * L.av z' = 1 := by
    simpa using L.ultra.add_eq_right_of_lt (h.trans_eq (map_one L.av).symm)
  refine le_antisymm (L.av_le_one z.prop) ?_
  exact he.ge.trans (mul_le_of_le_one_right (L.av.nonneg _) (L.av_le_one z'.prop))

omit [CharZero B] in
private lemma root {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (e : K →+* B) (g : ℤ[X]) (hd : 0 < g.natDegree) :
    ∃ x : B, aeval x g = 0 := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_aeval_eq_zero K g
    (natDegree_pos_iff_degree_pos.mp hd).ne'
  exact ⟨e y, by rw [← map_int_eval, hy, map_zero]⟩

/-- Residue labels in lab `L`, whose reductions eventually give a ring
homomorphism modulo p. -/
lemma labels [CharP F p.val] :
    ∃ l : F → B,
      ((∀ x, l x ∈ L.O) ∧
       (∀ x, L.av (l x ^ Nat.card F - l x) < 1) ∧
       (∀ x y, x ≠ y → L.av (l x - l y) = 1)) ∧
      ∀ᶠ i in LocalModel.U B,
        ∃ φ : F →+* Modp p (L.R i), ∀ x, modp p (L.red i (l x)) = φ x := by
  obtain ⟨g,s,hm,hd,rep⟩ := exists_model p F
  obtain ⟨x,hx⟩ := root (Classical.choice L.hasQbar) g hd
  have hxO : x ∈ L.O := L.mem_O_of_isIntegral ⟨g,hm,hx⟩
  let l (y) := aeval x (s y)
  have special (A : Subring B) (hxA : x ∈ A) (R : Type) [CommRing R] (f : A →+* R) :
      ∃ (r : F → A) (φ : F →+* Modp p R),
        (∀ y, l y = (r y : B)) ∧ ∀ y, modp p (f (r y)) = φ y := by
    let a : A := ⟨x,hxA⟩
    have hg : aeval a g = 0 := Subtype.ext ((map_int_eval A.subtype a g).trans hx)
    have hp : (p.val : Modp p R) = 0 :=
      (map_natCast (modp (R := R) p) _).symm.trans (modp_eq_zero.mpr dvd_rfl)
    let t := (modp p).comp f
    obtain ⟨φ,hφ⟩ := rep _ (t a) hp
      ((map_int_eval t a g).symm.trans (by rw [hg, map_zero]))
    exact ⟨fun y => aeval a (s y), φ, fun y => (map_int_eval A.subtype a _).symm,
      fun y => (map_int_eval t a _).trans (hφ y)⟩
  refine ⟨l,?_,?_⟩
  · obtain ⟨r,φ,hr,hφ⟩ := special L.O hxO _ (.id _)
    change ∀ y, modp p (r y) = φ y at hφ
    simp only [hr]
    refine ⟨fun y => (r y).prop, fun y => ?_, fun y z hyz => ?_⟩
    · let := Fintype.ofFinite F
      refine small L (r y ^ Nat.card F - r y) ?_
      rw [map_sub, map_pow, hφ, ← map_pow, Nat.card_eq_fintype_card,
        FiniteField.pow_card, sub_self]
    · refine large L (r y - r z) (r (y-z)⁻¹) ?_
      rw [map_sub, hφ, hφ, hφ, ← map_sub, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hyz), map_one]
  · filter_upwards [L.eventually_mem_S hxO] with i hi
    obtain ⟨r,φ,hr,hφ⟩ := special _ hi _ (L.π i)
    exact ⟨φ, by simpa only [hr, LocalModel.red_coe] using hφ⟩

end OAI.NumberTheory.Beal.Segre
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Period
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Cone.Env.atom_rel _root_.OAI.NumberTheory.Beal.Cone.Env.local_atom _root_.OAI.NumberTheory.Beal.Cone.Env.pi_rel _root_.OAI.NumberTheory.Beal.Cone.Env.prod_rel _root_.OAI.NumberTheory.Beal.Cone.Env.rel_refl _root_.OAI.NumberTheory.Beal.Cone.Env.typed_atom _root_.OAI.NumberTheory.Beal.Cone.Rows.env_atom _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_up _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.Sector.width_const _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.typed_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.typed_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.widen_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre
open Profile Real

variable (g : Angle) {q k t : ℝ}

private lemma length_loss (hq : 2 ≤ q) :
    log ((1+g.η)/(1-g.η)) ≤ 6*g.η * log q := by
  have lq : 1/2 ≤ log q := calc
    _ = 1 - (2:ℝ)⁻¹ := by norm_num
    _ ≤ log 2 := one_sub_inv_le_log_of_pos (by norm_num)
    _ ≤ _ := log_le_log (by norm_num) hq
  have hp := g.pos
  have hm : 0 < 1 - g.η := by linarith [g.small]
  calc
    _ ≤ (1+g.η)/(1-g.η) - 1 := log_le_sub_one_of_pos (div_pos (by positivity) hm)
    _ ≤ 6*g.η * (1/2) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hm]
      nlinarith [g.small]
    _ ≤ _ := mul_le_mul_of_nonneg_left lq (by positivity)

lemma periods (hq : 2 ≤ q) (hk : 0 < k) (ht : 0 ≤ t) :
    ∃ D E : Band,
      Covers q E ∧ E.len = log q ∧
      (1 - 6*g.η) * log q ≤ D.len ∧
      (∀ r, 0 < r → r * (D.up 0 t r - 0) ≤ k) ∧
      ∀ b : Bool, EnergyLe (g.side b) (g.side (!b)) g.wide
        (E.up 0 (3*t)) (fun _ => 0) (D.up 0 t) := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  let c := (1-g.η)/2
  let d := (1+g.η)/2
  have hc3 : 1/3 ≤ c := by unfold c; linarith [g.small]
  have hc : 0 < c := by linarith
  have hd : 0 < d := by unfold d; linarith [g.pos]
  have hcd : d < c*q := calc
    _ < c*2 := by unfold c d; linarith [g.small]
    _ ≤ _ := mul_le_mul_of_nonneg_left hq hc.le
  let a := k/(t+1)
  have ha : 0 < a := div_pos hk (by linarith)
  let E : Band :=
    ⟨d*a/q, d*a, by positivity, div_lt_self (mul_pos hd ha) hq1⟩
  let D : Band :=
    ⟨E.lo/c, a, div_pos E.pos hc, (div_lt_iff₀ hc).mpr <|
      (div_lt_iff₀ hq0).mpr (by linear_combination mul_lt_mul_of_pos_right hcd ha)⟩
  refine ⟨D,E,E.covers hq1 (mul_div_cancel₀ _ hq0.ne').le,?_,?_,?_,?_⟩
  · exact congrArg log (show d*a/(d*a/q) = q by field_simp)
  · have hratio : D.hi/D.lo = q/(d/c) := by
      change a/(d*a/q/c) = _
      field_simp
    rw [Band.len, hratio, log_div hq0.ne' (div_pos hd hc).ne']
    unfold d c
    rw [div_div_div_cancel_right₀ (show (2:ℝ) ≠ 0 by norm_num)]
    linarith only [length_loss g hq]
  · intro r hr
    rw [sub_zero]
    by_cases h : r ∈ D
    · rw [D.up_of_mem _ _ h, max_eq_right ht]
      have := (lt_div_iff₀ (by positivity : 0 < t+1)).mp h.2
      linarith only [this, hr]
    · simpa [D.up_of_notMem _ _ h] using hk.le
  · intro b x hx y hy z hz r₁ r₂ r h₁ _ hr hadd hs
    rw [mul_zero, add_zero]
    by_cases h : r ∈ D
    · have hrad : r₁ ∈ Set.Icc (c*r) (d*r) := by
        cases b
        · exact (g.radii_wide hx hy hz hr.le hadd hs).1
        · exact (g.radii_wide hy hx hz hr.le
            ((add_comm r₂ r₁).trans hadd) ((add_comm ..).trans hs)).2
      have he : r₁ ∈ E :=
        ⟨((div_le_iff₀' hc).mp h.1).trans hrad.1,
         hrad.2.trans_lt (mul_lt_mul_of_pos_left h.2 hd)⟩
      rw [D.up_of_mem _ _ h, E.up_of_mem _ _ he, max_eq_right ht,
        max_eq_right (by positivity), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ ht
      linarith only [hrad.1, mul_le_mul_of_nonneg_right hc3 hr.le]
    · rw [D.up_of_notMem _ _ h, mul_zero]
      rcases h₁.eq_or_lt with e | h₁
      · rw [← e, zero_mul]
      · exact mul_nonneg h₁.le ((E.window_up ..).toRadial.le h₁)

end OAI.NumberTheory.Beal.Segre
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Twin
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre

open Cone ProbeCalculus Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {g : Angle} {R S : ι → Type}
variable [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
variable [∀ i, CommRing (S i)] [∀ i, Finite (S i)]

lemma base_map {W : World L} {J : Sector} {y : W.Val S} (h : Base W J y) (f : ∀ z, S z → R z) :
    Base W J (fun z w => f z (y z w)) := by
  obtain ⟨ht,ha⟩ := World.has_tap.mp h
  exact World.has_tap.mpr ⟨ht.map f, ha.map f⟩

namespace Twin

variable {n : ℕ} {A : Sides L g R} {B : Sides L g S}
  {P : Probe L g.all R} {Q : Probe L g.all S} {label : ∀ i, S i → R i}
  (h : Twin n A B P Q label)
include h

private lemma see_output {W : World L} {x : Vector W n R} {y : Vector W n S}
    (hx : W.Assigns (envs g n R) x) (hy : W.Sees (outputs g n Q) y)
    (he : W.Sees (inputs g n A) (x - labelAll W label y)) :
    W.Sees (outputs g n P) x := by
  let z := labelAll W label y
  have H (i) : W.Has (A i.1) (get W x i - get W z i) := (sees_inputs.mp he).2 i
  refine sees_outputs.mpr ⟨hx, fun k => ?_⟩
  have hm : W.Has P (prodCoeff W z k) :=
    h.descend W y k hy.assigns ((sees_outputs.mp hy).2 k)
  rw [← sub_add_cancel (prodCoeff W x k) (prodCoeff W z k)]
  refine World.Has.add ?_ hm
  refine has_coeff_diff (fun i j => ?_) k
  have hid (a b c d : W.Val R) : a*b-c*d = (a-c)*b+(b-d)*c := by ring
  rw [hid]
  exact (h.mul W false _ _ (H (false,i)) (assigns_iff.mp hx (true,j))).add
    (h.mul W true _ _ (H (true,j)) (base_map (assigns_iff.mp hy.assigns (false,i)) label))

private lemma see_recovery {W : World L} {x : Vector W n R} {y : Vector W n S}
    (hy : W.Assigns (envs g n S) y) (hx : W.Sees (inputs g n A) x)
    (he : W.Sees (inputs g n A) (x - labelAll W label y)) :
    W.Sees (inputs g n B) y := by
  let z := labelAll W label y
  refine sees_inputs.mpr ⟨hy, fun i => h.recover W i.1 _ (assigns_iff.mp hy i) ?_⟩
  change W.Has (A i.1) (get W z i)
  rw [← sub_sub_cancel (get W x i) (get W z i)]
  exact ((sees_inputs.mp hx).2 i).sub ((sees_inputs.mp he).2 i)

theorem compare : (outputs g n P).cost ≤ (outputs g n Q).cost := by
  let X := envs g n R
  let Y := envs g n S
  let XY := fun z => (X z).prod (Y z)
  let f (z : ι) (p : (Bool × Fin n → R z) × (Bool × Fin n → S z)) :=
    fun i => p.1 i - label z (p.2 i)
  have hf : ∀ᶠ z in u, (XY z).Local (X z) (f z) := .of_forall fun z _ _ _ h i hi =>
    congrArg₂ (· - label z ·) (h.1 i hi) (h.2 i hi)
  let D : Read L XY := (inputs g n A).comap f
  let Q' : Read L XY := (outputs g n Q).right X
  have hd : D.UB ⊥ (inputs g n A).cost := by
    have h₁ := (inputs_ub (n := n) A).comap hf
    rw [Read.comap_bot hf] at h₁
    exact h₁
  have hp : (outputs g n P).left Y ≤ D ⊔ Q' := by
    refine Read.le_iff.mpr fun W p hp => World.sees_left_q852.mpr ⟨hp.assigns, ?_⟩
    obtain ⟨he,hy⟩ := World.sees_sup.mp hp
    exact h.see_output (World.assigns_prod.mp hp.assigns).1 (World.sees_right_q852.mp hy).2
      ((World.sees_comap hf).mp he).2
  have hb : (inputs g n B).right X ≤ D ⊔ Q' ⊔ (inputs g n A).left Y := by
    refine Read.le_iff.mpr fun W p hp => World.sees_right_q852.mpr ⟨hp.assigns, ?_⟩
    obtain ⟨he,hx⟩ := World.sees_sup.mp hp
    exact h.see_recovery (World.assigns_prod.mp hp.assigns).2 (World.sees_left_q852.mp hx).2
      ((World.sees_comap hf).mp (World.sees_sup.mp he).1).2
  apply le_of_add_le_add_right
  refine (Read.cost_decouple' hp _ hb).trans ((hd.bound Q').trans ?_)
  rw [bot_sup_eq, show Q'.cost = _ from Read.cost_right ..]
  rw [inputs_cost, inputs_cost]
  exact add_le_add le_rfl (Finset.sum_le_sum fun _ _ => h.match_cap _)

end Twin
end OAI.NumberTheory.Beal.Segre
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Thermal
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.Feeds.zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.Width.Family.packet_angle _root_.OAI.NumberTheory.Beal.Width.widen_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile ScaledModel Degree Filter Real

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (g : Angle) (n : ℕ) (D E : Band) {t : ℝ}
variable (F : Type) [Field F] [Finite F]

attribute [local instance] OAI.NumberTheory.Beal.Segre.instFiniteModp
/-- Under the energy bound it suffices to pull the mask back
from the stage rings modulo p. -/
private lemma window_le (ht : 0 ≤ t) (hl : low (v := v) (κ := κ) (t := t) D) :
    window Z g D t ≤
      (Probe.mask g.wide 0 (up t)).pull 0 (fun _ => (modp v.resPrime).toAddMonoidHom) := by
  rw [window, view, up_zero, Probe.mask, Probe.pull_focus _ _ _ g.wide_le]
  refine Probe.focus_mono g.wide_le ?_
  change Z.win g.wide .id 0 (D.up 0 t) ≤ _
  rw [← view_full]
  refine Probe.le_iff.mpr fun W x hx => ?_
  obtain ⟨h₀,h₁⟩ := World.has_pull.mp hx
  obtain ⟨ht₀,ha₀⟩ := World.has_tap.mp h₀
  obtain ⟨ht₁,ha₁⟩ := World.has_tap.mp h₁
  let f (j : Z.ι) := Function.invFun (modp (R := Z.R j) v.resPrime)
  have hy := World.has_tap.mpr ⟨ht₁.map f, ha₁.map f⟩
  have hw := (D.window_up 0 t).toRadial
  refine has_view_congr hw Z.val_p hl (hy.mono (view_le_tap hw ?_)) ht₀ (up_zero.symm ▸ ha₀) ?_
  · intro r _
    by_cases hr : r ∈ D
    · rw [D.up_of_mem _ _ hr, max_eq_right ht]
    · rw [D.up_of_notMem _ _ hr]; exact ht
  · refine .of_forall fun j ω => modp_eq_zero.mp ?_
    rw [map_sub]
    exact sub_eq_zero.mpr (Function.invFun_eq (Set.mem_range_self _)).symm

private lemma descend (ht : 0 ≤ t) (hl : low (v := v) (κ := κ) (t := t) D)
    (label : ∀ j, F → Z.R j)
    (hlabel : ∀ᶠ j in Z.U, ∃ φ : F →+* Modp v.resPrime (Z.R j),
      ∀ x, modp v.resPrime (label j x) = φ x)
    (W : World Z.series) (y : Vector W n (fun _ => F)) (k : ℕ)
    (hy : W.Assigns (envs g n (fun _ => F)) y)
    (h : W.Has (Probe.mask g.wide 0 (up t) : Probe Z.series g.all (fun _ => F))
      (prodCoeff W y k)) :
    W.Has (window Z g D t) (prodCoeff W (labelAll W label y) k) := by
  refine World.Has.mono ?_ (window_le Z g D ht hl)
  refine World.has_pull.mpr ⟨World.has_tap.mpr ?_, ?_⟩
  · let f (j : Z.ι) (x : Bool × Fin n → F) := coeff (label j ∘ x) k
    exact ⟨hy.typed (f := f) (.of_forall fun _ => typed _), hy.zero.map f⟩
  · let f (j : Z.ι) : F →+ Modp v.resPrime (Z.R j) :=
      Classical.epsilon fun f =>
        ∀ x : Bool × Fin n → F,
          f (coeff x k) = modp v.resPrime (coeff (label j ∘ x) k)
    refine (h.mask_map g.wide_le f).congr ?_
    filter_upwards [hlabel] with j hj
    obtain ⟨φ,hφ⟩ := hj
    have he : ∃ a : F →+ Modp v.resPrime (Z.R j),
        ∀ x : Bool × Fin n → F,
          a (coeff x k) = modp v.resPrime (coeff (label j ∘ x) k) := by
      refine ⟨φ.toAddMonoidHom, fun x => ?_⟩
      change φ _ = _
      simp only [map_coeff, Function.comp_apply, hφ]
    exact funext fun ω => Classical.epsilon_spec he (y j ω)

private lemma match_cap (ht : 0 ≤ t) (hlen : E.len = log (Nat.card F)) (I : Sector) :
    (Z.win I .id 0 (E.up 0 t)).defect (Probe.tap 0) =
      (Probe.tap (up t) : Probe Z.series I (fun _ => F)).defect (Probe.tap 0) := by
  rw [Probe.defect_of_ge (tap_le_win_zero (E.window_up ..).toRadial),
    Probe.defect_of_ge (Probe.tap_mono (by simpa using fun _ _ => ht)),
    Probe.len_tap_zero, Probe.len_tap_zero, sub_zero, sub_zero, Probe.len_tap, Asymptotic.mk_const,
    ← Probe.cap_zero, ← up_zero, win_cap_up, max_eq_right ht, sub_zero, hlen,
    Sector.dot_up, mul_right_comm]

private lemma transfer [CharP F v.resPrime.val] (ht : 0 ≤ t)
    (hl : low (v := v) (κ := κ) (t := t) D)
    (hc : Covers (Nat.card F) E) (hlen : E.len = log (Nat.card F))
    (he : ∀ b : Bool, EnergyLe (g.side b) (g.side (!b)) g.wide
      (E.up 0 (3*t)) (fun _ => 0) (D.up 0 t)) :
    (outputs g n (window Z g D t)).cost ≤
      (outputs g n (wide Z g F t)).cost := by
  have hq : ∃ n : ℕ, 0 < n ∧ Nat.card F = v.resPrime.val ^ n := by
    let := Fintype.ofFinite F
    obtain ⟨n,-,hn⟩ := FiniteField.card F v.resPrime.val
    rw [Nat.card_eq_fintype_card]
    exact ⟨n,n.pos,hn⟩
  choose l hla hlb using fun i => labels (Z.lab i) F
  refine Twin.compare (A := fun _ => Z.win _ .id 0 (E.up 0 (3*t)))
    (B := fun _ => Probe.tap (up (3*t))) (label := fun j x => Z.red j (l j.1 x))
    ⟨fun _ => (match_cap Z E F (by positivity) hlen _).le,?_,?_,?_⟩
  · intro W b y hy h
    exact World.has_tap.mpr
      ⟨hy.typed, at_of_win E.isBand hq hc l (.of_forall hla) h⟩
  · intro W b x y hx hy
    refine has_view_mul (c := ⟨_,_,g.wide_le⟩) (E.window_up ..).toRadial (.const _)
      (D.window_up ..).toRadial (g.side_le b) (g.side_le _) (he b) hx ?_
    rw [win_const, up_zero]; exact hy
  · exact fun W y k => descend Z g n D F ht hl _
      (Z.eventually_iff.mpr (.of_forall hlb)) W y k

omit [Z.WindowLaws] in
private lemma loss (ht : 0 ≤ t) :
    (outputs g n (wide Z g F t)).cost ≤ (taps Z.series g n F t).cost +
      Asymptotic.const Z.U (2*n*(g.η*g.ω * t * log (Nat.card F))) := by
  have hq : 0 ≤ log (Nat.card F) := log_nonneg (by exact_mod_cast Finite.one_lt_card.le)
  let P := wide Z g F t
  let Q : Probe Z.series g.all (fun _ => F) := Probe.mask g.mid 0 (up t)
  have hle : Q ≤ P := by
    unfold Q P wide Probe.mask
    rw [← Probe.focus_focus _ _ g.mid_le_wide g.wide_le]
    exact Probe.focus_mono g.wide_le
      (Probe.mask_le_tap g.mid_le_wide (by simpa using fun _ _ => ht))
  have len (I : Sector) (hI : I ≤ g.all) :
      (Probe.mask I 0 (up t) : Probe Z.series g.all (fun _ => F)).len =
        Asymptotic.const Z.U (I.mass * t * log (Nat.card F)) := by
    rw [← Probe.cap_zero, Probe.mask, Probe.cap_focus _ _ hI, Probe.cap_zero,
      Probe.len_tap, Asymptotic.mk_const, Sector.dot_up]
  have hd : P.defect Q ≤ Asymptotic.const Z.U (g.η*g.ω * t * log (Nat.card F)) := by
    rw [Probe.defect_of_ge hle]
    unfold P Q wide
    rw [len _ g.wide_le, len _ g.mid_le, g.mass_mid, ← map_sub, Asymptotic.const_le,
      ← sub_mul, ← sub_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [g.mass_wide_le]) ht) hq
  refine (outputs_cost_le P Q).trans (add_le_add le_rfl ?_)
  refine (nsmul_le_nsmul_left (P.defect_nonneg Q) (Nat.sub_le _ _)).trans ?_
  refine (nsmul_le_nsmul_right hd _).trans ?_
  rw [← map_nsmul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]

lemma thermal [Bose] [SegreTheory] [CharP F v.resPrime.val]
    (hk : 0 < κ) (ht : 0 ≤ t) :
    Asymptotic.const Z.U (t * g.ω * log (Nat.card F) *
        (2*n * (1 - 10*g.η) - √(2*(n:ℝ)))) ≤
      (taps Z.series g n F t).cost := by
  have hq : (2:ℝ) ≤ Nat.card F := by exact_mod_cast (Nat.succ_le_of_lt Finite.one_lt_card)
  have hp : 0 < κ * log v.resPrime.val :=
    mul_pos hk (log_pos (by exact_mod_cast v.resPrime.prop.one_lt))
  obtain ⟨D,E,hc,hlen,hD,hl,he⟩ := periods g hq hp ht
  have h := ((compare Z g n D t ht).trans
    (transfer Z g n D E F ht hl hc hlen he)).trans (loss Z g n F ht)
  refine le_of_add_le_add_right (le_trans ?_ h)
  rw [← map_add, Asymptotic.const_le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD ht) g.omega_pos.le)
    (mainTerm_nonneg n))
  have hlog : 0 ≤ log (Nat.card F) := log_nonneg (one_le_two.trans hq)
  have hpos : 0 ≤ (6*n + 6*√(2*(n:ℝ))) * g.η * (t * g.ω * log (Nat.card F)) := by
    have := g.pos
    have := g.omega_pos
    positivity
  unfold mainTerm
  linear_combination hpos

end OAI.NumberTheory.Beal.Segre
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Arith_Place_Below
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sets of places above finite primes
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]
variable {L : Type*} [Field L] [NumberField L]

variable {K}

variable (K) in
lemma pPlaces_nonempty (p : ℕ) [Fact p.Prime] : (pPlaces K p).Nonempty := by
  let v : PPlace K p := Classical.ofNonempty
  exact ⟨v.1, mem_pPlaces.mpr v.2⟩

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Degree WindowPrice Filter Real

variable (K : Type) [Field K] [NumberField K]

section
variable (F : Type) [Field F] [Finite F]

private lemma encode (p : ℕ) [Fact p.Prime] [CharP F p] :
    ∃ (n : ℕ) (e : F →+ (Fin n → ModO K p)), Function.Injective e := by
  have : Nontrivial (ModO K p) := by
    rw [← Finite.one_lt_card_iff_nontrivial, ModO.card]
    exact one_lt_pow₀ (Fact.out (p := p.Prime)).one_lt Module.finrank_pos.ne'
  let i : ZMod p →+* ModO K p := ZMod.castHom (ringChar.dvd (ModO.cast_self _)) _
  let := (ZMod.castHom (dvd_refl p) F).toAlgebra
  let b := Module.finBasis (ZMod p) F
  exact ⟨_, AddMonoidHom.pi (fun j => i.toAddMonoidHom.comp (b.coord j).toAddMonoidHom),
    fun _ _ h => b.equivFun.injective (funext fun j => i.injective (congrFun h j))⟩

private lemma mask_test (p : ℕ) [Fact p.Prime] [CharP F p]
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (c : Cut) (f : X → F) (hf : A.Typed c.I f) (t : ℝ) :
    ∃ τ : Test K A, τ.Taps ∧
      ∀ (v : FinPlace K) (κ : ℝ) (Z : ScaledModel v κ), τ.read Z =
        (Probe.mask (I := c.I) c.J 0 (up t)).read (fun _ => f) := by
  obtain ⟨n,e,he⟩ := encode K F p
  choose lift hl using (modO_surjective (K := K) (n := p))
  let g (i : Fin n) (a : F) := lift (e a i)
  let τ (i) : Tap K A := ⟨c, g i ∘ f, hf.post _, p⟩
  refine ⟨∑ i, Test.tap (τ i) t, ?_, ?_⟩
  · exact (Test.all_sum ..).mpr fun _ _ => Test.all_tap _ _ _
  intro v κ Z
  rw [Test.read_sum]
  have hread (i) : (Test.tap (τ i) t).read Z =
      (Probe.mask (I := c.I) c.J 0 (up t)).read (fun _ x => e (f x) i) := by
    rw [Test.read_tap, Tap.read]
    dsimp only [τ]
    rw [Read.tapMod_ne_zero]
    simp only [Function.comp_apply, g, hl]
  simp_rw [hread]
  refine Read.ext fun W x hx => ?_
  have hg (i) : ∀ᶠ _ : Z.ι in Z.U, A.Typed c.I (fun y => e (f y) i) :=
    .of_forall fun _ => hf.post (fun z => e z i)
  rw [World.sees_finset_sup_q852, World.sees_read (.of_forall fun _ => hf)]
  simp only [World.sees_read (hg _), hx, true_and, Finset.mem_univ, forall_true_left]
  refine (World.has_mask_pi c.le (fun j ω => e (f (x j ω)))).symm.trans ?_
  exact ⟨World.has_mask_of_injective c.le (fun _ => e) (.of_forall fun _ => he),
    fun h => h.mask_map c.le _⟩

private lemma standard {ι : Type} {u : Ultrafilter ι} (L : Series u)
    (g : Angle) (n : ℕ) (t : ℝ) :
    Asymptotic.const u (Asymptotic.st (taps L g n F t).cost) = (taps L g n F t).cost := by
  let P : Probe L g.all (fun _ => F) := Probe.mask g.mid 0 (up t)
  have h : (taps L g n F t).UB
      (Finset.univ.sup (fun _ : Fin (2*n-1) => ⊥))
      (∑ _ : Fin (2*n-1), P.defect (Probe.tap 0)) :=
    Read.ub_finset_sup (d := (Finset.univ : Finset (Fin (2*n-1))))
      fun k _ => Probe.read_ub_bot (typed_output k) P
  have hc := h.cost
  unfold P Probe.mask at hc
  rw [Finset.sup_bot, Read.cost_bot, zero_add,
    ← Probe.focus_tap 0 g.mid_le, Probe.defect_focus _ _ _ g.mid_le,
    Probe.defect_tap, Asymptotic.mk_const, ← map_sum] at hc
  exact Asymptotic.const_st_of_nonneg (Read.cost_nonneg _) hc

private lemma test (p : ℕ) [Fact p.Prime] [CharP F p]
    (g : Angle) (n : ℕ) (t : ℝ) :
    ∃ τ : Test K (env g n F), τ.Taps ∧
      ∀ {v : FinPlace K} {κ : ℝ} (Z : ScaledModel v κ),
        Asymptotic.const Z.U (Z.testPrice.cost τ) = (taps Z.series g n F t).cost := by
  choose τ ht hr using fun k : Fin (2*n-1) =>
    mask_test K F p ⟨_,_,g.mid_le⟩ (fun x => coeff x k)
      (typed (n := n) _) t
  refine ⟨∑ k, τ k, (Test.all_sum ..).mpr (fun k _ => ht k), ?_⟩
  intro v κ Z
  unfold ScaledModel.testPrice
  dsimp only
  rw [Test.read_sum]
  simp_rw [hr]
  exact standard ..

end

variable {K}

/-- Finite-field Segre saturation for any lab whose bill agrees with
the system's cold bill on pure tap tests. -/
theorem saturated [Profiles] [Bose] [SegreTheory] (P : WindowPrice.System K)
    {v : FinPlace K} {κ : ℝ} (Z : ScaledModel v κ)
    (h : Z.testPrice.SameTaps P.C) : Saturated Z.series := by
  intro g n F _ _ t ht
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  obtain ⟨w,hw⟩ := pPlaces_nonempty K (ringChar F)
  obtain ⟨τ,hτ,hr⟩ := test K F (ringChar F) g n t
  have : CharP F w.resPrime.val := (mem_pPlaces.mp hw).symm ▸ inferInstanceAs (CharP F (ringChar F))
  rw [← hr Z, Asymptotic.const_le, h hτ, ← P.taps w one_pos hτ]
  refine (P.W_transfer w one_pos).le (.const _) (.cost τ) fun L => ?_
  rw [← Asymptotic.const_le (u := L.U), hr]
  exact thermal L g n F one_pos ht

end OAI.NumberTheory.Beal.Segre
end
end

section
-- module Solutions.OAIQ852BL.Beal_Calibration_Calibrate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration

theorem calibrate_q852_oai {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Cone.Costs] [Bose] [Profiles] [JetAPI K]
    (s : Spectral.Input K) (P : WindowPrice.System K) : Calibrated s P.C := by
  have : Degree.SegreTheory := Degree.segreTheory
  exact Tree.calibrate s P.C
    (Width.of_saturated_q852 P (fun Z h => Segre.saturated P Z h))
    (sweepUpper K P) (movesAPI s) (polar_q852 s P) (taper_q852 P s)

end OAI.NumberTheory.Beal.Calibration
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Calibration.calibrate_q852_oai := @OAI.NumberTheory.Beal.Calibration.calibrate_q852_oai
