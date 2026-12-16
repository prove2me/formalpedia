-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.CanRawSeed.toCanSeed_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:21:18.668435+00:00
-- url     : https://prove2.me/submissions/535968fb-9ddb-4f18-bcb7-b8fe2fb5415b

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.EReal.Lemmas
import Definitions.hex_bf.hex_90.Def_OAIQ846ER038
import Theorems.hex_4a.hex_9b.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_SeedBank_ec57982_10032_1_3445_q846
import Theorems.hex_49.hex_6a.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_SeedBank_exists_split_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Scale
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instDecidableLow _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFinite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regular scales

Data and asymptotic parameter in the finite comparison, following Definition a:regular
with some harmless adjustments:

* Use integer powers rather than repeatedly handling floors and real powers. Our `J`
  is large (`≥100000`), fixed. `b` is the *integer* quantity corresponding to `m^ξ` (not
  the variable for log-period in Theorem a:oneinterval). We take `m=b^J`, `X=m^2 b^100`.
  Thus we are tuning the exponents to `δ=25/(J+50)` and `ξ=1/J` rather than `ξ=δ/1000`.
  There is still plenty of slack: e.g. `m^(2+60ξ) / X = b^(-40)`.
* Drop some unused regularity conditions on the bands (such as lower bounds on lengths
  of gaps). Allow the intervals making up bands to touch. Fix the buffer and interval
  count exponents to 100.
* Use a filter for the asymptotics rather than passing everywhere to sequences.

This file also defines `BandExcess` for arbitrary prime weights; for the weights from
an inverse Frobenius, see `Scale.Excess`.
-/

section
noncomputable section

open Filter Real Set

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace Scale

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

lemma m_ge : 2 ≤ s.m := s.b_ge.trans s.b_le_m

lemma m_pos : 0 < s.m := s.b_pos.trans_le s.b_le_m

lemma tendsto_b : Tendsto b (large q P) atTop := tendsto_comap

lemma tendsto_m : Tendsto m (large q P) atTop :=
  tendsto_atTop_mono b_le_m tendsto_b

end Scale

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_DigitIndex
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_l _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_toCoreTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Digit index and precision

Scales use the integer parameter `b` in place of `m^ξ`, so no rounding
is needed for `N`. Precision and test depth as in a:digitprecision.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes

variable {q : ℕ} {sa : ScaleParams}

lemma Primes.Scale.N_le (s : Scale q sa) : (s.N : ℝ) ≤ (s.m : ℝ) ^ 3 := by
  rw [Scale.N, Nat.cast_mul, Nat.cast_pow, pow_succ' _ 2]
  gcongr
  exact s.b_le_m

namespace Digit

variable {s : Scale q sa}

variable (d : Digit s)

lemma r_low (h : d.low) : d.r = (s.m : ℝ) ^ 5 :=
  ite_eq_left h

lemma r_high (h : ¬ d.low) : d.r = s.N - (d.j : ℝ) + Real.log s.m :=
  ite_eq_right h

lemma r_lower : 1 + Real.log s.m ≤ d.r := by
  by_cases h : d.low
  · rw [d.r_low h]
    have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
    calc
      _ ≤ (s.m : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm)]
      _ ≤ _ := le_self_pow₀ hm (by decide)
  · rw [d.r_high h]
    exact add_le_add_left
      (le_sub_iff_add_le.mpr (by rw [add_comm]; exact_mod_cast d.lt))
      _

lemma r_upper : d.r ≤ (s.m : ℝ) ^ 5 := by
  by_cases h : d.low
  · exact (d.r_low h).le
  rw [d.r_high h]
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  calc
    _ ≤ (s.N : ℝ) := by
      have : (s.m : ℝ) ≤ d.j := by exact_mod_cast d.ge
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm)]
    _ ≤ (s.m : ℝ) ^ 3 := s.N_le
    _ ≤ _ := pow_le_pow_right₀ hm (by decide)

lemma one_le_r : 1 ≤ d.r := by
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  exact (le_add_of_nonneg_right (Real.log_nonneg hm)).trans d.r_lower

lemma r_pos : 0 < d.r := zero_lt_one.trans_le d.one_le_r

lemma R_upper : d.R ≤ (s.m : ℝ) ^ 100 := by
  rw [R, show (100 : ℕ) = 5 * 20 from rfl, pow_mul]
  exact pow_le_pow_left₀ d.r_pos.le d.r_upper _

lemma one_le_R : 1 ≤ d.R := one_le_pow₀ d.one_le_r

lemma R_pos : 0 < d.R := zero_lt_one.trans_le d.one_le_R

lemma one_le_log_R : 1 ≤ Real.log d.R := by
  -- `r ≥ 3/2`; already `r^3 > e`.
  have hm : (2 : ℝ) ≤ s.m := by exact_mod_cast s.m_ge
  have hlo := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hr : (3 : ℝ) / 2 ≤ d.r := by
    linarith [Real.log_le_log (by norm_num) hm, d.r_lower]
  have hr' := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3/2 by norm_num)
  rw [R, Real.log_pow]
  norm_num
  linarith [Real.log_le_log (by norm_num) hr]

end Digit
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.loweredDual_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideFacet_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_b _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_dual _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing.adjust_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Piecewise affine functions

`PL` functions on the momentum plane are by definition built from affine pairs by finite
lattice operations. Here we develop the basic pointwise vector lattice API on `PL`.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Pair
variable (p q : Pair) (r : ℝ)

lemma homog (h : p.b = 0) : p.pl.Homog := by
  intro a _ P
  simp [apply_def, h, real_inner_smul_right]

end Pair

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_PL_Cvx
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Convex decomposition and recession

Every PL function is a difference of convex PL functions (finite maxima of affine
pairs), hence also a finite minimum of convex PL functions. A positively homogeneous
`f` admits such decompositions with all functions positively homogeneous; to see this we
define recession (`f` at infinity) by replacing each pair by its linear part.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace PL
variable {ι : Type*} {f g : PL} {a : ℝ}

/-! ### Recession -/

open Filter Topology

lemma recession_inf' {s : Finset ι} (hs : s.Nonempty) (f : ι → PL) :
    (s.inf' hs f).recession = s.inf' hs (fun i => (f i).recession) :=
  map_finset_inf' recessionLat hs f

lemma homog_recession (f : PL) : f.recession.Homog := by
  induction f using PL.induction with
  | pair p => rw [recession_pair]; exact Pair.homog _ rfl
  | sup _ _ h k => rw [recession_sup]; exact h.sup k
  | inf _ _ h k => rw [recession_inf]; exact h.inf k

lemma Cvx.recession (hf : f.Cvx) : f.recession.Cvx := by
  induction hf using Cvx.induction with
  | pair p => rw [recession_pair]; exact Pair.cvx _
  | sup _ _ _ _ h k => rw [recession_sup]; exact h.sup k

lemma Homog.exists_inf'_cvx (hf : f.Homog) :
    ∃ (s : Finset PL) (hs : s.Nonempty), (∀ g ∈ s, Cvx g ∧ Homog g) ∧ f = s.inf' hs id := by
  classical
  obtain ⟨s,hs,h,rfl⟩ := f.exists_inf'_cvx
  refine ⟨s.image recession, hs.image _, ?_, ?_⟩
  · intro _ hg
    obtain ⟨g,hg',rfl⟩ := Finset.mem_image.mp hg
    exact ⟨(h _ hg').recession, g.homog_recession⟩
  · rw [← hf.recession_eq, recession_inf', Finset.inf'_image]
    rfl

end PL
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Base
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Centered polytopes

Instance and API patterns after Mathlib (notably Analysis/Convex/Body.lean,
Paul A. Reichert 2022, Apache 2.0).

A `Cell` is a plane polytope containing 0; ordered by inclusion.
`Cell.hull s` always includes zero; `Cell.vertices` is a canonical generating
set (all extreme points, not necessarily including zero).

Addition is Minkowski sum, supremum is convex hull of union,
and scalar multiplication (all real scalars) is scaling from 0.
Intersection will be provided separately.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise NNReal Classical

namespace Cell

variable (K L : Cell)

/-! ### Vertices -/

/-! ### Radius -/

/-! ### Supremum and bottom -/

/-! ### Cells generated by finite sets -/

lemma hull_le {s : Finset Plane} {K : Cell} : hull s ≤ K ↔ ∀ x ∈ s, x ∈ K :=
  ⟨fun h _ hx => h (mem_hull hx),
   fun h => convexHull_min (Set.insert_subset K.zero_mem fun _ => h _) K.convex⟩

@[simp] lemma hull_vertices : hull K.vertices = K :=
  le_antisymm (hull_le.mpr fun _ hx => K.vertices_subset hx)
    ((K.vertices_subset_iff (hull _).convex).mp (fun _ hx => mem_hull hx))

@[simp] lemma seg_le {x : Plane} {K : Cell} : seg x ≤ K ↔ x ∈ K := by
  show hull {x} ≤ K ↔ x ∈ K
  rw [hull_le]; simp

@[simp] lemma seg_zero : seg 0 = 0 := le_antisymm (by simp) (Cell.zero_le _)

/-! ### Minkowski sum and dilation -/

end Cell

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Decompose
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Support representations

Every nonnegative positively homogeneous PL function is
* the support of a cell, if convex (`PL.Cvx`, i.e., represented as a finite
  maximum of affine functions);
* in general, a finite minimum of supports;
* convertible into a support by adding a support (DC).

The DC correction can be taken in common for a finite family.
This is the step needed for common Minkowski addition in the finite-read costs proof.
-/

section
noncomputable section
open scoped Classical RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace PL

variable {f : PL}

/-- Every finite-read profile has a list representation. -/
lemma Homog.exists_cell_inf' (hf : f.Homog) (hn : 0 ≤ f) :
    ∃ (s : Finset Cell) (hs : s.Nonempty), f = s.inf' hs Cell.support := by
  obtain ⟨s, hs, h, rfl⟩ := hf.exists_inf'_cvx
  have each (g) (hg : g ∈ s) : ∃ K : Cell, K.support = g :=
    (h g hg).1.exists_cell (h g hg).2 (hn.trans (Finset.inf'_le id hg))
  choose! K hK using each
  refine ⟨s.image K, hs.image _, ?_⟩
  rw [Finset.inf'_image]
  exact (Finset.inf'_congr hs rfl hK).symm

end PL

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Mask
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The profile of a mask

A finite family of cells represents the minimum of their supports. A family
of finite site sets can also be used: each gives a cell by taking convex hull
with the origin.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Profile

@[simp] theorem span_vertices (K : Cell) : span K.vertices = K.profile := by simp [span]

variable {ι : Type} [Finite ι] [Nonempty ι] (s : ι → Finset Plane)

theorem le_mask {g : Profile} : g ≤ mask s ↔ ∀ i, g ≤ span (s i) := by
  let := Fintype.ofFinite ι
  simp [mask, Finset.le_inf'_iff]

end Profile

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Representation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Representing profiles by masks

Every profile (nonnegative homogeneous PL function) has a finite mask
representation as in the definition of a finite read. Rather than the
cone-wise Lipschitz argument we use the convex decomposition theory in
`Pressure.PL`, as our definition of PL directly generates by lattice
operations from affine functions.

We also give calculus with the profile mass and mask constructions.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Profile

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise

/-- Every profile can be implemented by a finite, nonempty mask family. -/
theorem exists_mask (f : Profile) :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (s : ι → Finset Plane), mask s = f := by
  obtain ⟨t, ht, eq⟩ := f.homog.exists_cell_inf' f.nonneg
  have : Nonempty t := ht.coe_sort
  refine ⟨t, inferInstance, inferInstance, fun K => K.1.vertices, eq_of_forall_le_iff ?_⟩
  intro g
  rw [le_mask]
  simp_rw [span_vertices]
  change (∀ K : t, g.toPL ≤ K.1.support) ↔ g.toPL ≤ f.toPL
  rw [eq]
  simp

end OAI.NumberTheory.ExtendedRiemannHypothesis.Profile
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Birth_Square
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Amalgamation of births

The pushout of two extensions has label space the pullback of the
label spaces. Such squares paste, are unique up to isomorphism (hence
determine the price), and exist subject to surjectivity. This proves

* `Nominal.of_exists`: any presentation of the contextual extension
  suffices to check the estimate
* `Born.trans`: composition adds errors
* `Born.push`: stability under extension.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

open OAI.NumberTheory.Transcendence.Tensor Function

variable {S T U V : State} {b c ε δ : ℝ}

namespace Square

variable {f : Hom S T} {g : Hom S U} {h : Hom T V} {i : Hom U V}
variable {T' V' : State}

theorem id (f : Hom S T) : Square f (.id S) (.id T) f where
  comm _ := rfl
  pair x _ h := ⟨x, rfl, h⟩
  rel := fun ht _ => ht

end Square

variable {f : Hom S T}

theorem Nominal.interval (h : Nominal f b ε) {K : Type} [Field K] (p : ColdPrice K) :
    p.center T.view - p.center S.view ∈ Set.Icc b (b + ε) :=
  h (.id f) p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Birth_Read
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preservation of read costs

The birth-error condition applies also in the context of a finite read.
Indeed the space of labels with additive shares of an old signal in a
new state is a pullback (all consistent pairs). Thus reading forms
a square.

Subtracting estimates on price increments, we see the read cost
changes at most by the birth error.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

open OAI.NumberTheory.Transcendence.Tensor

variable {S T : State} {ι G K : Type} [Finite ι] [Nonempty ι]
variable [AddCommGroup G] [Finite G] [Field K]

variable (x : S.E → G) (s : ι → Finset Plane)

theorem Square.read (f : Hom S T) :
    Square f (readHom x s) (readHom _ _) (f.read x s) where
  comm _ := rfl
  pair t a h := ⟨⟨t, a.part, a.sum_part.trans (congrArg x h.symm)⟩,
    rfl, Shares.ext h rfl⟩
  rel ht hu :=
    ⟨⟨ht.1, hu.1.2⟩, fun he => Shares.ext (ht.2 he) (hu.1.2.1 he)⟩

variable {x s}

/-- Error in a finite mask cost. -/
theorem Born.mask {f : Hom S T} {ε : ℝ} (h : Born f ε)
    (p : ColdPrice K) (x : S.E → G) (s : ι → Finset Plane) :
    |p.maskCost T.view (x ∘ f) s - p.maskCost S.view x s| ≤ ε := by
  obtain ⟨b, hb⟩ := h.nominal
  obtain ⟨hl, hu⟩ := hb.interval p
  have h' : p.center (T.view.read (x ∘ f) s) - p.center (S.view.read x s)
      ∈ Set.Icc b (b + ε) :=
    hb (Square.read ..) p
  obtain ⟨hl', hu'⟩ := h'
  unfold Price.maskCost
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Reading an old signal has almost the same cost. -/
theorem Born.read [FiniteRead] {f : Hom S T} {ε : ℝ} (h : Born f ε)
    (p : ColdPrice K) (x : S.E → G) (q : Profile) :
    |p.readCost T.view (x ∘ f) q - p.readCost S.view x q| ≤ ε := by
  obtain ⟨_, _, _, s, rfl⟩ := q.exists_mask
  rw [p.readCost_mask, p.readCost_mask]
  exact h.mask p x s

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Saturation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Saturation through births

Preservation of standalone saturation along extensions; used for
seed localization and further upgrades.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Saturation

open Birth NumberField Primes

variable [FiniteRead] {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
variable {J : ColdPrice (ZMod Q.q)} {C C' n : ℕ}
variable {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s} {F : Profile}

/-- Standalone saturation pays at most the birth error along an extension. -/
theorem pull {S T : State} {f : Hom S T} {ε : ℝ} {o : Fin n → S.E → 𝓞 K}
    (hf : Born f ε) (h : Saturation Q J C d F S.view o)
    (he : ε + n * (C / d.R) ≤ n * (C' / d.R)) :
    Saturation Q J C' d F T.view (fun i ↦ o i ∘ f) := by
  let x (e : S.E) (i : Fin n) := Q.res (o i e)
  change _ ≤ J.readCost S.view x _ at h
  change _ ≤ J.readCost T.view (x ∘ f) _
  linarith only [h, he, (abs_le.mp (hf.read J x (F.scale d.τ))).1]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Saturation
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem pow_rules (b : Bool) (x : ℝ) (n : ℕ) :
    (0 ≤ x → 0 ≤ x ^ n) ∧ (0 < x → 0 < x ^ n) ∧
    L b (x ^ n) = (n : ℝ) * L b x ∧
    ((n : ℝ) ≤ 0 → x ^ n = 1) ∧
    (0 ≤ x → x ≤ 0 → 0 < (n : ℝ) → x ^ n = 0) := by
  refine ⟨fun h => pow_nonneg h _, fun h => pow_pos h _, ?_, ?_, ?_⟩
  · rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]
  · simp +contextual
  · intro h k l
    rw [le_antisymm k h, zero_pow (Nat.cast_pos.mp l).ne']

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem wideHead (x : ℝ) (h : Wide b t n x) : t < x := by
  cases n <;> unfold Wide at h
  · exact h
  · exact h.1

theorem wideTail (x : ℝ) (h : Wide b t (n + 1) x) : Wide b t n (Rules.L b x) := by
  rw [Wide] at h
  exact h.2

theorem costSpecs (t : ℝ) (n : ℕ) (x : ℝ) (h : costOf n x ≤ t) :
    RealTerm.scale n x ≤ t ∧ RealTerm.scale n (RealTerm.neg x) ≤ t := by
  refine ⟨(le_abs_self _).trans h, ?_⟩
  rw [RealTerm.scale, RealTerm.neg, mul_neg]
  exact (neg_le_abs _).trans h

theorem envelopeLeft (t x y : ℝ) (h : envelope x y ≤ t) : x ≤ t :=
  (le_max_left x y).trans h
theorem envelopeRight (t x y : ℝ) (h : envelope x y ≤ t) : y ≤ t :=
  (le_max_right x y).trans h

theorem natNLe (a b : ℕ) (h : ¬a ≤ b) : (b : ℝ) < a ∧ RealTerm.add b 1 ≤ a :=
  natLt b a (lt_of_not_ge h)

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
section
namespace RealTerm

theorem reflex (a : ℝ) : a ≤ a := le_refl _

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search backend for `scl`

Input: guarded linear equalities and inequalities among real
quantities. Guards are also linear inequalities on those quantities.
Goal: derive a contradiction. We also add rules dynamically based on
the meaning of quantities (e.g., one is the log of another).

Algorithm overview:

* DPLL-style search, with a heuristic preference for saturating
  (finding consequences *without* case-splitting).
  The procedure is incomplete; it may not find the right cuts or
  may run out of resources.
* All the actual logical steps build (lazy) proofs. At a node, we want
  to prove False assuming all current branch literals. A new assumption
  may already give a conflict; there are also other possibilities, e.g.,
  no immediate effect, or triggering a wave of new inferences.
* `State.lp`: linear relaxation. We push unconditional facts (within
  the current branch) into the simplex engine; not the guarded clauses.
  We can check feasibility and get conflict proofs or a satisfying model
  (rational assignment). In particular this suffices for all the linear
  reasoning when there's no other structure.
* `infer`: exploit a rule for a new linear fact, forward when the guards
  are known, or backward when we can prove the negation of the conclusion
  and all guards but one. This uses an oracle (`prove?`: lookup, bounds,
  optionally LP entailment). Assertions to LP are implied by our problem
  and branch literals — *not* necessarily LP consequences of previous
  assertions.
* `State.known` / bounds: knowledge that should also hold in every model
  of the linear relaxation. We try to keep many guards resolved there
  because it's easier on the search. Much cheaper than making an LP query
  per guard, and more useful than just waiting for the model to suggest
  a cut on that guard. Interval propagation (`Bounds` below) is a
  workhorse.
* `Aliases`: direct equalities, also deriving equalities between
  logarithms by congruence.
* `lift`: when asserting a simple inequality, add a rule to lift it
  to logs (on the positive side). New assertions may in turn be lifted.
  E.g., an inequality on products of positives turns into an inequality
  on sums of logs; simplifying and lifting again might turn it into an
  inequality between logs-of-logs.
* `level`:
  1. Saturation loop (`State.step`) on interval bounds and deterministic
     rule propagation (watches for variables whose intervals/signs have
     changed). This doesn't call LP, so is fast and often incomplete.
  2. LP feasibility check. Try more deterministic inference (`eager`
     plugin and low-priority rules).
  3. The current model looks good so far. Find violated rules
     (`RuleViolated`) and run plugin producing suggested cuts by
     additional rules. Attempt deterministic propagation (`infer`)
     using LP queries as well, on a few high-priority cuts. Any new
     fact from such a propagation will cut off the model.
  4. Still stuck? Propose a case split on an unproved guard.
* `solve`: split and recurse if necessary. Conflict proofs come back
  with dependency information. If a branch wasn't used, we can prune.

Search parameters such as priorities and budget charges are heuristics
tuned to inequality problems from the project. Rank field on facts/rules:

* 0: primary; important also to lift. Through 3: used for cut generation,
  e.g., consider cancellations after lifting.
* 10: less useful for cuts; watch heuristic puts less emphasis on
  backward propagation.
* ≥100: don't watch.
* 200: flag to try after saturation (stored in `State.weak`).

The guardrails against excessive resource use are also heuristics.
-/

/-!
# Interval propagation

A fast but incomplete consequence procedure for the linear part.
We have hundreds of terms, and would like to know not just a feasible
assignment but the implied signs, to enable guarded rules. We propagate
explicit bounds on single variables (relative to our unit variable);
these are less sensitive to the choice of simplex basis.

This is a *finite* saturation: we limit the number of changes to
each endpoint. Sign improvements are prioritized.
-/

/-!
# Sparse echelon normal form

Used heuristically to select pairs of terms to relate, particularly
when they only come together after cancellation.
-/


/-!
# Search

A small search engine combining sparse linear real arithmetic with
guards and dynamic cut generation. All "known" facts carry proofs,
possibly depending on current case-split hypotheses.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

section

section
variable (P : Prop) (a b : ℝ)

theorem revEq (f : P → a = b) (x : b < a) (p : P) : False := x.ne' (f p)
end

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Working at a generic point

Shared tactic to organize asymptotic arguments in the project. Think
of it as `filter_upwards` with deferred choice of the filter sets,
or a little bit like working in a nonstandard extension (but **everything here
is just a finite intersection of filter sets**).

Use `generic_point i => ...` to prove a goal `∀ᶠ i in L, P i`. It introduces
`i`; continue proving `P i`. Later in the block, to use an eventual fact
`h : ∀ᶠ i in L, Q i` from the outer context:

* `have hi := event_here i h` gives `hi : Q i`.
* Alternatively use tactic `it_suffices_eventually i` on goal `Q i`; continue
  proving `∀ᶠ i in L, Q i` in the **outer** context.

Example (also import Mathlib.Order.Filter.AtTopBot.Basic):

```
open Filter

example : ∀ᶠ i : ℕ in atTop, ∀ᶠ j : ℕ in atTop, 1 ≤ j := by
  generic_point i =>
    generic_point j =>
      have hi := event_here i (eventually_ge_atTop 1)
      apply hi.trans
      it_suffices_eventually j
      exact eventually_ge_atTop i
```

## Usage details

* `generic_point i` focuses. Finish inside its block. Can nest.
* `event_here i (...)`: term in parentheses **elaborated back in the
  outer context**, where you started `generic_point i`. So beware
  shadowed names. Syntax like `event_here i h` for an identifier.
  Doesn't propagate expected type to the argument in general; make
  sure the event term can be elaborated.
* Use with a goal syntactically `∀ᶠ` and no unsolved metavariables;
  similarly for eventual facts. (Use `show` / `change` as necessary.)
* Calls must be in the active `generic_point` scope, with a local context
  extending the one it introduced. E.g., **avoid cases/revert/subst/clearing
  on the pre-block variables** (can break dependency/access). Prefer
  destructuring them before starting. Usually fine to do cases on variables
  introduced later. Don't rely on elaborate combinations with tactics
  that transform the local context.
* **Bind the result before passing to other tactics.** E.g.:
  `have hi := event_here i h; simp only [hi]`, **not** `simp only [event_here i h]`.
  As with anything assigning existing metavariables, don't use inside
  arguments to tactics which may postpone, use temporary metavariable state,
  discard assignments, etc. E.g. the second form with `simp` can cause kernel
  errors (`simp` elaborates lemmas in temporary state and can discard
  assignments needed to typecheck them). Likewise don't use
  `it_suffices_eventually` (or automation using this API) inside such arguments.
* Slot count: by default 64 calls for the given generic point; can set
  with e.g. `generic_point 128 i => ...`.
* If other trouble interacting with tactics, try moving calls earlier.
  Ultimately you can always use `filter_upwards` explicitly.

## Implementation

Improvement on proving many local estimates as lemmas just to thread
them through `filter_upwards` at the beginning. This tactic works by
preallocating a pool of holes (metavariables for events, i.e., sets
bundled with proofs of filter membership) and doing a `filter_upwards` with
their intersection. Inside the block, we have a local proof (marked
implementation detail) of membership of `i` in that event. To
`event_here` one of our events we assign a free slot and project.
The metavariable mechanism checks scope, plus of course kernel
checking of final proofs.

Storage: balanced binary tree of slots; left child of root is a reserved
slot used for querying the outer scope. Internal tactics inspect this tree to
find the scope and to locate free slots. See `getGenericPoints`,
`Generic.inOuterCtx`, `Generic.takeEvent`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.GenericPoint

section

open Filter

universe u

namespace Internal

section

variable {α : Type u} {l : Filter α}

/-- The entry point rule. -/
theorem enter {p : α → Prop} (events : Event l)
    (proof : ∀ i, At events i → p i) : l.Eventually p :=
  events.proof.mono fun i hi => proof i ⟨hi⟩

/-- Like `id`. Keeps the event input syntactically in the returned proof term
(e.g. for metavariable collection). -/
theorem here {p : α → Prop} (_ : l.Eventually p) (i : α) (h : p i) : p i :=
  h

end

end Internal


end

end OAI.NumberTheory.Transcendence.Shared.GenericPoint
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Localize
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Localize a high seed's first factors

Re-split each distinct shared first factor, separately in each lane.
For estimates we can simply fix a sufficiently large, polynomial, fan
parameter; the width after this step only has to be polylog in multiplicity
(note we don't change the observable, whose width must remain polylog
in **precision**).
-/

noncomputable section

/-!
## Fan for re-splitting a seed's first packet

Its middle bin isolates the open sector containing the original angle.
This serves the same purpose as the fan in "Localizing the bits" (line 8317);
the two sector cuts suffice since we also cut first along the vertical.
-/

/-!
## Separating anchor and output

Purely planar obstruction to a contribution from the discard pieces when re-splitting a
seed's bit packet, as in the argument immediately after (a:bitanchor). We measure separation
by a multiple of the linear functional `Iy.lo * s - r`, avoiding slope division in the
addition step.
-/

/-!
## Re-splitting preserves the seed's geometric payload

The localized first factor uses only the middle piece. This is safe because the product
of any discarded piece with the anchor has spectrum missing all endpoints, by separation
(`pass_mul_y`). Cf. (a:bitanchor).
-/

/-!
## Precision for re-splitting

Numerical bounds used to strengthen a high seed's wall.
-/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

open Filter

private theorem ec57982_10032_1_74 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec57982_10032_1_99 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec57982_10032_1_74 (nat_lit 0)

private theorem ec57982_10032_1_136 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec57982_10032_1_55 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec57982_10032_1_55

private theorem ec57982_10032_1_145 :
    ∀ (C : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_78 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_78 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec57982_10032_1_78 C)

private theorem ec57982_10032_1_165 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec57982_10032_1_99 (nat_lit 64)

private theorem ec57982_10032_1_175 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) ec57982_10032_1_90) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 244) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 244) ec57982_10032_1_90

private theorem ec57982_10032_1_178 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec57982_10032_1_114) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_114 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec57982_10032_1_114

private theorem ec57982_10032_1_190 :
    ∀ (b : Real), Not (@LE.le Real Real.instLE ec57982_10032_1_151 b) → @LT.lt Real Real.instLT b ec57982_10032_1_151 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe ec57982_10032_1_151

private theorem ec57982_10032_1_191 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) ec57982_10032_1_90) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 244) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 244) ec57982_10032_1_90 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_90 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 244) ec57982_10032_1_90

private theorem ec57982_10032_1_195 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec57982_10032_1_114) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec57982_10032_1_114

private theorem ec57982_10032_1_197 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) ec57982_10032_1_98) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec57982_10032_1_98 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec57982_10032_1_98 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_98 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec57982_10032_1_98

private theorem ec57982_10032_1_198 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec57982_10032_1_114) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec57982_10032_1_114 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec57982_10032_1_114

private theorem ec57982_10032_1_199 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) ec57982_10032_1_98) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec57982_10032_1_98 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec57982_10032_1_98 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 404) ec57982_10032_1_98 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec57982_10032_1_98 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec57982_10032_1_98

private theorem ec57982_10032_1_204 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) ec57982_10032_1_98) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec57982_10032_1_98 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec57982_10032_1_98 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_98 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec57982_10032_1_98

private theorem ec57982_10032_1_205 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) ec57982_10032_1_90) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 244) ec57982_10032_1_90 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 244) ec57982_10032_1_90 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 244) ec57982_10032_1_90 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 244) ec57982_10032_1_90 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 244) ec57982_10032_1_90

private theorem ec57982_10032_1_212 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) ec57982_10032_1_90) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 244) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 244) ec57982_10032_1_90 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_90 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 244) ec57982_10032_1_90

private theorem ec57982_10032_1_214 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec57982_10032_1_114), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 s ec57982_10032_1_114 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec57982_10032_1_114

private theorem ec57982_10032_1_215 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) ec57982_10032_1_98) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec57982_10032_1_98 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec57982_10032_1_98 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec57982_10032_1_98

private theorem ec57982_10032_1_227 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) ec57982_10032_1_90), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 s ec57982_10032_1_90 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 244) ec57982_10032_1_90

private theorem ec57982_10032_1_239 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec57982_10032_1_114) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_114 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec57982_10032_1_114

private theorem ec57982_10032_1_242 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) ec57982_10032_1_98), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec57982_10032_1_98 s ec57982_10032_1_98 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec57982_10032_1_98

private theorem ec57982_10032_1_296 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec57982_10032_1_237), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 s ec57982_10032_1_237 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec57982_10032_1_237

private theorem ec57982_10032_1_304 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) ec57982_10032_1_173) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161711328211763444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2161711328211763444) ec57982_10032_1_173 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_173 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2161711328211763444) ec57982_10032_1_173

private theorem ec57982_10032_1_305 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) ec57982_10032_1_221) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3602852213686272404) ec57982_10032_1_221 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3602852213686272404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3602852213686272404) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3602852213686272404) ec57982_10032_1_221 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3602852213686272404) ec57982_10032_1_221

private theorem ec57982_10032_1_308 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) ec57982_10032_1_223), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec57982_10032_1_223 s ec57982_10032_1_223 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 36028522141319172) ec57982_10032_1_223

private theorem ec57982_10032_1_309 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) ec57982_10032_1_230) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec57982_10032_1_230 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec57982_10032_1_230 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 549756076036) ec57982_10032_1_230

private theorem ec57982_10032_1_313 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec57982_10032_1_237) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_237 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec57982_10032_1_237

private theorem ec57982_10032_1_316 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) ec57982_10032_1_173) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161711328211763444) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2161711328211763444) ec57982_10032_1_173

private theorem ec57982_10032_1_320 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec57982_10032_1_238) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec57982_10032_1_238 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec57982_10032_1_238 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_238 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12582916) ec57982_10032_1_238

private theorem ec57982_10032_1_321 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec57982_10032_1_237) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_237 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec57982_10032_1_237

private theorem ec57982_10032_1_334 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec57982_10032_1_238) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec57982_10032_1_238 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec57982_10032_1_238 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12582916) ec57982_10032_1_238 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec57982_10032_1_238 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec57982_10032_1_238

private theorem ec57982_10032_1_336 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) ec57982_10032_1_173) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2161711328211763444) ec57982_10032_1_173 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2161711328211763444) ec57982_10032_1_173 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2161711328211763444) ec57982_10032_1_173 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2161711328211763444) ec57982_10032_1_173 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2161711328211763444) ec57982_10032_1_173

private theorem ec57982_10032_1_346 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) ec57982_10032_1_223) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec57982_10032_1_223 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522141319172) ec57982_10032_1_223 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_223 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 36028522141319172) ec57982_10032_1_223

private theorem ec57982_10032_1_348 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec57982_10032_1_238) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec57982_10032_1_238 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec57982_10032_1_238 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_238 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12582916) ec57982_10032_1_238

private theorem ec57982_10032_1_349 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) ec57982_10032_1_173), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 s ec57982_10032_1_173 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2161711328211763444) ec57982_10032_1_173

private theorem ec57982_10032_1_351 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) ec57982_10032_1_223) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522141319172) ec57982_10032_1_223 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522141319172) ec57982_10032_1_223 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 36028522141319172) ec57982_10032_1_223 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522141319172) ec57982_10032_1_223 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 36028522141319172) ec57982_10032_1_223

private theorem ec57982_10032_1_352 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) ec57982_10032_1_221) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3602852213686272404) ec57982_10032_1_221 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3602852213686272404) ec57982_10032_1_221 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3602852213686272404) ec57982_10032_1_221 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3602852213686272404) ec57982_10032_1_221 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3602852213686272404) ec57982_10032_1_221

private theorem ec57982_10032_1_355 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) ec57982_10032_1_230) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec57982_10032_1_230 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec57982_10032_1_230 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_230 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 549756076036) ec57982_10032_1_230

private theorem ec57982_10032_1_356 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec57982_10032_1_237) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec57982_10032_1_237

private theorem ec57982_10032_1_358 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec57982_10032_1_237) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec57982_10032_1_237 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec57982_10032_1_237

private theorem ec57982_10032_1_363 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec57982_10032_1_238) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec57982_10032_1_238 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec57982_10032_1_238 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12582916) ec57982_10032_1_238

private theorem ec57982_10032_1_366 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) ec57982_10032_1_223) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec57982_10032_1_223 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522141319172) ec57982_10032_1_223 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_223 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 36028522141319172) ec57982_10032_1_223

private theorem ec57982_10032_1_369 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) ec57982_10032_1_221) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3602852213686272404) ec57982_10032_1_221 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3602852213686272404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3602852213686272404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3602852213686272404) ec57982_10032_1_221 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_221 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3602852213686272404) ec57982_10032_1_221

private theorem ec57982_10032_1_373 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) ec57982_10032_1_230) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec57982_10032_1_230 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec57982_10032_1_230 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_230 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 549756076036) ec57982_10032_1_230

private theorem ec57982_10032_1_374 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) ec57982_10032_1_230), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec57982_10032_1_230 s ec57982_10032_1_230 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 549756076036) ec57982_10032_1_230

private theorem ec57982_10032_1_381 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) ec57982_10032_1_173) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161711328211763444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2161711328211763444) ec57982_10032_1_173 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_173 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2161711328211763444) ec57982_10032_1_173

private theorem ec57982_10032_1_387 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) ec57982_10032_1_221) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3602852213686272404) ec57982_10032_1_221 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3602852213686272404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3602852213686272404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3602852213686272404) ec57982_10032_1_221 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_221 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3602852213686272404) ec57982_10032_1_221

private theorem ec57982_10032_1_389 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) ec57982_10032_1_221), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3602852213686272404) ec57982_10032_1_221 s ec57982_10032_1_221 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3602852213686272404) ec57982_10032_1_221

private theorem ec57982_10032_1_390 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) ec57982_10032_1_230) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec57982_10032_1_230 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec57982_10032_1_230 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 549756076036) ec57982_10032_1_230 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec57982_10032_1_230 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 549756076036) ec57982_10032_1_230

private theorem ec57982_10032_1_394 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) ec57982_10032_1_223) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec57982_10032_1_223 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec57982_10032_1_223 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 36028522141319172) ec57982_10032_1_223

private theorem ec57982_10032_1_400 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec57982_10032_1_238), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec57982_10032_1_238 s ec57982_10032_1_238 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12582916) ec57982_10032_1_238

private theorem ec57982_10032_1_423 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) ec57982_10032_1_335) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862732) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 36028522136862732) ec57982_10032_1_335

private theorem ec57982_10032_1_466 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) ec57982_10032_1_335) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522136862732) ec57982_10032_1_335 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522136862732) ec57982_10032_1_335 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 36028522136862732) ec57982_10032_1_335 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522136862732) ec57982_10032_1_335 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 36028522136862732) ec57982_10032_1_335

private theorem ec57982_10032_1_480 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) ec57982_10032_1_335) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862732) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522136862732) ec57982_10032_1_335 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_335 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 36028522136862732) ec57982_10032_1_335

private theorem ec57982_10032_1_494 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) ec57982_10032_1_335), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 s ec57982_10032_1_335 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 36028522136862732) ec57982_10032_1_335

private theorem ec57982_10032_1_497 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) ec57982_10032_1_335) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862732) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522136862732) ec57982_10032_1_335 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_335 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 36028522136862732) ec57982_10032_1_335

private theorem ec57982_10032_1_539 :
    @LE.le Real Real.instLE ec57982_10032_1_274 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec57982_10032_1_274 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec57982_10032_1_1015 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 ec57982_10032_1_861 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114 ec57982_10032_1_861) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_114 d) :=
  ec57982_10032_1_178 ec57982_10032_1_861

private theorem ec57982_10032_1_1020 :
    @LE.le Real Real.instLE ec57982_10032_1_1012 ec57982_10032_1_1012 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec57982_10032_1_1012

private theorem ec57982_10032_1_1032 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 ec57982_10032_1_861 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114 ec57982_10032_1_861) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_114 d) :=
  ec57982_10032_1_239 ec57982_10032_1_861

private theorem ec57982_10032_1_1045 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec57982_10032_1_756) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec57982_10032_1_151)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec57982_10032_1_756 ec57982_10032_1_151 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec57982_10032_1_1046 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 ec57982_10032_1_861 ec57982_10032_1_114 ec57982_10032_1_861 :=
  ec57982_10032_1_214 ec57982_10032_1_861

private theorem ec57982_10032_1_1054 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57982_10032_1_1014 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57982_10032_1_1014 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57982_10032_1_1014 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57982_10032_1_1014

private theorem ec57982_10032_1_1055 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 n x → @LT.lt Real Real.instLT ec57982_10032_1_1012 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.true ec57982_10032_1_1012

private theorem ec57982_10032_1_1056 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec57982_10032_1_1012 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec57982_10032_1_1012) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec57982_10032_1_1012) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec57982_10032_1_1012 (nat_lit 1048576)

private theorem ec57982_10032_1_1057 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1014 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1014 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57982_10032_1_1014 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec57982_10032_1_1014

private theorem ec57982_10032_1_1059 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec57982_10032_1_1012 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec57982_10032_1_1012 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec57982_10032_1_1012

private theorem ec57982_10032_1_1060 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec57982_10032_1_1012 n x → @LT.lt Real Real.instLT ec57982_10032_1_1012 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec57982_10032_1_1012

private theorem ec57982_10032_1_1061 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_1012 → @LT.lt Real Real.instLT ec57982_10032_1_1012 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_1012

private theorem ec57982_10032_1_1064 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.true ec57982_10032_1_1012

private theorem ec57982_10032_1_1128 :
    ∀ (threshold x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec57982_10032_1_1109 threshold) → @LE.le Real Real.instLE x (ec57982_10032_1_1109 threshold) :=
  fun (threshold : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec57982_10032_1_1109 threshold)

private theorem ec57982_10032_1_1133 :
    ∀ (threshold : Real), @LE.le Real Real.instLE (ec57982_10032_1_1109 threshold) (ec57982_10032_1_1109 threshold) :=
  fun (threshold : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec57982_10032_1_1109 threshold)

private theorem ec57982_10032_1_1142 :
    ∀ (threshold x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec57982_10032_1_1109 threshold) → @LE.le Real Real.instLE y (ec57982_10032_1_1109 threshold) :=
  fun (threshold : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec57982_10032_1_1109 threshold)

private theorem ec57982_10032_1_1152 :
    ∀ (threshold : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec57982_10032_1_1109 threshold) n x → @LT.lt Real Real.instLT (ec57982_10032_1_1109 threshold) x :=
  fun (threshold : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.true (ec57982_10032_1_1109 threshold)

private theorem ec57982_10032_1_1155 :
    ∀ (threshold x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec57982_10032_1_1109 threshold) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec57982_10032_1_1109 threshold)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec57982_10032_1_1109 threshold)) :=
  fun (threshold : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec57982_10032_1_1109 threshold) (nat_lit 1048576)

private theorem ec57982_10032_1_1157 :
    ∀ (threshold c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1109 threshold) → @LT.lt Real Real.instLT (ec57982_10032_1_1109 threshold) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (threshold : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1109 threshold)

private theorem ec57982_10032_1_1159 :
    ∀ (threshold : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec57982_10032_1_1109 threshold) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec57982_10032_1_1109 threshold) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true x) :=
  fun (threshold : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.true (ec57982_10032_1_1109 threshold)

private theorem ec57982_10032_1_1213 :
    ∀ (c : Real), @LE.le Real Real.instLE ec57982_10032_1_245 ec57982_10032_1_1012 → @LT.lt Real Real.instLT ec57982_10032_1_1012 c → @LT.lt Real Real.instLT ec57982_10032_1_245 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec57982_10032_1_245 ec57982_10032_1_1012

private theorem ec57982_10032_1_1259 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181 ec57982_10032_1_131 ec57982_10032_1_1181 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181

private theorem ec57982_10032_1_1260 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_131 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181

private theorem ec57982_10032_1_1265 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_131 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181

private theorem ec57982_10032_1_1270 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1263 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1263 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57982_10032_1_1263

private theorem ec57982_10032_1_1282 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1263 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1263 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec57982_10032_1_1263

private theorem ec57982_10032_1_1363 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 ec57982_10032_1_1283 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114 ec57982_10032_1_1283) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_114 d) :=
  ec57982_10032_1_178 ec57982_10032_1_1283

private theorem ec57982_10032_1_1373 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 ec57982_10032_1_1283 ec57982_10032_1_114 ec57982_10032_1_1283 :=
  ec57982_10032_1_214 ec57982_10032_1_1283

private theorem ec57982_10032_1_1376 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 ec57982_10032_1_1283 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114 ec57982_10032_1_1283) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_114 d) :=
  ec57982_10032_1_239 ec57982_10032_1_1283

private theorem ec57982_10032_1_1408 :
    ∀ (threshold : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 (ec57982_10032_1_1331 threshold) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114 (ec57982_10032_1_1331 threshold)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_114 d) :=
  fun (threshold : Real) ↦ ec57982_10032_1_239 (ec57982_10032_1_1331 threshold)

private theorem ec57982_10032_1_1411 :
    ∀ (threshold : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 (ec57982_10032_1_1331 threshold) ec57982_10032_1_114 (ec57982_10032_1_1331 threshold) :=
  fun (threshold : Real) ↦ ec57982_10032_1_214 (ec57982_10032_1_1331 threshold)

private theorem ec57982_10032_1_1429 :
    ∀ (threshold : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 (ec57982_10032_1_1331 threshold) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114 (ec57982_10032_1_1331 threshold)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_114 d) :=
  fun (threshold : Real) ↦ ec57982_10032_1_178 (ec57982_10032_1_1331 threshold)

private theorem ec57982_10032_1_1449 :
    @LE.le Real Real.instLE ec57982_10032_1_289 ec57982_10032_1_756 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec57982_10032_1_756 ec57982_10032_1_289 ec57982_10032_1_1045

private theorem ec57982_10032_1_1538 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec57982_10032_1_238 ec57982_10032_1_1493 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec57982_10032_1_238 ec57982_10032_1_1493 d t :=
  ec57982_10032_1_363 ec57982_10032_1_1493

private theorem ec57982_10032_1_1541 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec57982_10032_1_238 ec57982_10032_1_1493 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec57982_10032_1_238 ec57982_10032_1_1493) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_238 d) :=
  ec57982_10032_1_348 ec57982_10032_1_1493

private theorem ec57982_10032_1_1543 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec57982_10032_1_238 ec57982_10032_1_1493 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec57982_10032_1_238 ec57982_10032_1_1493) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_238 d) :=
  ec57982_10032_1_320 ec57982_10032_1_1493

private theorem ec57982_10032_1_1548 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec57982_10032_1_238 ec57982_10032_1_1493 ec57982_10032_1_238 ec57982_10032_1_1493 :=
  ec57982_10032_1_400 ec57982_10032_1_1493

private theorem ec57982_10032_1_1552 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1549 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1549 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57982_10032_1_1549 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec57982_10032_1_1549

private theorem ec57982_10032_1_1557 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1549 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1549 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57982_10032_1_1549

private theorem ec57982_10032_1_1586 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec57982_10032_1_238 ec57982_10032_1_1546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec57982_10032_1_238 ec57982_10032_1_1546) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_238 d) :=
  ec57982_10032_1_348 ec57982_10032_1_1546

private theorem ec57982_10032_1_1588 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec57982_10032_1_238 ec57982_10032_1_1546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec57982_10032_1_238 ec57982_10032_1_1546) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_238 d) :=
  ec57982_10032_1_320 ec57982_10032_1_1546

private theorem ec57982_10032_1_1590 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec57982_10032_1_238 ec57982_10032_1_1546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec57982_10032_1_238 ec57982_10032_1_1546 d t :=
  ec57982_10032_1_363 ec57982_10032_1_1546

private theorem ec57982_10032_1_1591 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec57982_10032_1_238 ec57982_10032_1_1546 ec57982_10032_1_238 ec57982_10032_1_1546 :=
  ec57982_10032_1_400 ec57982_10032_1_1546

private theorem ec57982_10032_1_1593 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1592 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1592 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57982_10032_1_1592

private theorem ec57982_10032_1_1594 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1592 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57982_10032_1_1592 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57982_10032_1_1592 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec57982_10032_1_1592

private theorem ec57982_10032_1_1599 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 ec57982_10032_1_861 ec57982_10032_1_47 ec57982_10032_1_478 :=
  ec57982_10032_1_195 ec57982_10032_1_861 ec57982_10032_1_47 ec57982_10032_1_288 ec57982_10032_1_478 ec57982_10032_1_1046

private theorem ec57982_10032_1_1671 :
    ∀ (threshold : Real), @LE.le Real Real.instLE (ec57982_10032_1_884 threshold) (ec57982_10032_1_1109 threshold) :=
  fun (threshold : Real) ↦ ec57982_10032_1_1142 threshold ec57982_10032_1_288 (ec57982_10032_1_884 threshold) (ec57982_10032_1_1133 threshold)

private theorem ec57982_10032_1_1710 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181 ec57982_10032_1_69 ec57982_10032_1_461 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181 ec57982_10032_1_69 ec57982_10032_1_802 ec57982_10032_1_461 ec57982_10032_1_1259

private theorem ec57982_10032_1_1712 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec57982_10032_1_114 ec57982_10032_1_861) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_114 (nat_lit 1)) :=
  ec57982_10032_1_1032 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec57982_10032_1_1599

private theorem ec57982_10032_1_1739 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec57982_10032_1_756) ec57982_10032_1_1012 :=
  (ec57982_10032_1_1056 ec57982_10032_1_756 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec57982_10032_1_1012 ec57982_10032_1_288 ec57982_10032_1_788 ec57982_10032_1_1020)).1

private theorem ec57982_10032_1_1751 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 ec57982_10032_1_1283 ec57982_10032_1_47 ec57982_10032_1_478 :=
  ec57982_10032_1_195 ec57982_10032_1_1283 ec57982_10032_1_47 ec57982_10032_1_1012 ec57982_10032_1_478 ec57982_10032_1_1373

private theorem ec57982_10032_1_1768 :
    ∀ (threshold : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec57982_10032_1_114 (ec57982_10032_1_1331 threshold) ec57982_10032_1_47 ec57982_10032_1_478 :=
  fun (threshold : Real) ↦ ec57982_10032_1_195 (ec57982_10032_1_1331 threshold) ec57982_10032_1_47 (ec57982_10032_1_1109 threshold) ec57982_10032_1_478 (ec57982_10032_1_1411 threshold)

private theorem ec57982_10032_1_1796 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec57982_10032_1_238 ec57982_10032_1_1493 ec57982_10032_1_109 ec57982_10032_1_1147 :=
  ec57982_10032_1_1538 ec57982_10032_1_109 ec57982_10032_1_788 ec57982_10032_1_1147 ec57982_10032_1_1548

private theorem ec57982_10032_1_1808 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec57982_10032_1_238 ec57982_10032_1_1546 ec57982_10032_1_109 ec57982_10032_1_1147 :=
  ec57982_10032_1_1590 ec57982_10032_1_109 ec57982_10032_1_1012 ec57982_10032_1_1147 ec57982_10032_1_1591

private theorem ec57982_10032_1_1831 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec57982_10032_1_238 ec57982_10032_1_1493 ec57982_10032_1_43 ec57982_10032_1_458 :=
  ec57982_10032_1_1538 ec57982_10032_1_43 ec57982_10032_1_756 ec57982_10032_1_458 ec57982_10032_1_1796

private theorem ec57982_10032_1_1837 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec57982_10032_1_238 ec57982_10032_1_1546 ec57982_10032_1_43 ec57982_10032_1_458 :=
  ec57982_10032_1_1590 ec57982_10032_1_43 ec57982_10032_1_756 ec57982_10032_1_458 ec57982_10032_1_1808

private theorem ec57982_10032_1_1866 :
    @LT.lt Real Real.instLT ec57982_10032_1_828 ec57982_10032_1_284 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181 (Nat.add ec57982_10032_1_525 ec57982_10032_1_330) ec57982_10032_1_828 ec57982_10032_1_284 (Nat.mul (nat_lit 10) ec57982_10032_1_303) (Nat.mul (nat_lit 7) ec57982_10032_1_232) (ec57982_10032_1_1282 ec57982_10032_1_802 ec57982_10032_1_303 (nat_lit 10) (ec57982_10032_1_1265 ec57982_10032_1_69 ec57982_10032_1_802 ec57982_10032_1_461 ec57982_10032_1_1259)) (ec57982_10032_1_1270 ec57982_10032_1_151 ec57982_10032_1_232 (nat_lit 7) (ec57982_10032_1_1260 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec57982_10032_1_1710)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec57982_10032_1_1263 ec57982_10032_1_838 ec57982_10032_1_275 ec57982_10032_1_525 ec57982_10032_1_330 (ec57982_10032_1_1270 ec57982_10032_1_802 ec57982_10032_1_331 (nat_lit 100) (ec57982_10032_1_1260 ec57982_10032_1_69 ec57982_10032_1_802 ec57982_10032_1_461 ec57982_10032_1_1259)) (ec57982_10032_1_1282 ec57982_10032_1_151 ec57982_10032_1_206 (nat_lit 70) (ec57982_10032_1_1265 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec57982_10032_1_1710)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec57982_10032_1_1871 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_1012 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_1012 (ec57982_10032_1_198 ec57982_10032_1_1283 ec57982_10032_1_1053 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_1012 (nat_lit 0) ec57982_10032_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec57982_10032_1_1375) (ec57982_10032_1_1363 ec57982_10032_1_47 ec57982_10032_1_1012 ec57982_10032_1_478 ec57982_10032_1_1373) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57982_10032_1_1375 ec57982_10032_1_545 ec57982_10032_1_747 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57982_10032_1_1375 ec57982_10032_1_401 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec57982_10032_1_1375 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec57982_10032_1_1375) (ec57982_10032_1_1376 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec57982_10032_1_1751) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec57982_10032_1_1375 ec57982_10032_1_282 ec57982_10032_1_1012 ec57982_10032_1_312 ec57982_10032_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57982_10032_1_1375 ec57982_10032_1_151 ec57982_10032_1_234 (nat_lit 1048576) (ec57982_10032_1_1363 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec57982_10032_1_1751)) (ec57982_10032_1_1376 ec57982_10032_1_47 ec57982_10032_1_1012 ec57982_10032_1_478 ec57982_10032_1_1373) (ec57982_10032_1_1056 ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec57982_10032_1_1012 ec57982_10032_1_288 ec57982_10032_1_788 ec57982_10032_1_1020)).1)))

private theorem ec57982_10032_1_1872 :
    ∀ (threshold : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1109 threshold) :=
  fun (threshold : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1109 threshold) (ec57982_10032_1_198 (ec57982_10032_1_1331 threshold) ec57982_10032_1_1053 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1109 threshold) (nat_lit 0) ec57982_10032_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec57982_10032_1_1413 threshold)) (ec57982_10032_1_1429 threshold ec57982_10032_1_47 (ec57982_10032_1_1109 threshold) ec57982_10032_1_478 (ec57982_10032_1_1411 threshold)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_1413 threshold) ec57982_10032_1_545 ec57982_10032_1_747 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_1413 threshold) ec57982_10032_1_401 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_1413 threshold) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_1413 threshold)) (ec57982_10032_1_1408 threshold (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec57982_10032_1_1768 threshold)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_1413 threshold) ec57982_10032_1_282 (ec57982_10032_1_1109 threshold) ec57982_10032_1_312 ec57982_10032_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_1413 threshold) ec57982_10032_1_151 ec57982_10032_1_234 (nat_lit 1048576) (ec57982_10032_1_1429 threshold (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec57982_10032_1_1768 threshold))) (ec57982_10032_1_1408 threshold ec57982_10032_1_47 (ec57982_10032_1_1109 threshold) ec57982_10032_1_478 (ec57982_10032_1_1411 threshold)) (ec57982_10032_1_1155 threshold ec57982_10032_1_151 (ec57982_10032_1_1128 threshold ec57982_10032_1_288 (ec57982_10032_1_884 threshold) (ec57982_10032_1_1133 threshold))).1)))

private theorem ec57982_10032_1_1873 :
    @LE.le Real Real.instLE ec57982_10032_1_245 ec57982_10032_1_1012 :=
  ec57982_10032_1_334 ec57982_10032_1_1546 ec57982_10032_1_1384 ec57982_10032_1_245 ec57982_10032_1_1012 ec57982_10032_1_440 ec57982_10032_1_610 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec57982_10032_1_1592 ec57982_10032_1_151 ec57982_10032_1_364 (nat_lit 2097152) (ec57982_10032_1_1588 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec57982_10032_1_1837)) (ec57982_10032_1_1586 ec57982_10032_1_109 ec57982_10032_1_1012 ec57982_10032_1_1147 ec57982_10032_1_1591) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57982_10032_1_1592 ec57982_10032_1_916 ec57982_10032_1_940 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57982_10032_1_1592 ec57982_10032_1_832 Bool.false (nat_lit 1048575) (ec57982_10032_1_1594 ec57982_10032_1_289 ec57982_10032_1_756 ec57982_10032_1_531 ec57982_10032_1_486 (ec57982_10032_1_1593 ec57982_10032_1_151 ec57982_10032_1_337 (nat_lit 2) (ec57982_10032_1_1586 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec57982_10032_1_1837)) (ec57982_10032_1_1588 ec57982_10032_1_43 ec57982_10032_1_756 ec57982_10032_1_458 ec57982_10032_1_1808) ec57982_10032_1_1449)) (ec57982_10032_1_1594 ec57982_10032_1_804 ec57982_10032_1_1012 ec57982_10032_1_631 ec57982_10032_1_627 (ec57982_10032_1_1593 ec57982_10032_1_756 ec57982_10032_1_532 (nat_lit 1048576) (ec57982_10032_1_1586 ec57982_10032_1_43 ec57982_10032_1_756 ec57982_10032_1_458 ec57982_10032_1_1808)) (ec57982_10032_1_1588 ec57982_10032_1_109 ec57982_10032_1_1012 ec57982_10032_1_1147 ec57982_10032_1_1591) ec57982_10032_1_1739))

private theorem ec57982_10032_1_1883 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec57982_10032_1_55 (ec57982_10032_1_84 (ec57982_10032_1_84 (ec57982_10032_1_84 (ec57982_10032_1_83 ec57982_10032_1_1001 ec57982_10032_1_1134) (ec57982_10032_1_83 ec57982_10032_1_683 ec57982_10032_1_808)) (ec57982_10032_1_1635 (ec57982_10032_1_83 (ec57982_10032_1_1247 threshold) (ec57982_10032_1_1308 threshold)))) (ec57982_10032_1_84 (ec57982_10032_1_1635 (ec57982_10032_1_83 ec57982_10032_1_1194 ec57982_10032_1_1266)) (ec57982_10032_1_84 (ec57982_10032_1_83 (ec57982_10032_1_1062 C) (ec57982_10032_1_1196 C)) ec57982_10032_1_1613))) m :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ genericMarker.1.2.1.1.1

private theorem ec57982_10032_1_1884 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec57982_10032_1_55 (ec57982_10032_1_84 (ec57982_10032_1_1635 (ec57982_10032_1_83 ec57982_10032_1_1194 ec57982_10032_1_1266)) (ec57982_10032_1_84 (ec57982_10032_1_83 (ec57982_10032_1_1062 C) (ec57982_10032_1_1196 C)) ec57982_10032_1_1613)) m :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ (ec57982_10032_1_1883 C threshold m genericMarker).2

private theorem ec57982_10032_1_1885 :
    ∀ (m : Nat), @LT.lt Real Real.instLT ec57982_10032_1_1012 (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_57 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_1061 (ec57982_10032_1_57 m) ec57982_10032_1_1871

private theorem ec57982_10032_1_1886 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec57982_10032_1_55 (ec57982_10032_1_84 (ec57982_10032_1_84 (ec57982_10032_1_83 ec57982_10032_1_1001 ec57982_10032_1_1134) (ec57982_10032_1_83 ec57982_10032_1_683 ec57982_10032_1_808)) (ec57982_10032_1_1635 (ec57982_10032_1_83 (ec57982_10032_1_1247 threshold) (ec57982_10032_1_1308 threshold)))) m :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ (ec57982_10032_1_1883 C threshold m genericMarker).1

private theorem ec57982_10032_1_1890 :
    ∀ (m : Nat), ec57982_10032_1_1195 m → ec57982_10032_1_1195 m :=
  fun (m : Nat) ↦ @ec57982_10032_1_136 ec57982_10032_1_1195 ec57982_10032_1_1264 m

private theorem ec57982_10032_1_1894 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 3) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT ec57982_10032_1_1012 (ec57982_10032_1_57 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_1055 (nat_lit 3) (ec57982_10032_1_57 m)

private theorem ec57982_10032_1_1895 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec57982_10032_1_57 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_57 m)) :=
  fun (m : Nat) ↦ ec57982_10032_1_1064 (nat_lit 2) (ec57982_10032_1_57 m)

private theorem ec57982_10032_1_1896 :
    ∀ (m : Nat), ec57982_10032_1_1090 (ec57982_10032_1_57 m) → ec57982_10032_1_1090 (ec57982_10032_1_57 m) :=
  fun (m : Nat) ↦ @id (ec57982_10032_1_1090 (ec57982_10032_1_57 m))

private theorem ec57982_10032_1_1898 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec57982_10032_1_55 (ec57982_10032_1_84 (ec57982_10032_1_83 ec57982_10032_1_1001 ec57982_10032_1_1134) (ec57982_10032_1_83 ec57982_10032_1_683 ec57982_10032_1_808)) m :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ (ec57982_10032_1_1886 C threshold m genericMarker).1

private theorem ec57982_10032_1_1899 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec57982_10032_1_55 (ec57982_10032_1_1635 (ec57982_10032_1_83 ec57982_10032_1_1194 ec57982_10032_1_1266)) m :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ (ec57982_10032_1_1884 C threshold m genericMarker).1

private theorem ec57982_10032_1_1900 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec57982_10032_1_55 (ec57982_10032_1_1635 (ec57982_10032_1_83 (ec57982_10032_1_1247 threshold) (ec57982_10032_1_1308 threshold))) m :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ (ec57982_10032_1_1886 C threshold m genericMarker).2

private theorem ec57982_10032_1_1905 :
    ∀ (m n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1881 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1881 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1881 m)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1881 m) → @LE.le Real Real.instLE (ec57982_10032_1_1881 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec57982_10032_1_1881 m)

private theorem ec57982_10032_1_1913 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_57 m)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LE.le Real Real.instLE (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast C) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (C m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.true (ec57982_10032_1_57 m) C).2

private theorem ec57982_10032_1_1914 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LE.le Real Real.instLE (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast C) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (C m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec57982_10032_1_57 m) C).2

private theorem ec57982_10032_1_1922 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 2) (ec57982_10032_1_1892 m) → @LT.lt Real Real.instLT ec57982_10032_1_1012 (ec57982_10032_1_1892 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_1055 (nat_lit 2) (ec57982_10032_1_1892 m)

private theorem ec57982_10032_1_1926 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1892 m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1892 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1892 m)

private theorem ec57982_10032_1_1927 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LT.lt Real Real.instLT (ec57982_10032_1_1893 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec57982_10032_1_1893 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (ec57982_10032_1_1893 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_10032_1_1893 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LE.le Real Real.instLE (ec57982_10032_1_1893 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_78 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1893 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_78 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1893 m)))))))))))))) :=
  fun (C m : Nat) ↦ ec57982_10032_1_145 C (ec57982_10032_1_1893 m)

private theorem ec57982_10032_1_1928 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1893 m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1893 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1893 m)

private theorem ec57982_10032_1_1933 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1914 C m).1

private theorem ec57982_10032_1_1938 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1913 C m).1

private theorem ec57982_10032_1_1944 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec57982_10032_1_1892 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1892 m)) :=
  fun (m : Nat) ↦ ec57982_10032_1_1064 (nat_lit 1) (ec57982_10032_1_1892 m)

private theorem ec57982_10032_1_1947 :
    ∀ (m : Nat), @LT.lt Real Real.instLT ec57982_10032_1_1012 (ec57982_10032_1_1892 m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1892 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_1061 (ec57982_10032_1_1892 m) ec57982_10032_1_1871

private theorem ec57982_10032_1_1950 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1914 C m).2.1

private theorem ec57982_10032_1_1951 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec57982_10032_1_57 m) ec57982_10032_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 50))).1

private theorem ec57982_10032_1_1952 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1927 C m).1

private theorem ec57982_10032_1_1953 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) C)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_57 m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1913 C m).2.1

private theorem ec57982_10032_1_1960 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1892 m) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1892 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1892 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec57982_10032_1_1892 m)).2.1

private theorem ec57982_10032_1_1963 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_1945 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_1945 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_237 d) :=
  fun (m : Nat) ↦ ec57982_10032_1_321 (ec57982_10032_1_1945 m)

private theorem ec57982_10032_1_1966 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_1945 m) ec57982_10032_1_237 (ec57982_10032_1_1945 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_296 (ec57982_10032_1_1945 m)

private theorem ec57982_10032_1_1967 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_1945 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_1945 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_237 d) :=
  fun (m : Nat) ↦ ec57982_10032_1_313 (ec57982_10032_1_1945 m)

private theorem ec57982_10032_1_1969 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_1945 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_1945 m) d t :=
  fun (m : Nat) ↦ ec57982_10032_1_356 (ec57982_10032_1_1945 m)

private theorem ec57982_10032_1_1971 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1893 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1893 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec57982_10032_1_1893 m)).2.1

private theorem ec57982_10032_1_1978 :
    ∀ (C m : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) C)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1881 m)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) C) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1881 m) → @LE.le Real Real.instLE (ec57982_10032_1_1881 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast C) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1905 m C).2.2

private theorem ec57982_10032_1_1980 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1881 m) C)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1881 m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1978 C m).1

private theorem ec57982_10032_1_1981 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1918 m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1918 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1918 m)

private theorem ec57982_10032_1_1983 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_1962 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_1962 m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_1962 m) (Nat.add k l) Bool.false :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_1962 m)

private theorem ec57982_10032_1_1984 :
    ∀ (C m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (ec57982_10032_1_1893 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_10032_1_1893 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LE.le Real Real.instLE (ec57982_10032_1_1893 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_78 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1893 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_78 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1893 m)))))))))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1927 C m).2.2.2.2

private theorem ec57982_10032_1_1985 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec57982_10032_1_1936 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1936 m)) :=
  fun (m : Nat) ↦ ec57982_10032_1_1064 (nat_lit 0) (ec57982_10032_1_1936 m)

private theorem ec57982_10032_1_1991 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (ec57982_10032_1_1889 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec57982_10032_1_1889 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LE.le Real Real.instLE (ec57982_10032_1_1889 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_10032_1_1889 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LE.le Real Real.instLE (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LE.le Real Real.instLE (ec57982_10032_1_1889 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_57 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1889 C m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_57 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1889 C m)))))))))))))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)

private theorem ec57982_10032_1_1994 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1936 m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1936 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1936 m)

private theorem ec57982_10032_1_1996 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec57982_10032_1_1918 m)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec57982_10032_1_1918 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec57982_10032_1_151)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec57982_10032_1_1918 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec57982_10032_1_151) :=
  fun (m : Nat) ↦ ec57982_10032_1_165 (ec57982_10032_1_1918 m) ec57982_10032_1_151

private theorem ec57982_10032_1_1997 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (ec57982_10032_1_1889 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec57982_10032_1_1889 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LE.le Real Real.instLE (ec57982_10032_1_1889 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_10032_1_1889 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LE.le Real Real.instLE (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LE.le Real Real.instLE (ec57982_10032_1_1889 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1889 C m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1889 C m)))))))))))))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)

private theorem ec57982_10032_1_2002 :
    ∀ (m : Nat), (@LE.le Real Real.instLE (ec57982_10032_1_1918 m) ec57982_10032_1_247 → False) → @LT.lt Real Real.instLT ec57982_10032_1_247 (ec57982_10032_1_1918 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec57982_10032_1_1918 m) ec57982_10032_1_247

private theorem ec57982_10032_1_2003 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 1) (ec57982_10032_1_1936 m) → @LT.lt Real Real.instLT ec57982_10032_1_1012 (ec57982_10032_1_1936 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_1055 (nat_lit 1) (ec57982_10032_1_1936 m)

private theorem ec57982_10032_1_2009 :
    ∀ (m : Nat), @LT.lt Real Real.instLT ec57982_10032_1_1012 (ec57982_10032_1_1936 m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1936 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_1061 (ec57982_10032_1_1936 m) ec57982_10032_1_1871

private theorem ec57982_10032_1_2013 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_10032_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LE.le Real Real.instLE (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec57982_10032_1_57 m) ec57982_10032_1_120 (@Eq.refl Bool Bool.true)).2

private theorem ec57982_10032_1_2014 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1997 C m).1

private theorem ec57982_10032_1_2016 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1889 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1991 C m).1

private theorem ec57982_10032_1_2017 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_10032_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_57 m)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LE.le Real Real.instLE (ec57982_10032_1_57 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec57982_10032_1_57 m) ec57982_10032_1_120 (@Eq.refl Bool Bool.true)).2

private theorem ec57982_10032_1_2021 :
    ∀ (C m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1908 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1908 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (ec57982_10032_1_1908 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1908 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1908 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1908 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_10032_1_1908 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1908 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_78 C) → @LE.le Real Real.instLE (ec57982_10032_1_78 C) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1908 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1908 m) → @LE.le Real Real.instLE (ec57982_10032_1_1908 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1908 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1908 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1908 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_78 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1908 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1908 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1908 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_78 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1908 m)))))))))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_145 C (ec57982_10032_1_1908 m)).2.2.2.2

private theorem ec57982_10032_1_2023 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1936 m) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1936 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1936 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec57982_10032_1_1936 m)).2.1

private theorem ec57982_10032_1_2027 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120) :=
  fun (m : Nat) ↦ (ec57982_10032_1_2013 m).1

private theorem ec57982_10032_1_2031 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_57 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120) :=
  fun (m : Nat) ↦ (ec57982_10032_1_2017 m).1

private theorem ec57982_10032_1_2033 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_10032_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m))) :=
  fun (m : Nat) ↦ (ec57982_10032_1_2013 m).2.1

private theorem ec57982_10032_1_2034 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_57 m) ec57982_10032_1_120)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_10032_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_57 m))) :=
  fun (m : Nat) ↦ (ec57982_10032_1_2017 m).2.1

private theorem ec57982_10032_1_2037 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 0) (ec57982_10032_1_2006 m) → @LT.lt Real Real.instLT ec57982_10032_1_1012 (ec57982_10032_1_2006 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_1055 (nat_lit 0) (ec57982_10032_1_2006 m)

private theorem ec57982_10032_1_2048 :
    ∀ (C m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1893 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1984 C m).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules C).1

private theorem ec57982_10032_1_2054 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_78 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1893 m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1984 C m).2.2.2.2.2.2.1

private theorem ec57982_10032_1_2055 :
    ∀ (C m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94) :=
  fun (C m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec57982_10032_1_1955 C m) ec57982_10032_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 30))).1

private theorem ec57982_10032_1_2058 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829630672900) ec57982_10032_1_86 (ec57982_10032_1_2030 C m) ec57982_10032_1_86 (ec57982_10032_1_2030 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 377786436281829630672900) ec57982_10032_1_86 (ec57982_10032_1_2030 C m)

private theorem ec57982_10032_1_2059 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829630672900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829630672900) ec57982_10032_1_86 (ec57982_10032_1_2030 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829630672900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 377786436281829630672900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 377786436281829630672900) ec57982_10032_1_86 (ec57982_10032_1_2030 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_86 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 377786436281829630672900) ec57982_10032_1_86 (ec57982_10032_1_2030 C m)

private theorem ec57982_10032_1_2064 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829630672900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829630672900) ec57982_10032_1_86 (ec57982_10032_1_2030 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829630672900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 377786436281829630672900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 377786436281829630672900) ec57982_10032_1_86 (ec57982_10032_1_2030 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_86 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 377786436281829630672900) ec57982_10032_1_86 (ec57982_10032_1_2030 C m)

private theorem ec57982_10032_1_2067 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388616) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388616) ec57982_10032_1_174 (ec57982_10032_1_2039 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388616) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388616) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388616) ec57982_10032_1_174 (ec57982_10032_1_2039 m) d t :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8388616) ec57982_10032_1_174 (ec57982_10032_1_2039 m)

private theorem ec57982_10032_1_2068 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_2052 C m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_2052 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_2052 C m)

private theorem ec57982_10032_1_2069 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → ec57982_10032_1_1090 (ec57982_10032_1_57 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1896 m (ec57982_10032_1_1890 m (ec57982_10032_1_1899 C threshold m genericMarker).1)

private theorem ec57982_10032_1_2070 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388616) ec57982_10032_1_174 (ec57982_10032_1_2039 m) ec57982_10032_1_174 (ec57982_10032_1_2039 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8388616) ec57982_10032_1_174 (ec57982_10032_1_2039 m)

private theorem ec57982_10032_1_2074 :
    ∀ (C m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1892 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1892 m)) :=
  fun (C m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec57982_10032_1_78 C) (ec57982_10032_1_1892 m)).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules C).1

private theorem ec57982_10032_1_2076 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → ec57982_10032_1_1090 (ec57982_10032_1_57 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1896 m (ec57982_10032_1_1890 m (ec57982_10032_1_1900 C threshold m genericMarker).1)

private theorem ec57982_10032_1_2077 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388616) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388616) ec57982_10032_1_174 (ec57982_10032_1_2039 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388616) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388616) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388616) ec57982_10032_1_174 (ec57982_10032_1_2039 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_174 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8388616) ec57982_10032_1_174 (ec57982_10032_1_2039 m)

private theorem ec57982_10032_1_2078 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2056 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2056 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2056 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2056 C m)

private theorem ec57982_10032_1_2082 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388616) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388616) ec57982_10032_1_174 (ec57982_10032_1_2039 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388616) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388616) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388616) ec57982_10032_1_174 (ec57982_10032_1_2039 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_174 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8388616) ec57982_10032_1_174 (ec57982_10032_1_2039 m)

private theorem ec57982_10032_1_2083 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → ec57982_10032_1_1086 (ec57982_10032_1_57 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ @id (ec57982_10032_1_1086 (ec57982_10032_1_57 m)) (@ec57982_10032_1_136 ec57982_10032_1_1194 ec57982_10032_1_1266 m (ec57982_10032_1_1899 C threshold m genericMarker).2)

private theorem ec57982_10032_1_2084 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_57 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1889 C m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1991 C m).2.2.2.2.2.2.2.2.2.2.1

private theorem ec57982_10032_1_2085 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1889 C m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_1997 C m).2.2.2.2.2.2.2.2.2.2.1

private theorem ec57982_10032_1_2086 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1955 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_10032_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1955 C m)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1955 C m) → @LE.le Real Real.instLE (ec57982_10032_1_1955 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (C m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec57982_10032_1_1955 C m) ec57982_10032_1_94 (@Eq.refl Bool Bool.true)).2

private theorem ec57982_10032_1_2087 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1955 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_10032_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1955 C m)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1955 C m) → @LE.le Real Real.instLE (ec57982_10032_1_1955 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (C m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec57982_10032_1_1955 C m) ec57982_10032_1_94 (@Eq.refl Bool Bool.true)).2

private theorem ec57982_10032_1_2088 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3602852213686272404) ec57982_10032_1_221 (ec57982_10032_1_2071 m) ec57982_10032_1_221 (ec57982_10032_1_2071 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_389 (ec57982_10032_1_2071 m)

private theorem ec57982_10032_1_2089 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec57982_10032_1_223 (ec57982_10032_1_2081 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522141319172) ec57982_10032_1_223 (ec57982_10032_1_2081 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_223 d) :=
  fun (m : Nat) ↦ ec57982_10032_1_366 (ec57982_10032_1_2081 m)

private theorem ec57982_10032_1_2090 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec57982_10032_1_223 (ec57982_10032_1_2073 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522141319172) ec57982_10032_1_223 (ec57982_10032_1_2073 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_223 d) :=
  fun (m : Nat) ↦ ec57982_10032_1_366 (ec57982_10032_1_2073 m)

private theorem ec57982_10032_1_2091 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3602852213686272404) ec57982_10032_1_221 (ec57982_10032_1_2071 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3602852213686272404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3602852213686272404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3602852213686272404) ec57982_10032_1_221 (ec57982_10032_1_2071 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_221 d) :=
  fun (m : Nat) ↦ ec57982_10032_1_387 (ec57982_10032_1_2071 m)

private theorem ec57982_10032_1_2092 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3602852213686272404) ec57982_10032_1_221 (ec57982_10032_1_2075 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3602852213686272404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3602852213686272404) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3602852213686272404) ec57982_10032_1_221 (ec57982_10032_1_2075 m) d t :=
  fun (m : Nat) ↦ ec57982_10032_1_305 (ec57982_10032_1_2075 m)

private theorem ec57982_10032_1_2093 :
    ∀ (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2079 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2079 m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2079 m) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2079 m)

private theorem ec57982_10032_1_2094 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3602852213686272404) ec57982_10032_1_221 (ec57982_10032_1_2071 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3602852213686272404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3602852213686272404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3602852213686272404) ec57982_10032_1_221 (ec57982_10032_1_2071 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_221 d) :=
  fun (m : Nat) ↦ ec57982_10032_1_369 (ec57982_10032_1_2071 m)

private theorem ec57982_10032_1_2096 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec57982_10032_1_223 (ec57982_10032_1_2073 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec57982_10032_1_223 (ec57982_10032_1_2073 m) d t :=
  fun (m : Nat) ↦ ec57982_10032_1_394 (ec57982_10032_1_2073 m)

private theorem ec57982_10032_1_2097 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2079 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2079 m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2079 m) (Nat.add k l) Bool.false :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_2079 m)

private theorem ec57982_10032_1_2100 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3602852213686272404) ec57982_10032_1_221 (ec57982_10032_1_2075 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3602852213686272404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3602852213686272404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3602852213686272404) ec57982_10032_1_221 (ec57982_10032_1_2075 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_221 d) :=
  fun (m : Nat) ↦ ec57982_10032_1_387 (ec57982_10032_1_2075 m)

private theorem ec57982_10032_1_2101 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec57982_10032_1_223 (ec57982_10032_1_2081 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec57982_10032_1_223 (ec57982_10032_1_2081 m) d t :=
  fun (m : Nat) ↦ ec57982_10032_1_394 (ec57982_10032_1_2081 m)

private theorem ec57982_10032_1_2102 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec57982_10032_1_223 (ec57982_10032_1_2081 m) ec57982_10032_1_223 (ec57982_10032_1_2081 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_308 (ec57982_10032_1_2081 m)

private theorem ec57982_10032_1_2103 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1955 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2086 C m).1

private theorem ec57982_10032_1_2104 :
    ∀ (C m : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1924 C m) → @LE.le Real Real.instLE (ec57982_10032_1_1924 C m) (ec57982_10032_1_1931 C m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1931 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1924 C m) (ec57982_10032_1_1931 C m)

private theorem ec57982_10032_1_2106 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3602852213686272404) ec57982_10032_1_221 (ec57982_10032_1_2071 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3602852213686272404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3602852213686272404) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3602852213686272404) ec57982_10032_1_221 (ec57982_10032_1_2071 m) d t :=
  fun (m : Nat) ↦ ec57982_10032_1_305 (ec57982_10032_1_2071 m)

private theorem ec57982_10032_1_2108 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3602852213686272404) ec57982_10032_1_221 (ec57982_10032_1_2075 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3602852213686272404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3602852213686272404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3602852213686272404) ec57982_10032_1_221 (ec57982_10032_1_2075 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_221 d) :=
  fun (m : Nat) ↦ ec57982_10032_1_369 (ec57982_10032_1_2075 m)

private theorem ec57982_10032_1_2110 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3602852213686272404) ec57982_10032_1_221 (ec57982_10032_1_2075 m) ec57982_10032_1_221 (ec57982_10032_1_2075 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_389 (ec57982_10032_1_2075 m)

private theorem ec57982_10032_1_2111 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec57982_10032_1_223 (ec57982_10032_1_2081 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522141319172) ec57982_10032_1_223 (ec57982_10032_1_2081 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_223 d) :=
  fun (m : Nat) ↦ ec57982_10032_1_346 (ec57982_10032_1_2081 m)

private theorem ec57982_10032_1_2112 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2079 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2079 m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2079 m) (Nat.add k l) Bool.true :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2079 m)

private theorem ec57982_10032_1_2114 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec57982_10032_1_223 (ec57982_10032_1_2073 m) ec57982_10032_1_223 (ec57982_10032_1_2073 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_308 (ec57982_10032_1_2073 m)

private theorem ec57982_10032_1_2115 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1955 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2087 C m).1

private theorem ec57982_10032_1_2117 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec57982_10032_1_223 (ec57982_10032_1_2073 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522141319172) ec57982_10032_1_223 (ec57982_10032_1_2073 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_223 d) :=
  fun (m : Nat) ↦ ec57982_10032_1_346 (ec57982_10032_1_2073 m)

private theorem ec57982_10032_1_2119 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_10032_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1955 C m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2087 C m).2.1

private theorem ec57982_10032_1_2120 :
    ∀ (C m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57982_10032_1_1955 C m) ec57982_10032_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57982_10032_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1955 C m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2086 C m).2.1

private theorem ec57982_10032_1_2123 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec57982_10032_1_98 (ec57982_10032_1_2095 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec57982_10032_1_98 (ec57982_10032_1_2095 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_98 d) :=
  fun (m : Nat) ↦ ec57982_10032_1_204 (ec57982_10032_1_2095 m)

private theorem ec57982_10032_1_2125 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec57982_10032_1_378 (ec57982_10032_1_2065 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec57982_10032_1_378 (ec57982_10032_1_2065 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_378 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83888720) ec57982_10032_1_378 (ec57982_10032_1_2065 m)

private theorem ec57982_10032_1_2127 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LT.lt Real Real.instLT (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2018 C m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2018 C m)))))))))))))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)

private theorem ec57982_10032_1_2129 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2105 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2105 m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2105 m) (Nat.add k l) Bool.true :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2105 m)

private theorem ec57982_10032_1_2130 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec57982_10032_1_378 (ec57982_10032_1_2065 m) ec57982_10032_1_378 (ec57982_10032_1_2065 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83888720) ec57982_10032_1_378 (ec57982_10032_1_2065 m)

private theorem ec57982_10032_1_2131 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec57982_10032_1_378 (ec57982_10032_1_2065 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec57982_10032_1_378 (ec57982_10032_1_2065 m) d t :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83888720) ec57982_10032_1_378 (ec57982_10032_1_2065 m)

private theorem ec57982_10032_1_2133 :
    ∀ (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2113 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2113 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2113 m)

private theorem ec57982_10032_1_2134 :
    ∀ (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2105 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2105 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2105 m)

private theorem ec57982_10032_1_2135 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec57982_10032_1_98 (ec57982_10032_1_2095 m) ec57982_10032_1_98 (ec57982_10032_1_2095 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_242 (ec57982_10032_1_2095 m)

private theorem ec57982_10032_1_2136 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec57982_10032_1_378 (ec57982_10032_1_2065 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec57982_10032_1_378 (ec57982_10032_1_2065 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_378 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83888720) ec57982_10032_1_378 (ec57982_10032_1_2065 m)

private theorem ec57982_10032_1_2137 :
    ∀ (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2118 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2118 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2118 m)

private theorem ec57982_10032_1_2141 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2118 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2118 m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2118 m) (Nat.add k l) Bool.true :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2118 m)

private theorem ec57982_10032_1_2143 :
    ∀ (C m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LT.lt Real Real.instLT (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_2018 C m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_2018 C m)))))))))))))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)

private theorem ec57982_10032_1_2144 :
    ∀ (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2116 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2116 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2116 m)

private theorem ec57982_10032_1_2145 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec57982_10032_1_98 (ec57982_10032_1_2095 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec57982_10032_1_98 (ec57982_10032_1_2095 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_98 d) :=
  fun (m : Nat) ↦ ec57982_10032_1_197 (ec57982_10032_1_2095 m)

private theorem ec57982_10032_1_2146 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2143 C m).1

private theorem ec57982_10032_1_2147 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2127 C m).1

private theorem ec57982_10032_1_2150 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → ec57982_10032_1_1174 threshold (ec57982_10032_1_57 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ @id (ec57982_10032_1_1174 threshold (ec57982_10032_1_57 m)) (@ec57982_10032_1_136 (ec57982_10032_1_1247 threshold) (ec57982_10032_1_1308 threshold) m (ec57982_10032_1_1900 C threshold m genericMarker).2)

private theorem ec57982_10032_1_2152 :
    ∀ (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2142 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2142 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2142 m)

private theorem ec57982_10032_1_2153 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2142 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2142 m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2142 m) (Nat.add k l) Bool.true :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2142 m)

private theorem ec57982_10032_1_2164 :
    ∀ (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2142 m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2142 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2142 m)

private theorem ec57982_10032_1_2165 :
    ∀ (m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2142 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2142 m) (Nat.mul (Nat.succ n) k) s :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2142 m)

private theorem ec57982_10032_1_2166 :
    ∀ (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2142 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2142 m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2142 m) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2142 m)

private theorem ec57982_10032_1_2169 :
    ∀ (m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2105 m) ec57982_10032_1_151 ec57982_10032_1_325 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2105 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec57982_10032_1_151) (Nat.mul n ec57982_10032_1_325) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2105 m) ec57982_10032_1_151 ec57982_10032_1_325

private theorem ec57982_10032_1_2170 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec57982_10032_1_1012 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1059 (nat_lit 2) (ec57982_10032_1_57 m) (ec57982_10032_1_2083 C threshold m genericMarker)

private theorem ec57982_10032_1_2171 :
    ∀ (C m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2018 C m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2018 C m)))))))))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2127 C m).2.2.2.2

private theorem ec57982_10032_1_2175 :
    ∀ (C m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_1891 m) → @LE.le Real Real.instLE (ec57982_10032_1_1891 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57982_10032_1_2018 C m) → @LE.le Real Real.instLE (ec57982_10032_1_2018 C m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_2018 C m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_2018 C m)))))))))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2143 C m).2.2.2.2

private theorem ec57982_10032_1_2177 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_57 m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1895 m (ec57982_10032_1_2076 C threshold m genericMarker)

private theorem ec57982_10032_1_2179 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_57 m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1895 m (ec57982_10032_1_2069 C threshold m genericMarker)

private theorem ec57982_10032_1_2183 :
    ∀ (m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2118 m) ec57982_10032_1_151 ec57982_10032_1_325 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2118 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec57982_10032_1_151) (Nat.mul n ec57982_10032_1_325) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2118 m) ec57982_10032_1_151 ec57982_10032_1_325

private theorem ec57982_10032_1_2184 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec57982_10032_1_230 (ec57982_10032_1_2180 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec57982_10032_1_230 (ec57982_10032_1_2180 m) d t :=
  fun (m : Nat) ↦ ec57982_10032_1_309 (ec57982_10032_1_2180 m)

private theorem ec57982_10032_1_2186 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec57982_10032_1_230 (ec57982_10032_1_2180 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec57982_10032_1_230 (ec57982_10032_1_2180 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_230 d) :=
  fun (m : Nat) ↦ ec57982_10032_1_373 (ec57982_10032_1_2180 m)

private theorem ec57982_10032_1_2190 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec57982_10032_1_230 (ec57982_10032_1_2176 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec57982_10032_1_230 (ec57982_10032_1_2176 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_230 d) :=
  fun (m : Nat) ↦ ec57982_10032_1_355 (ec57982_10032_1_2176 m)

private theorem ec57982_10032_1_2191 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec57982_10032_1_230 (ec57982_10032_1_2176 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec57982_10032_1_230 (ec57982_10032_1_2176 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_230 d) :=
  fun (m : Nat) ↦ ec57982_10032_1_373 (ec57982_10032_1_2176 m)

private theorem ec57982_10032_1_2192 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec57982_10032_1_230 (ec57982_10032_1_2180 m) ec57982_10032_1_230 (ec57982_10032_1_2180 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_374 (ec57982_10032_1_2180 m)

private theorem ec57982_10032_1_2193 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec57982_10032_1_230 (ec57982_10032_1_2176 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec57982_10032_1_230 (ec57982_10032_1_2176 m) d t :=
  fun (m : Nat) ↦ ec57982_10032_1_309 (ec57982_10032_1_2176 m)

private theorem ec57982_10032_1_2200 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec57982_10032_1_230 (ec57982_10032_1_2176 m) ec57982_10032_1_230 (ec57982_10032_1_2176 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_374 (ec57982_10032_1_2176 m)

private theorem ec57982_10032_1_2201 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec57982_10032_1_230 (ec57982_10032_1_2180 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec57982_10032_1_230 (ec57982_10032_1_2180 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_230 d) :=
  fun (m : Nat) ↦ ec57982_10032_1_355 (ec57982_10032_1_2180 m)

private theorem ec57982_10032_1_2203 :
    ∀ (m : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_10032_1_1918 m) ec57982_10032_1_247 → @LE.le Real Real.instLE (ec57982_10032_1_2004 m) ec57982_10032_1_1052) → @LT.lt Real Real.instLT ec57982_10032_1_1052 (ec57982_10032_1_2004 m) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_10032_1_1918 m) ec57982_10032_1_247 → False :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_10032_1_1918 m) ec57982_10032_1_247) (ec57982_10032_1_2004 m) ec57982_10032_1_1052

private theorem ec57982_10032_1_2207 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2126 m) ec57982_10032_1_395 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2126 m) (Nat.mul (Nat.succ (nat_lit 99)) ec57982_10032_1_395) Bool.true :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2126 m) ec57982_10032_1_395 Bool.true (nat_lit 99)

private theorem ec57982_10032_1_2210 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2195 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2195 m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2195 m) (Nat.add k l) Bool.true :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2195 m)

private theorem ec57982_10032_1_2211 :
    ∀ (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2194 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2194 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2194 m)

private theorem ec57982_10032_1_2213 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2194 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2194 m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2194 m) (Nat.add k l) Bool.true :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2194 m)

private theorem ec57982_10032_1_2214 :
    ∀ (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2195 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2195 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2195 m)

private theorem ec57982_10032_1_2215 :
    ∀ (C m : Nat), @LE.le Real Real.instLE (ec57982_10032_1_1924 C m) (ec57982_10032_1_1931 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec57982_10032_1_1931 C m) (ec57982_10032_1_1924 C m) (ec57982_10032_1_1950 C m)

private theorem ec57982_10032_1_2219 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2126 m) ec57982_10032_1_547 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2126 m) ec57982_10032_1_750 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2126 m) (Nat.add ec57982_10032_1_547 ec57982_10032_1_750) (Bool.or Bool.true Bool.false) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2126 m) ec57982_10032_1_547 ec57982_10032_1_750 Bool.true Bool.false

private theorem ec57982_10032_1_2223 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_1945 m) ec57982_10032_1_110 (ec57982_10032_1_1887 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_1969 m ec57982_10032_1_110 ec57982_10032_1_261 (ec57982_10032_1_1887 m) (ec57982_10032_1_1966 m)

private theorem ec57982_10032_1_2227 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2018 C m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2171 C m).2.2.2.2.2.2.1

private theorem ec57982_10032_1_2228 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_2018 C m))) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2175 C m).2.2.2.2.2.2.1

private theorem ec57982_10032_1_2230 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_57 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1885 m (ec57982_10032_1_1060 (nat_lit 3) (ec57982_10032_1_57 m) (ec57982_10032_1_2083 C threshold m genericMarker))

private theorem ec57982_10032_1_2233 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_57 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1885 m (ec57982_10032_1_1894 m (ec57982_10032_1_2076 C threshold m genericMarker))

private theorem ec57982_10032_1_2234 :
    ∀ (m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2195 m) ec57982_10032_1_151 ec57982_10032_1_317 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2195 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec57982_10032_1_151) (Nat.mul n ec57982_10032_1_317) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2195 m) ec57982_10032_1_151 ec57982_10032_1_317

private theorem ec57982_10032_1_2236 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec57982_10032_1_1109 threshold) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_57 m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1159 threshold (nat_lit 2) (ec57982_10032_1_57 m) (ec57982_10032_1_2150 C threshold m genericMarker)

private theorem ec57982_10032_1_2237 :
    ∀ (m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2194 m) ec57982_10032_1_151 ec57982_10032_1_317 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2194 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec57982_10032_1_151) (Nat.mul n ec57982_10032_1_317) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2194 m) ec57982_10032_1_151 ec57982_10032_1_317

private theorem ec57982_10032_1_2243 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1892 m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1944 m (ec57982_10032_1_2177 C threshold m genericMarker)

private theorem ec57982_10032_1_2245 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec57982_10032_1_1012 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1893 m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1059 (nat_lit 1) (ec57982_10032_1_1893 m) (ec57982_10032_1_2170 C threshold m genericMarker)

private theorem ec57982_10032_1_2249 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1892 m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1944 m (ec57982_10032_1_2179 C threshold m genericMarker)

private theorem ec57982_10032_1_2250 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2248 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862732) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2248 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_335 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_480 (ec57982_10032_1_2248 C m)

private theorem ec57982_10032_1_2251 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2246 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161711328211763444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2246 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_173 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_304 (ec57982_10032_1_2246 C m)

private theorem ec57982_10032_1_2252 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2247 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161711328211763444) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2247 C m) d t :=
  fun (C m : Nat) ↦ ec57982_10032_1_316 (ec57982_10032_1_2247 C m)

private theorem ec57982_10032_1_2253 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2248 C m) ec57982_10032_1_335 (ec57982_10032_1_2248 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_494 (ec57982_10032_1_2248 C m)

private theorem ec57982_10032_1_2254 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2246 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161711328211763444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2246 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_173 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_381 (ec57982_10032_1_2246 C m)

private theorem ec57982_10032_1_2255 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2246 C m) ec57982_10032_1_173 (ec57982_10032_1_2246 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_349 (ec57982_10032_1_2246 C m)

private theorem ec57982_10032_1_2256 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2247 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161711328211763444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2247 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_173 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_304 (ec57982_10032_1_2247 C m)

private theorem ec57982_10032_1_2259 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2247 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161711328211763444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2247 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_173 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_381 (ec57982_10032_1_2247 C m)

private theorem ec57982_10032_1_2260 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2246 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161711328211763444) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2246 C m) d t :=
  fun (C m : Nat) ↦ ec57982_10032_1_316 (ec57982_10032_1_2246 C m)

private theorem ec57982_10032_1_2261 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2248 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862732) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2248 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_335 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_497 (ec57982_10032_1_2248 C m)

private theorem ec57982_10032_1_2263 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2247 C m) ec57982_10032_1_173 (ec57982_10032_1_2247 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_349 (ec57982_10032_1_2247 C m)

private theorem ec57982_10032_1_2269 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2248 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862732) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2248 C m) d t :=
  fun (C m : Nat) ↦ ec57982_10032_1_423 (ec57982_10032_1_2248 C m)

private theorem ec57982_10032_1_2272 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2265 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2265 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_237 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_321 (ec57982_10032_1_2265 C m)

private theorem ec57982_10032_1_2274 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2271 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2271 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2271 C m)

private theorem ec57982_10032_1_2276 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2265 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2265 C m) d t :=
  fun (C m : Nat) ↦ ec57982_10032_1_356 (ec57982_10032_1_2265 C m)

private theorem ec57982_10032_1_2277 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2265 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2265 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_237 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_313 (ec57982_10032_1_2265 C m)

private theorem ec57982_10032_1_2279 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 (ec57982_10032_1_2258 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 244) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 244) ec57982_10032_1_90 (ec57982_10032_1_2258 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_90 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_212 (ec57982_10032_1_2258 C m)

private theorem ec57982_10032_1_2282 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2265 C m) ec57982_10032_1_237 (ec57982_10032_1_2265 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_296 (ec57982_10032_1_2265 C m)

private theorem ec57982_10032_1_2283 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2270 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2270 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2270 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2270 C m)

private theorem ec57982_10032_1_2285 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 (ec57982_10032_1_2258 C m) ec57982_10032_1_90 (ec57982_10032_1_2258 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_227 (ec57982_10032_1_2258 C m)

private theorem ec57982_10032_1_2286 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 (ec57982_10032_1_2258 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 244) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 244) ec57982_10032_1_90 (ec57982_10032_1_2258 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_90 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_191 (ec57982_10032_1_2258 C m)

private theorem ec57982_10032_1_2288 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2266 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2266 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2266 C m)

private theorem ec57982_10032_1_2290 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2278 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_2278 C m)

private theorem ec57982_10032_1_2292 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2278 C m)

private theorem ec57982_10032_1_2294 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2289 C m) ec57982_10032_1_335 (ec57982_10032_1_2289 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_494 (ec57982_10032_1_2289 C m)

private theorem ec57982_10032_1_2297 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2289 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862732) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2289 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_335 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_497 (ec57982_10032_1_2289 C m)

private theorem ec57982_10032_1_2298 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2289 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862732) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2289 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_335 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_480 (ec57982_10032_1_2289 C m)

private theorem ec57982_10032_1_2299 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_57 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1157 threshold (ec57982_10032_1_57 m) (ec57982_10032_1_1872 threshold) (ec57982_10032_1_1152 threshold (nat_lit 3) (ec57982_10032_1_57 m) (ec57982_10032_1_2150 C threshold m genericMarker))

private theorem ec57982_10032_1_2302 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2289 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862732) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2289 C m) d t :=
  fun (C m : Nat) ↦ ec57982_10032_1_423 (ec57982_10032_1_2289 C m)

private theorem ec57982_10032_1_2305 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec57982_10032_1_1109 threshold) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1892 m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1159 threshold (nat_lit 1) (ec57982_10032_1_1892 m) (ec57982_10032_1_2236 C threshold m genericMarker)

private theorem ec57982_10032_1_2306 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2303 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2303 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2303 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2303 C m)

private theorem ec57982_10032_1_2311 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1893 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1061 (ec57982_10032_1_1893 m) ec57982_10032_1_1871 (ec57982_10032_1_1060 (nat_lit 2) (ec57982_10032_1_1893 m) (ec57982_10032_1_2170 C threshold m genericMarker))

private theorem ec57982_10032_1_2312 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) ec57982_10032_1_555 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) ec57982_10032_1_1140 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) (Nat.add ec57982_10032_1_555 ec57982_10032_1_1140) (Bool.or Bool.false Bool.false) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2292 C m ec57982_10032_1_555 ec57982_10032_1_1140 Bool.false Bool.false

private theorem ec57982_10032_1_2314 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) ec57982_10032_1_651 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) ec57982_10032_1_1329 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) (Nat.add ec57982_10032_1_651 ec57982_10032_1_1329) (Bool.or Bool.true Bool.false) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2292 C m ec57982_10032_1_651 ec57982_10032_1_1329 Bool.true Bool.false

private theorem ec57982_10032_1_2316 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829630672900) ec57982_10032_1_86 (ec57982_10032_1_2030 C m) ec57982_10032_1_66 ec57982_10032_1_467 :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 377786436281829630672900) ec57982_10032_1_86 (ec57982_10032_1_2030 C m) ec57982_10032_1_66 (ec57982_10032_1_1901 C m) ec57982_10032_1_467 (ec57982_10032_1_2058 C m)

private theorem ec57982_10032_1_2318 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_1945 m) ec57982_10032_1_19 ec57982_10032_1_481 :=
  fun (m : Nat) ↦ ec57982_10032_1_1969 m ec57982_10032_1_19 (ec57982_10032_1_57 m) ec57982_10032_1_481 (ec57982_10032_1_2223 m)

private theorem ec57982_10032_1_2322 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388616) ec57982_10032_1_174 (ec57982_10032_1_2039 m) ec57982_10032_1_127 (ec57982_10032_1_1925 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_2067 m ec57982_10032_1_127 ec57982_10032_1_788 (ec57982_10032_1_1925 m) (ec57982_10032_1_2070 m)

private theorem ec57982_10032_1_2324 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1892 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1926 m (ec57982_10032_1_1947 m (ec57982_10032_1_1922 m (ec57982_10032_1_2177 C threshold m genericMarker)))

private theorem ec57982_10032_1_2326 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1893 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1928 m (ec57982_10032_1_2311 C threshold m genericMarker)

private theorem ec57982_10032_1_2327 :
    ∀ (C m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) :=
  fun (C m : Nat) ↦ (ec57982_10032_1_2175 C m).1 (ec57982_10032_1_1951 m) (ec57982_10032_1_2055 C m)

private theorem ec57982_10032_1_2341 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2337 C m) ec57982_10032_1_237 (ec57982_10032_1_2337 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_296 (ec57982_10032_1_2337 C m)

private theorem ec57982_10032_1_2342 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2337 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2337 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_237 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_313 (ec57982_10032_1_2337 C m)

private theorem ec57982_10032_1_2345 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2337 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2337 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_237 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_321 (ec57982_10032_1_2337 C m)

private theorem ec57982_10032_1_2347 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1918 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1061 (ec57982_10032_1_1918 m) ec57982_10032_1_1871 (ec57982_10032_1_1060 (nat_lit 1) (ec57982_10032_1_1918 m) (ec57982_10032_1_2245 C threshold m genericMarker))

private theorem ec57982_10032_1_2351 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2337 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2337 C m) d t :=
  fun (C m : Nat) ↦ ec57982_10032_1_356 (ec57982_10032_1_2337 C m)

private theorem ec57982_10032_1_2352 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m) ec57982_10032_1_220 (ec57982_10032_1_2334 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m)

private theorem ec57982_10032_1_2353 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2343 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_2343 C m)

private theorem ec57982_10032_1_2356 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_220 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m)

private theorem ec57982_10032_1_2358 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m)

private theorem ec57982_10032_1_2359 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec57982_10032_1_378 (ec57982_10032_1_2065 m) ec57982_10032_1_226 ec57982_10032_1_1356 :=
  fun (m : Nat) ↦ ec57982_10032_1_2131 m ec57982_10032_1_226 (ec57982_10032_1_2004 m) ec57982_10032_1_1356 (ec57982_10032_1_2130 m)

private theorem ec57982_10032_1_2360 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2343 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2343 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2343 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2343 C m)

private theorem ec57982_10032_1_2361 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829635129348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829635129348) ec57982_10032_1_176 (ec57982_10032_1_2336 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635129348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 377786436281829635129348) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829635129348) ec57982_10032_1_176 (ec57982_10032_1_2336 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 377786436281829635129348) ec57982_10032_1_176 (ec57982_10032_1_2336 C m)

private theorem ec57982_10032_1_2362 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829635129348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829635129348) ec57982_10032_1_176 (ec57982_10032_1_2336 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635129348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 377786436281829635129348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 377786436281829635129348) ec57982_10032_1_176 (ec57982_10032_1_2336 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_176 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 377786436281829635129348) ec57982_10032_1_176 (ec57982_10032_1_2336 C m)

private theorem ec57982_10032_1_2363 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829635129348) ec57982_10032_1_176 (ec57982_10032_1_2336 C m) ec57982_10032_1_176 (ec57982_10032_1_2336 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 377786436281829635129348) ec57982_10032_1_176 (ec57982_10032_1_2336 C m)

private theorem ec57982_10032_1_2364 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_220 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m)

private theorem ec57982_10032_1_2366 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829635129348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829635129348) ec57982_10032_1_176 (ec57982_10032_1_2336 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635129348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 377786436281829635129348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 377786436281829635129348) ec57982_10032_1_176 (ec57982_10032_1_2336 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_176 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 377786436281829635129348) ec57982_10032_1_176 (ec57982_10032_1_2336 C m)

private theorem ec57982_10032_1_2368 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec57982_10032_1_223 (ec57982_10032_1_2081 m) ec57982_10032_1_85 (ec57982_10032_1_1930 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_2101 m ec57982_10032_1_85 (ec57982_10032_1_1936 m) (ec57982_10032_1_1930 m) (ec57982_10032_1_2102 m)

private theorem ec57982_10032_1_2370 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3602852213686272404) ec57982_10032_1_221 (ec57982_10032_1_2075 m) ec57982_10032_1_139 (ec57982_10032_1_1946 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_2092 m ec57982_10032_1_139 (ec57982_10032_1_1929 m) (ec57982_10032_1_1946 m) (ec57982_10032_1_2110 m)

private theorem ec57982_10032_1_2372 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2367 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2367 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2367 C m)

private theorem ec57982_10032_1_2373 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2355 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2355 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2355 C m)

private theorem ec57982_10032_1_2374 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2367 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2367 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2367 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2367 C m)

private theorem ec57982_10032_1_2375 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2367 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2367 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2367 C m)

private theorem ec57982_10032_1_2376 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec57982_10032_1_223 (ec57982_10032_1_2073 m) ec57982_10032_1_85 (ec57982_10032_1_1934 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_2096 m ec57982_10032_1_85 (ec57982_10032_1_1918 m) (ec57982_10032_1_1934 m) (ec57982_10032_1_2114 m)

private theorem ec57982_10032_1_2377 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2355 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2355 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2355 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2355 C m)

private theorem ec57982_10032_1_2378 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3602852213686272404) ec57982_10032_1_221 (ec57982_10032_1_2071 m) ec57982_10032_1_139 (ec57982_10032_1_1919 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_2106 m ec57982_10032_1_139 (ec57982_10032_1_1941 m) (ec57982_10032_1_1919 m) (ec57982_10032_1_2088 m)

private theorem ec57982_10032_1_2380 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1892 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1926 m (ec57982_10032_1_1157 threshold (ec57982_10032_1_1892 m) (ec57982_10032_1_1872 threshold) (ec57982_10032_1_1152 threshold (nat_lit 2) (ec57982_10032_1_1892 m) (ec57982_10032_1_2236 C threshold m genericMarker)))

private theorem ec57982_10032_1_2382 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1893 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1893 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1971 m (ec57982_10032_1_2326 C threshold m genericMarker)

private theorem ec57982_10032_1_2386 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2355 C m) ec57982_10032_1_151 ec57982_10032_1_384 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2355 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec57982_10032_1_151) (Nat.mul n ec57982_10032_1_384) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2355 C m) ec57982_10032_1_151 ec57982_10032_1_384

private theorem ec57982_10032_1_2387 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec57982_10032_1_98 (ec57982_10032_1_2095 m) ec57982_10032_1_8 (ec57982_10032_1_1958 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_215 (ec57982_10032_1_2095 m) ec57982_10032_1_8 (ec57982_10032_1_1941 m) (ec57982_10032_1_1958 m) (ec57982_10032_1_2135 m)

private theorem ec57982_10032_1_2390 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2048 C m (ec57982_10032_1_2326 C threshold m genericMarker)

private theorem ec57982_10032_1_2393 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829635653632) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635653632) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 377786436281829635653632) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m)

private theorem ec57982_10032_1_2394 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829635653632) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635653632) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 377786436281829635653632) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_380 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m)

private theorem ec57982_10032_1_2396 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5764563541898035212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5764563541898035212) ec57982_10032_1_300 (ec57982_10032_1_2385 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5764563541898035212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5764563541898035212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5764563541898035212) ec57982_10032_1_300 (ec57982_10032_1_2385 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_300 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5764563541898035212) ec57982_10032_1_300 (ec57982_10032_1_2385 C m)

private theorem ec57982_10032_1_2397 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5764563541898035212) ec57982_10032_1_300 (ec57982_10032_1_2385 C m) ec57982_10032_1_300 (ec57982_10032_1_2385 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5764563541898035212) ec57982_10032_1_300 (ec57982_10032_1_2385 C m)

private theorem ec57982_10032_1_2398 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m) ec57982_10032_1_380 (ec57982_10032_1_2383 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m)

private theorem ec57982_10032_1_2399 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5764563541898035212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5764563541898035212) ec57982_10032_1_300 (ec57982_10032_1_2385 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5764563541898035212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5764563541898035212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5764563541898035212) ec57982_10032_1_300 (ec57982_10032_1_2385 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_300 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5764563541898035212) ec57982_10032_1_300 (ec57982_10032_1_2385 C m)

private theorem ec57982_10032_1_2400 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829635653632) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635653632) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 377786436281829635653632) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_380 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m)

private theorem ec57982_10032_1_2401 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5764563541898035212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5764563541898035212) ec57982_10032_1_300 (ec57982_10032_1_2385 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5764563541898035212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5764563541898035212) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5764563541898035212) ec57982_10032_1_300 (ec57982_10032_1_2385 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5764563541898035212) ec57982_10032_1_300 (ec57982_10032_1_2385 C m)

private theorem ec57982_10032_1_2404 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2403 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2403 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2403 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2403 C m)

private theorem ec57982_10032_1_2406 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2402 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2402 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2402 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2402 C m)

private theorem ec57982_10032_1_2407 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2403 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2403 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2403 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2403 C m)

private theorem ec57982_10032_1_2408 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2402 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2402 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2402 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2402 C m)

private theorem ec57982_10032_1_2409 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2402 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2402 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2402 C m)

private theorem ec57982_10032_1_2410 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 377786436281829630672900) ec57982_10032_1_86 (ec57982_10032_1_2030 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_86 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2064 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 377786436281829630672900)) (ec57982_10032_1_2316 C m)

private theorem ec57982_10032_1_2412 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2402 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2402 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2402 C m)

private theorem ec57982_10032_1_2414 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2403 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_10032_1_151) ec57982_10032_1_534 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2403 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec57982_10032_1_151)) (Nat.mul n ec57982_10032_1_534) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2403 C m) ec57982_10032_1_151 ec57982_10032_1_534

private theorem ec57982_10032_1_2417 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2402 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_10032_1_151) ec57982_10032_1_465 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2402 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec57982_10032_1_151)) (Nat.mul n ec57982_10032_1_465) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2412 C m ec57982_10032_1_151 ec57982_10032_1_465

private theorem ec57982_10032_1_2420 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388616) ec57982_10032_1_174 (ec57982_10032_1_2039 m) ec57982_10032_1_28 ec57982_10032_1_427 :=
  fun (m : Nat) ↦ ec57982_10032_1_2067 m ec57982_10032_1_28 (ec57982_10032_1_57 m) ec57982_10032_1_427 (ec57982_10032_1_2322 m)

private theorem ec57982_10032_1_2421 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT ec57982_10032_1_245 (ec57982_10032_1_2004 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_1213 (ec57982_10032_1_2004 m) ec57982_10032_1_1873 (ec57982_10032_1_1060 (nat_lit 0) (ec57982_10032_1_2004 m) (ec57982_10032_1_1059 (nat_lit 0) (ec57982_10032_1_1918 m) (ec57982_10032_1_2245 C threshold m genericMarker)))

private theorem ec57982_10032_1_2422 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178147457411109320720384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178147457411109320720384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_641 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m)

private theorem ec57982_10032_1_2423 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178147457411109320720384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178147457411109320720384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_641 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m)

private theorem ec57982_10032_1_2426 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m) ec57982_10032_1_641 (ec57982_10032_1_2416 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m)

private theorem ec57982_10032_1_2427 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178147457411109320720384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178147457411109320720384) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m)

private theorem ec57982_10032_1_2428 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_2099 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_2099 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (C m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec57982_10032_1_2099 C m)).2.1 (ec57982_10032_1_2327 C m)

private theorem ec57982_10032_1_2429 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2424 C m)

private theorem ec57982_10032_1_2430 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec57982_10032_1_230 (ec57982_10032_1_2176 m) ec57982_10032_1_106 (ec57982_10032_1_1982 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_2193 m ec57982_10032_1_106 (ec57982_10032_1_2006 m) (ec57982_10032_1_1982 m) (ec57982_10032_1_2200 m)

private theorem ec57982_10032_1_2433 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2424 C m)

private theorem ec57982_10032_1_2435 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2424 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2424 C m)

private theorem ec57982_10032_1_2436 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_10032_1_2424 C m)

private theorem ec57982_10032_1_2437 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2424 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2424 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2424 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2424 C m)

private theorem ec57982_10032_1_2438 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_10032_1_2424 C m)

private theorem ec57982_10032_1_2439 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2424 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2424 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2424 C m)

private theorem ec57982_10032_1_2440 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec57982_10032_1_230 (ec57982_10032_1_2180 m) ec57982_10032_1_106 (ec57982_10032_1_1999 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_2184 m ec57982_10032_1_106 (ec57982_10032_1_2004 m) (ec57982_10032_1_1999 m) (ec57982_10032_1_2192 m)

private theorem ec57982_10032_1_2442 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_10032_1_151) ec57982_10032_1_705 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec57982_10032_1_151)) (Nat.mul n ec57982_10032_1_705) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2433 C m ec57982_10032_1_151 ec57982_10032_1_705

private theorem ec57982_10032_1_2445 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1918 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1918 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec57982_10032_1_1918 m)).2.1 (ec57982_10032_1_1981 m (ec57982_10032_1_2347 C threshold m genericMarker))

private theorem ec57982_10032_1_2447 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2014 C m (ec57982_10032_1_2230 C threshold m genericMarker) (ec57982_10032_1_1933 C m (ec57982_10032_1_2230 C threshold m genericMarker))

private theorem ec57982_10032_1_2448 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2016 C m (ec57982_10032_1_2233 C threshold m genericMarker) (ec57982_10032_1_1938 C m (ec57982_10032_1_2233 C threshold m genericMarker))

private theorem ec57982_10032_1_2453 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec57982_10032_1_378 (ec57982_10032_1_2065 m) ec57982_10032_1_126 ec57982_10032_1_860 :=
  fun (m : Nat) ↦ ec57982_10032_1_2131 m ec57982_10032_1_126 ec57982_10032_1_802 ec57982_10032_1_860 (ec57982_10032_1_2359 m)

private theorem ec57982_10032_1_2456 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3602852213686272404) ec57982_10032_1_221 (ec57982_10032_1_2075 m) ec57982_10032_1_25 ec57982_10032_1_436 :=
  fun (m : Nat) ↦ ec57982_10032_1_2092 m ec57982_10032_1_25 (ec57982_10032_1_1892 m) ec57982_10032_1_436 (ec57982_10032_1_2370 m)

private theorem ec57982_10032_1_2457 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec57982_10032_1_223 (ec57982_10032_1_2081 m) ec57982_10032_1_22 ec57982_10032_1_491 :=
  fun (m : Nat) ↦ ec57982_10032_1_2101 m ec57982_10032_1_22 (ec57982_10032_1_1892 m) ec57982_10032_1_491 (ec57982_10032_1_2368 m)

private theorem ec57982_10032_1_2458 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3602852213686272404) ec57982_10032_1_221 (ec57982_10032_1_2071 m) ec57982_10032_1_25 ec57982_10032_1_436 :=
  fun (m : Nat) ↦ ec57982_10032_1_2106 m ec57982_10032_1_25 (ec57982_10032_1_1893 m) ec57982_10032_1_436 (ec57982_10032_1_2378 m)

private theorem ec57982_10032_1_2459 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec57982_10032_1_223 (ec57982_10032_1_2073 m) ec57982_10032_1_22 ec57982_10032_1_491 :=
  fun (m : Nat) ↦ ec57982_10032_1_2096 m ec57982_10032_1_22 (ec57982_10032_1_1893 m) ec57982_10032_1_491 (ec57982_10032_1_2376 m)

private theorem ec57982_10032_1_2479 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2016 C m (ec57982_10032_1_2299 C threshold m genericMarker) (ec57982_10032_1_1938 C m (ec57982_10032_1_2299 C threshold m genericMarker))

private theorem ec57982_10032_1_2483 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1889 C m))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2085 C m (ec57982_10032_1_2447 C threshold m genericMarker)

private theorem ec57982_10032_1_2489 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2246 C m) ec57982_10032_1_108 (ec57982_10032_1_2051 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2260 C m ec57982_10032_1_108 (ec57982_10032_1_2049 C m) (ec57982_10032_1_2051 C m) (ec57982_10032_1_2255 C m)

private theorem ec57982_10032_1_2490 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2247 C m) ec57982_10032_1_108 (ec57982_10032_1_2045 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2252 C m ec57982_10032_1_108 (ec57982_10032_1_2052 C m) (ec57982_10032_1_2045 C m) (ec57982_10032_1_2263 C m)

private theorem ec57982_10032_1_2493 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2248 C m) ec57982_10032_1_216 (ec57982_10032_1_2202 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2269 C m ec57982_10032_1_216 (ec57982_10032_1_1893 m) (ec57982_10032_1_2202 C m) (ec57982_10032_1_2253 C m)

private theorem ec57982_10032_1_2498 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5404322988844646812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5404322988844646812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_757 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m)

private theorem ec57982_10032_1_2499 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m)

private theorem ec57982_10032_1_2502 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5404322988844646812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5404322988844646812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_757 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m)

private theorem ec57982_10032_1_2503 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5404322988844646812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5404322988844646812) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m)

private theorem ec57982_10032_1_2504 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2501 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2501 C m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2501 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2501 C m)

private theorem ec57982_10032_1_2505 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2265 C m) ec57982_10032_1_110 (ec57982_10032_1_2208 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2276 C m ec57982_10032_1_110 (ec57982_10032_1_1893 m) (ec57982_10032_1_2208 C m) (ec57982_10032_1_2282 C m)

private theorem ec57982_10032_1_2506 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2501 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2501 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2501 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2501 C m)

private theorem ec57982_10032_1_2507 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 (ec57982_10032_1_2258 C m) ec57982_10032_1_23 (ec57982_10032_1_2063 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_175 (ec57982_10032_1_2258 C m) ec57982_10032_1_23 (ec57982_10032_1_2052 C m) (ec57982_10032_1_2063 C m) (ec57982_10032_1_2285 C m)

private theorem ec57982_10032_1_2508 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2501 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2501 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2501 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2501 C m)

private theorem ec57982_10032_1_2509 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2501 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2501 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2501 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_10032_1_2501 C m)

private theorem ec57982_10032_1_2510 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2501 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2501 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2501 C m)

private theorem ec57982_10032_1_2512 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2501 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2501 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2501 C m)

private theorem ec57982_10032_1_2513 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec57982_10032_1_378 (ec57982_10032_1_2065 m) ec57982_10032_1_62 ec57982_10032_1_519 :=
  fun (m : Nat) ↦ ec57982_10032_1_2131 m ec57982_10032_1_62 ec57982_10032_1_274 ec57982_10032_1_519 (ec57982_10032_1_2453 m)

private theorem ec57982_10032_1_2516 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec57982_10032_1_230 (ec57982_10032_1_2176 m) ec57982_10032_1_26 ec57982_10032_1_469 :=
  fun (m : Nat) ↦ ec57982_10032_1_2193 m ec57982_10032_1_26 (ec57982_10032_1_1936 m) ec57982_10032_1_469 (ec57982_10032_1_2430 m)

private theorem ec57982_10032_1_2517 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec57982_10032_1_230 (ec57982_10032_1_2180 m) ec57982_10032_1_26 ec57982_10032_1_469 :=
  fun (m : Nat) ↦ ec57982_10032_1_2184 m ec57982_10032_1_26 (ec57982_10032_1_1918 m) ec57982_10032_1_469 (ec57982_10032_1_2440 m)

private theorem ec57982_10032_1_2519 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522141319172) ec57982_10032_1_223 (ec57982_10032_1_2081 m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_223 (nat_lit 1)) :=
  fun (m : Nat) ↦ ec57982_10032_1_2089 m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522141319172)) (ec57982_10032_1_2457 m)

private theorem ec57982_10032_1_2520 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522141319172) ec57982_10032_1_223 (ec57982_10032_1_2073 m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_223 (nat_lit 1)) :=
  fun (m : Nat) ↦ ec57982_10032_1_2090 m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522141319172)) (ec57982_10032_1_2459 m)

private theorem ec57982_10032_1_2521 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1931 C m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2104 C m (ec57982_10032_1_2390 C threshold m genericMarker) (ec57982_10032_1_2215 C m)

private theorem ec57982_10032_1_2522 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2289 C m) ec57982_10032_1_216 (ec57982_10032_1_2232 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2302 C m ec57982_10032_1_216 (ec57982_10032_1_1892 m) (ec57982_10032_1_2232 C m) (ec57982_10032_1_2294 C m)

private theorem ec57982_10032_1_2543 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec57982_10032_1_98 (ec57982_10032_1_2095 m)) ec57982_10032_1_1066 Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1941 m) :=
  fun (m : Nat) ↦ ec57982_10032_1_199 (ec57982_10032_1_2095 m) ec57982_10032_1_1066 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1941 m) (nat_lit 0) ec57982_10032_1_367 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec57982_10032_1_2126 m)) (ec57982_10032_1_2123 m ec57982_10032_1_8 (ec57982_10032_1_1941 m) (ec57982_10032_1_1958 m) (ec57982_10032_1_2135 m)) (nat_lit 0) (@Eq.refl Bool Bool.true)

private theorem ec57982_10032_1_2549 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec57982_10032_1_378 (ec57982_10032_1_2065 m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_378 (nat_lit 1)) :=
  fun (m : Nat) ↦ ec57982_10032_1_2136 m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec57982_10032_1_2513 m)

private theorem ec57982_10032_1_2593 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec57982_10032_1_230 (ec57982_10032_1_2176 m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_230 (nat_lit 1)) :=
  fun (m : Nat) ↦ ec57982_10032_1_2190 m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 549756076036)) (ec57982_10032_1_2516 m)

private theorem ec57982_10032_1_2594 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec57982_10032_1_230 (ec57982_10032_1_2180 m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_230 (nat_lit 1)) :=
  fun (m : Nat) ↦ ec57982_10032_1_2201 m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 549756076036)) (ec57982_10032_1_2517 m)

private theorem ec57982_10032_1_2600 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1893 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2126 m) (Nat.add (nat_lit 0) ec57982_10032_1_225) Bool.true :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2126 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1893 m) (nat_lit 0) ec57982_10032_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_2126 m)) (ec57982_10032_1_2145 m (nat_lit 1) (ec57982_10032_1_1893 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec57982_10032_1_2387 m))

private theorem ec57982_10032_1_2601 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2247 C m) ec57982_10032_1_37 ec57982_10032_1_456 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2252 C m ec57982_10032_1_37 (ec57982_10032_1_2026 C m) ec57982_10032_1_456 (ec57982_10032_1_2490 C m)

private theorem ec57982_10032_1_2602 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2246 C m) ec57982_10032_1_37 ec57982_10032_1_456 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2260 C m ec57982_10032_1_37 (ec57982_10032_1_2019 C m) ec57982_10032_1_456 (ec57982_10032_1_2489 C m)

private theorem ec57982_10032_1_2608 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2248 C m) ec57982_10032_1_104 (ec57982_10032_1_2053 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2269 C m ec57982_10032_1_104 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2053 C m) (ec57982_10032_1_2493 C m)

private theorem ec57982_10032_1_2610 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m) ec57982_10032_1_119 (ec57982_10032_1_2188 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2358 C m ec57982_10032_1_119 (ec57982_10032_1_2151 C m) (ec57982_10032_1_2188 C m) (ec57982_10032_1_2352 C m)

private theorem ec57982_10032_1_2612 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829635129348) ec57982_10032_1_176 (ec57982_10032_1_2336 C m) ec57982_10032_1_133 (ec57982_10032_1_2197 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2361 C m ec57982_10032_1_133 (ec57982_10032_1_2148 C m) (ec57982_10032_1_2197 C m) (ec57982_10032_1_2363 C m)

private theorem ec57982_10032_1_2613 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2147 C m (ec57982_10032_1_2027 m (ec57982_10032_1_2230 C threshold m genericMarker)) (ec57982_10032_1_2115 C m (ec57982_10032_1_2447 C threshold m genericMarker))

private theorem ec57982_10032_1_2615 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2337 C m) ec57982_10032_1_110 (ec57982_10032_1_2291 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2351 C m ec57982_10032_1_110 (ec57982_10032_1_2052 C m) (ec57982_10032_1_2291 C m) (ec57982_10032_1_2341 C m)

private theorem ec57982_10032_1_2618 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2265 C m) ec57982_10032_1_19 (ec57982_10032_1_2066 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2276 C m ec57982_10032_1_19 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2066 C m) (ec57982_10032_1_2505 C m)

private theorem ec57982_10032_1_2624 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 909112216350201139450348900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 909112216350201139450348900) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) d t :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m)

private theorem ec57982_10032_1_2625 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 909112216350201139450348900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 909112216350201139450348900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_1002 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m)

private theorem ec57982_10032_1_2626 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 909112216350201139450348900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 909112216350201139450348900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_1002 d) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m)

private theorem ec57982_10032_1_2628 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2289 C m) ec57982_10032_1_104 (ec57982_10032_1_2107 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2302 C m ec57982_10032_1_104 (ec57982_10032_1_1935 C m) (ec57982_10032_1_2107 C m) (ec57982_10032_1_2522 C m)

private theorem ec57982_10032_1_2629 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m)

private theorem ec57982_10032_1_2630 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2627 C m)

private theorem ec57982_10032_1_2631 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2627 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2627 C m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2627 C m)

private theorem ec57982_10032_1_2632 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2627 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2627 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2627 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_10032_1_2627 C m)

private theorem ec57982_10032_1_2633 :
    ∀ (C : Nat) (threshold : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 594211596649183559567831728128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 594211596649183559567831728128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_983 d) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m)

private theorem ec57982_10032_1_2634 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2627 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2627 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2627 C m)

private theorem ec57982_10032_1_2635 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2627 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_2627 C m)

private theorem ec57982_10032_1_2636 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m)

private theorem ec57982_10032_1_2637 :
    ∀ (C : Nat) (threshold : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 594211596649183559567831728128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 594211596649183559567831728128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_983 d) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m)

private theorem ec57982_10032_1_2638 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2627 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2627 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2627 C m)

private theorem ec57982_10032_1_2639 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2627 C m)

private theorem ec57982_10032_1_2640 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2627 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2627 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2627 C m)

private theorem ec57982_10032_1_2641 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2627 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2627 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2627 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_10032_1_2627 C m)

private theorem ec57982_10032_1_2642 :
    ∀ (C : Nat) (threshold : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 594211596649183559567831728128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 594211596649183559567831728128) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) d t :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m)

private theorem ec57982_10032_1_2644 :
    ∀ (C : Nat) (threshold : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2643 C threshold m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2643 C threshold m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) (Nat.add k l) Bool.true :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2643 C threshold m)

private theorem ec57982_10032_1_2645 :
    ∀ (C : Nat) (threshold : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2643 C threshold m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2643 C threshold m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) (Nat.add k l) Bool.false :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_2643 C threshold m)

private theorem ec57982_10032_1_2646 :
    ∀ (C : Nat) (threshold : Real) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2643 C threshold m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2643 C threshold m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2643 C threshold m)

private theorem ec57982_10032_1_2647 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2643 C threshold m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_2643 C threshold m)

private theorem ec57982_10032_1_2648 :
    ∀ (C : Nat) (threshold : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2643 C threshold m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2643 C threshold m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) (Nat.add k l) Bool.false :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2643 C threshold m)

private theorem ec57982_10032_1_2649 :
    ∀ (C : Nat) (threshold : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2643 C threshold m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2643 C threshold m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2643 C threshold m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_10032_1_2643 C threshold m)

private theorem ec57982_10032_1_2650 :
    ∀ (C : Nat) (threshold : Real) (m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) (Nat.mul (Nat.succ n) k) s :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2643 C threshold m)

private theorem ec57982_10032_1_2651 :
    ∀ (C : Nat) (threshold : Real) (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) (Nat.add k l) (Bool.or s t) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2643 C threshold m)

private theorem ec57982_10032_1_2652 :
    ∀ (C : Nat) (threshold : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2643 C threshold m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2643 C threshold m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2643 C threshold m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_10032_1_2643 C threshold m)

private theorem ec57982_10032_1_2655 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m) ec57982_10032_1_218 (ec57982_10032_1_2309 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2393 C m ec57982_10032_1_218 (ec57982_10032_1_2049 C m) (ec57982_10032_1_2309 C m) (ec57982_10032_1_2398 C m)

private theorem ec57982_10032_1_2656 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5764563541898035212) ec57982_10032_1_300 (ec57982_10032_1_2385 C m) ec57982_10032_1_181 (ec57982_10032_1_2310 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2401 C m ec57982_10032_1_181 (ec57982_10032_1_2052 C m) (ec57982_10032_1_2310 C m) (ec57982_10032_1_2397 C m)

private theorem ec57982_10032_1_2657 :
    ∀ (C m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1893 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) (Nat.add (nat_lit 0) ec57982_10032_1_577) Bool.true :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2278 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1893 m) (nat_lit 0) ec57982_10032_1_577 (ec57982_10032_1_2290 C m) (ec57982_10032_1_2272 C m ec57982_10032_1_110 (ec57982_10032_1_1893 m) (ec57982_10032_1_2208 C m) (ec57982_10032_1_2282 C m))

private theorem ec57982_10032_1_2658 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1891 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2018 C m))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2227 C m (ec57982_10032_1_2613 C threshold m genericMarker)

private theorem ec57982_10032_1_2674 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2248 C m) ec57982_10032_1_12 ec57982_10032_1_498 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2269 C m ec57982_10032_1_12 (ec57982_10032_1_2026 C m) ec57982_10032_1_498 (ec57982_10032_1_2608 C m)

private theorem ec57982_10032_1_2676 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m) ec57982_10032_1_572 (ec57982_10032_1_2339 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2427 C m ec57982_10032_1_572 (ec57982_10032_1_2000 C m) (ec57982_10032_1_2339 C m) (ec57982_10032_1_2426 C m)

private theorem ec57982_10032_1_2692 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2289 C m) ec57982_10032_1_12 (ec57982_10032_1_2057 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2302 C m ec57982_10032_1_12 ec57982_10032_1_151 (ec57982_10032_1_2057 C m) (ec57982_10032_1_2628 C m)

private theorem ec57982_10032_1_2695 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829635129348) ec57982_10032_1_176 (ec57982_10032_1_2336 C m) ec57982_10032_1_51 ec57982_10032_1_500 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2361 C m ec57982_10032_1_51 (ec57982_10032_1_2099 C m) ec57982_10032_1_500 (ec57982_10032_1_2612 C m)

private theorem ec57982_10032_1_2696 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m) ec57982_10032_1_41 ec57982_10032_1_452 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2358 C m ec57982_10032_1_41 (ec57982_10032_1_2099 C m) ec57982_10032_1_452 (ec57982_10032_1_2610 C m)

private theorem ec57982_10032_1_2697 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2126 m) (Nat.add ec57982_10032_1_299 ec57982_10032_1_302) Bool.false :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2126 m) (ec57982_10032_1_1939 m) (ec57982_10032_1_1941 m) ec57982_10032_1_299 ec57982_10032_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2126 m) (ec57982_10032_1_1893 m) ec57982_10032_1_182 (nat_lit 100) (ec57982_10032_1_2123 m (nat_lit 1) (ec57982_10032_1_1893 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec57982_10032_1_2387 m))) (ec57982_10032_1_2145 m ec57982_10032_1_8 (ec57982_10032_1_1941 m) (ec57982_10032_1_1958 m) (ec57982_10032_1_2135 m)) (ec57982_10032_1_2033 m)

private theorem ec57982_10032_1_2698 :
    ∀ (C m : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1931 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) (Nat.add (nat_lit 0) ec57982_10032_1_435) Bool.false :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_2278 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1931 C m) (nat_lit 0) ec57982_10032_1_435 (ec57982_10032_1_2290 C m) (ec57982_10032_1_2272 C m ec57982_10032_1_19 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2066 C m) (ec57982_10032_1_2505 C m))

private theorem ec57982_10032_1_2699 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2337 C m) ec57982_10032_1_19 (ec57982_10032_1_2209 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2351 C m ec57982_10032_1_19 (ec57982_10032_1_1941 m) (ec57982_10032_1_2209 C m) (ec57982_10032_1_2615 C m)

private theorem ec57982_10032_1_2720 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5764563541898035212) ec57982_10032_1_300 (ec57982_10032_1_2385 C m) ec57982_10032_1_123 (ec57982_10032_1_2226 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2401 C m ec57982_10032_1_123 (ec57982_10032_1_1941 m) (ec57982_10032_1_2226 C m) (ec57982_10032_1_2656 C m)

private theorem ec57982_10032_1_2721 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m) ec57982_10032_1_81 (ec57982_10032_1_2221 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2393 C m ec57982_10032_1_81 (ec57982_10032_1_1929 m) (ec57982_10032_1_2221 C m) (ec57982_10032_1_2655 C m)

private theorem ec57982_10032_1_2722 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) ec57982_10032_1_717 (ec57982_10032_1_2444 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2503 C m ec57982_10032_1_717 (ec57982_10032_1_2049 C m) (ec57982_10032_1_2444 C m) (ec57982_10032_1_2499 C m)

private theorem ec57982_10032_1_2723 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_220 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2356 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)) (ec57982_10032_1_2696 C m)

private theorem ec57982_10032_1_2724 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 377786436281829635129348) ec57982_10032_1_176 (ec57982_10032_1_2336 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_176 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2366 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 377786436281829635129348)) (ec57982_10032_1_2695 C m)

private theorem ec57982_10032_1_2725 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2265 C m)) ec57982_10032_1_1497 Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_2026 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_358 (ec57982_10032_1_2265 C m) ec57982_10032_1_1497 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_2026 C m) (nat_lit 0) ec57982_10032_1_362 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec57982_10032_1_2278 C m)) (ec57982_10032_1_2277 C m (nat_lit 1) (ec57982_10032_1_2026 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec57982_10032_1_2618 C m)) (nat_lit 0) (@Eq.refl Bool Bool.true)

private theorem ec57982_10032_1_2726 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m) ec57982_10032_1_482 (ec57982_10032_1_2300 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2427 C m ec57982_10032_1_482 (ec57982_10032_1_2004 m) (ec57982_10032_1_2300 C m) (ec57982_10032_1_2676 C m)

private theorem ec57982_10032_1_2728 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5764563541898035212) ec57982_10032_1_300 (ec57982_10032_1_2385 C m) ec57982_10032_1_15 ec57982_10032_1_472 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2401 C m ec57982_10032_1_15 (ec57982_10032_1_2148 C m) ec57982_10032_1_472 (ec57982_10032_1_2720 C m)

private theorem ec57982_10032_1_2729 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m) ec57982_10032_1_29 ec57982_10032_1_488 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2393 C m ec57982_10032_1_29 (ec57982_10032_1_2151 C m) ec57982_10032_1_488 (ec57982_10032_1_2721 C m)

private theorem ec57982_10032_1_2735 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m)) (ec57982_10032_1_1918 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_641 ec57982_10032_1_386) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2423 C m ec57982_10032_1_386 (ec57982_10032_1_1918 m) (ec57982_10032_1_2205 C m) (ec57982_10032_1_2726 C m)

private theorem ec57982_10032_1_2736 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m) ec57982_10032_1_386 (ec57982_10032_1_2205 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2427 C m ec57982_10032_1_386 (ec57982_10032_1_1918 m) (ec57982_10032_1_2205 C m) (ec57982_10032_1_2726 C m)

private theorem ec57982_10032_1_2738 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_10032_1_151) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_380 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2394 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 377786436281829635653632)) (ec57982_10032_1_2729 C m)

private theorem ec57982_10032_1_2739 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_380 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2400 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 377786436281829635653632)) (ec57982_10032_1_2729 C m)

private theorem ec57982_10032_1_2740 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5764563541898035212) ec57982_10032_1_300 (ec57982_10032_1_2385 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_10032_1_151) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_300 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2396 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5764563541898035212)) (ec57982_10032_1_2728 C m)

private theorem ec57982_10032_1_2742 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) ec57982_10032_1_661 (ec57982_10032_1_2413 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2503 C m ec57982_10032_1_661 (ec57982_10032_1_1929 m) (ec57982_10032_1_2413 C m) (ec57982_10032_1_2722 C m)

private theorem ec57982_10032_1_2743 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) ec57982_10032_1_949 (ec57982_10032_1_2609 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2624 C m ec57982_10032_1_949 (ec57982_10032_1_2000 C m) (ec57982_10032_1_2609 C m) (ec57982_10032_1_2629 C m)

private theorem ec57982_10032_1_2744 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) ec57982_10032_1_943 (ec57982_10032_1_2616 C threshold m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ ec57982_10032_1_2642 C threshold m ec57982_10032_1_943 (ec57982_10032_1_1943 C m) (ec57982_10032_1_2616 C threshold m) (ec57982_10032_1_2636 C threshold m)

private theorem ec57982_10032_1_2745 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m) ec57982_10032_1_184 (ec57982_10032_1_2072 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2427 C m ec57982_10032_1_184 (ec57982_10032_1_143 C) (ec57982_10032_1_2072 C m) (ec57982_10032_1_2736 C m)

private theorem ec57982_10032_1_2751 :
    ∀ (C m : Nat), @Eq Real (ec57982_10032_1_2026 C m) (ec57982_10032_1_2041 C m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2278 C m) (Nat.add ec57982_10032_1_879 ec57982_10032_1_338) Bool.false :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2278 C m) (ec57982_10032_1_2041 C m) (ec57982_10032_1_2026 C m) ec57982_10032_1_879 ec57982_10032_1_338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_10032_1_2278 C m) (ec57982_10032_1_1893 m) (ec57982_10032_1_1931 C m) ec57982_10032_1_583 ec57982_10032_1_451 (ec57982_10032_1_2277 C m ec57982_10032_1_110 (ec57982_10032_1_1893 m) (ec57982_10032_1_2208 C m) (ec57982_10032_1_2282 C m)) (ec57982_10032_1_2277 C m ec57982_10032_1_19 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2066 C m) (ec57982_10032_1_2505 C m))) (ec57982_10032_1_2272 C m (nat_lit 1) (ec57982_10032_1_2026 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec57982_10032_1_2618 C m))

private theorem ec57982_10032_1_2752 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m) ec57982_10032_1_88 ec57982_10032_1_1173 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2427 C m ec57982_10032_1_88 (ec57982_10032_1_2028 C m) ec57982_10032_1_1173 (ec57982_10032_1_2745 C m)

private theorem ec57982_10032_1_2753 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) ec57982_10032_1_598 (ec57982_10032_1_2307 m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2503 C m ec57982_10032_1_598 (ec57982_10032_1_2151 C m) (ec57982_10032_1_2307 m) (ec57982_10032_1_2742 C m)

private theorem ec57982_10032_1_2759 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m) ec57982_10032_1_40 ec57982_10032_1_453 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2427 C m ec57982_10032_1_40 ec57982_10032_1_802 ec57982_10032_1_453 (ec57982_10032_1_2752 C m)

private theorem ec57982_10032_1_2763 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) ec57982_10032_1_450 (ec57982_10032_1_2181 m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2503 C m ec57982_10032_1_450 (ec57982_10032_1_2006 m) (ec57982_10032_1_2181 m) (ec57982_10032_1_2753 C m)

private theorem ec57982_10032_1_2764 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_10032_1_151) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_641 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2422 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24178147457411109320720384)) (ec57982_10032_1_2759 C m)

private theorem ec57982_10032_1_2765 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_641 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2423 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24178147457411109320720384)) (ec57982_10032_1_2759 C m)

private theorem ec57982_10032_1_2768 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m)) (ec57982_10032_1_1924 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_1002 ec57982_10032_1_907) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2625 C m ec57982_10032_1_907 (ec57982_10032_1_1924 C m) (ec57982_10032_1_2599 C m) (ec57982_10032_1_2743 C m)

private theorem ec57982_10032_1_2769 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) ec57982_10032_1_907 (ec57982_10032_1_2599 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2624 C m ec57982_10032_1_907 (ec57982_10032_1_1924 C m) (ec57982_10032_1_2599 C m) (ec57982_10032_1_2743 C m)

private theorem ec57982_10032_1_2770 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) ec57982_10032_1_906 (ec57982_10032_1_2604 C threshold m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ ec57982_10032_1_2642 C threshold m ec57982_10032_1_906 (ec57982_10032_1_1935 C m) (ec57982_10032_1_2604 C threshold m) (ec57982_10032_1_2744 C threshold m)

private theorem ec57982_10032_1_2774 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) ec57982_10032_1_372 (ec57982_10032_1_2007 m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2503 C m ec57982_10032_1_372 (ec57982_10032_1_1936 m) (ec57982_10032_1_2007 m) (ec57982_10032_1_2763 C m)

private theorem ec57982_10032_1_2779 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) ec57982_10032_1_196 ec57982_10032_1_1540 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2503 C m ec57982_10032_1_196 (ec57982_10032_1_1892 m) ec57982_10032_1_1540 (ec57982_10032_1_2774 C m)

private theorem ec57982_10032_1_2790 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) ec57982_10032_1_91 ec57982_10032_1_1124 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2503 C m ec57982_10032_1_91 ec57982_10032_1_1012 ec57982_10032_1_1124 (ec57982_10032_1_2779 C m)

private theorem ec57982_10032_1_2791 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) ec57982_10032_1_834 (ec57982_10032_1_2552 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2624 C m ec57982_10032_1_834 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2552 C m) (ec57982_10032_1_2769 C m)

private theorem ec57982_10032_1_2792 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) ec57982_10032_1_854 (ec57982_10032_1_2551 C threshold m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ ec57982_10032_1_2642 C threshold m ec57982_10032_1_854 (ec57982_10032_1_2019 C m) (ec57982_10032_1_2551 C threshold m) (ec57982_10032_1_2770 C threshold m)

private theorem ec57982_10032_1_2793 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) ec57982_10032_1_3 ec57982_10032_1_434 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2503 C m ec57982_10032_1_3 ec57982_10032_1_756 ec57982_10032_1_434 (ec57982_10032_1_2790 C m)

private theorem ec57982_10032_1_2800 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_757 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2502 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5404322988844646812)) (ec57982_10032_1_2793 C m)

private theorem ec57982_10032_1_2804 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2501 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec57982_10032_1_151) (Nat.mul (nat_lit 1048576) ec57982_10032_1_803) :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2501 C m) ec57982_10032_1_151 ec57982_10032_1_803 (nat_lit 1048576) (ec57982_10032_1_2800 C m)

private theorem ec57982_10032_1_2807 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) ec57982_10032_1_792 (ec57982_10032_1_2545 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2624 C m ec57982_10032_1_792 (ec57982_10032_1_143 C) (ec57982_10032_1_2545 C m) (ec57982_10032_1_2791 C m)

private theorem ec57982_10032_1_2809 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) ec57982_10032_1_800 (ec57982_10032_1_2525 C threshold m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ ec57982_10032_1_2642 C threshold m ec57982_10032_1_800 (ec57982_10032_1_2049 C m) (ec57982_10032_1_2525 C threshold m) (ec57982_10032_1_2792 C threshold m)

private theorem ec57982_10032_1_2811 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT ec57982_10032_1_247 (ec57982_10032_1_1918 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2002 m (ec57982_10032_1_2203 m (ec57982_10032_1_1996 m (ec57982_10032_1_2347 C threshold m genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83888720) ec57982_10032_1_378 (ec57982_10032_1_2065 m) (Nat.add ec57982_10032_1_1371 ec57982_10032_1_1347) ec57982_10032_1_1052 (ec57982_10032_1_2004 m) (Nat.add ec57982_10032_1_556 ec57982_10032_1_714) (ec57982_10032_1_416 ec57982_10032_1_226) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_10032_1_2142 m) ec57982_10032_1_274 ec57982_10032_1_812 ec57982_10032_1_556 ec57982_10032_1_714 (ec57982_10032_1_2136 m ec57982_10032_1_62 ec57982_10032_1_274 ec57982_10032_1_519 (ec57982_10032_1_2453 m)) (ec57982_10032_1_2164 m ec57982_10032_1_802 ec57982_10032_1_648 (nat_lit 64) (ec57982_10032_1_2136 m ec57982_10032_1_126 ec57982_10032_1_802 ec57982_10032_1_860 (ec57982_10032_1_2359 m)))) (ec57982_10032_1_2125 m ec57982_10032_1_226 (ec57982_10032_1_2004 m) ec57982_10032_1_1356 (ec57982_10032_1_2130 m)) (nat_lit 9) (@Eq.refl Bool Bool.true) (ec57982_10032_1_2166 m ec57982_10032_1_1371 ec57982_10032_1_1347 Bool.true Bool.true (ec57982_10032_1_2166 m ec57982_10032_1_732 ec57982_10032_1_1112 Bool.false Bool.true (ec57982_10032_1_2165 m ec57982_10032_1_647 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_2142 m) ec57982_10032_1_274 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_624 (nat_lit 0) (ec57982_10032_1_2125 m ec57982_10032_1_62 ec57982_10032_1_274 ec57982_10032_1_519 (ec57982_10032_1_2453 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec57982_10032_1_2142 m)) ec57982_10032_1_539)) (ec57982_10032_1_2165 m ec57982_10032_1_1039 Bool.true (nat_lit 63) (ec57982_10032_1_2153 m ec57982_10032_1_828 ec57982_10032_1_284 ec57982_10032_1_703 ec57982_10032_1_571 (ec57982_10032_1_2152 m ec57982_10032_1_802 ec57982_10032_1_664 (nat_lit 10) (ec57982_10032_1_2125 m ec57982_10032_1_126 ec57982_10032_1_802 ec57982_10032_1_860 (ec57982_10032_1_2359 m))) (ec57982_10032_1_2164 m ec57982_10032_1_151 ec57982_10032_1_463 (nat_lit 7) (ec57982_10032_1_2549 m)) ec57982_10032_1_1866))) (ec57982_10032_1_2166 m ec57982_10032_1_1113 ec57982_10032_1_686 Bool.true Bool.true (ec57982_10032_1_2165 m ec57982_10032_1_1017 Bool.true (nat_lit 9) (ec57982_10032_1_2153 m ec57982_10032_1_245 (ec57982_10032_1_2004 m) ec57982_10032_1_564 ec57982_10032_1_695 (ec57982_10032_1_2152 m ec57982_10032_1_151 ec57982_10032_1_517 (nat_lit 2097152) (ec57982_10032_1_2125 m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec57982_10032_1_2513 m))) (ec57982_10032_1_2136 m ec57982_10032_1_226 (ec57982_10032_1_2004 m) ec57982_10032_1_1356 (ec57982_10032_1_2130 m)) (ec57982_10032_1_2421 C threshold m genericMarker))) (ec57982_10032_1_2165 m ec57982_10032_1_551 Bool.true (nat_lit 20971071) (ec57982_10032_1_2153 m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_2142 m)) (ec57982_10032_1_2549 m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))

private theorem ec57982_10032_1_2819 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) ec57982_10032_1_755 (ec57982_10032_1_2518 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2624 C m ec57982_10032_1_755 (ec57982_10032_1_2026 C m) (ec57982_10032_1_2518 C m) (ec57982_10032_1_2807 C m)

private theorem ec57982_10032_1_2820 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) ec57982_10032_1_748 (ec57982_10032_1_2500 C threshold m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ ec57982_10032_1_2642 C threshold m ec57982_10032_1_748 (ec57982_10032_1_1929 m) (ec57982_10032_1_2500 C threshold m) (ec57982_10032_1_2809 C threshold m)

private theorem ec57982_10032_1_2830 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) ec57982_10032_1_701 (ec57982_10032_1_2441 C threshold m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ ec57982_10032_1_2642 C threshold m ec57982_10032_1_701 (ec57982_10032_1_2151 C m) (ec57982_10032_1_2441 C threshold m) (ec57982_10032_1_2820 C threshold m)

private theorem ec57982_10032_1_2831 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) ec57982_10032_1_720 (ec57982_10032_1_2481 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2624 C m ec57982_10032_1_720 (ec57982_10032_1_1957 C m) (ec57982_10032_1_2481 C m) (ec57982_10032_1_2819 C m)

private theorem ec57982_10032_1_2836 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT ec57982_10032_1_287 (ec57982_10032_1_1892 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_351 (ec57982_10032_1_2081 m) ec57982_10032_1_1513 ec57982_10032_1_287 (ec57982_10032_1_1892 m) ec57982_10032_1_533 ec57982_10032_1_430 (ec57982_10032_1_2183 m (nat_lit 9007130534215680) (ec57982_10032_1_2519 m)) (ec57982_10032_1_2111 m ec57982_10032_1_22 (ec57982_10032_1_1892 m) ec57982_10032_1_491 (ec57982_10032_1_2368 m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2118 m) ec57982_10032_1_971 ec57982_10032_1_1202 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2118 m) ec57982_10032_1_882 Bool.true (nat_lit 65535) (ec57982_10032_1_2141 m ec57982_10032_1_290 (ec57982_10032_1_1936 m) ec57982_10032_1_447 ec57982_10032_1_563 (ec57982_10032_1_2137 m ec57982_10032_1_151 ec57982_10032_1_298 (nat_lit 137437904896) (ec57982_10032_1_2111 m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522141319172)) (ec57982_10032_1_2457 m))) (ec57982_10032_1_2089 m ec57982_10032_1_85 (ec57982_10032_1_1936 m) (ec57982_10032_1_1930 m) (ec57982_10032_1_2102 m)) (ec57982_10032_1_390 (ec57982_10032_1_2176 m) ec57982_10032_1_1514 ec57982_10032_1_290 (ec57982_10032_1_1936 m) ec57982_10032_1_528 ec57982_10032_1_460 (ec57982_10032_1_2234 m (nat_lit 137437904896) (ec57982_10032_1_2593 m)) (ec57982_10032_1_2191 m ec57982_10032_1_26 (ec57982_10032_1_1936 m) ec57982_10032_1_469 (ec57982_10032_1_2430 m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2195 m) ec57982_10032_1_970 ec57982_10032_1_1197 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2195 m) ec57982_10032_1_876 Bool.true (nat_lit 65535) (ec57982_10032_1_2210 m ec57982_10032_1_245 (ec57982_10032_1_2006 m) ec57982_10032_1_468 ec57982_10032_1_584 (ec57982_10032_1_2214 m ec57982_10032_1_151 ec57982_10032_1_310 (nat_lit 2097152) (ec57982_10032_1_2191 m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 549756076036)) (ec57982_10032_1_2516 m))) (ec57982_10032_1_2190 m ec57982_10032_1_106 (ec57982_10032_1_2006 m) (ec57982_10032_1_1982 m) (ec57982_10032_1_2200 m)) (ec57982_10032_1_1213 (ec57982_10032_1_2006 m) ec57982_10032_1_1873 (ec57982_10032_1_2037 m (ec57982_10032_1_1985 m (ec57982_10032_1_2243 C threshold m genericMarker)))))) (ec57982_10032_1_2210 m (ec57982_10032_1_2038 m) (ec57982_10032_1_2012 m) ec57982_10032_1_639 ec57982_10032_1_836 (ec57982_10032_1_2214 m (ec57982_10032_1_2006 m) ec57982_10032_1_573 (nat_lit 65536) (ec57982_10032_1_2191 m ec57982_10032_1_106 (ec57982_10032_1_2006 m) (ec57982_10032_1_1982 m) (ec57982_10032_1_2200 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_10032_1_2195 m) (ec57982_10032_1_1936 m) ec57982_10032_1_282 ec57982_10032_1_527 ec57982_10032_1_476 (ec57982_10032_1_2190 m ec57982_10032_1_26 (ec57982_10032_1_1936 m) ec57982_10032_1_469 (ec57982_10032_1_2430 m)) (ec57982_10032_1_2234 m (nat_lit 1048576) (ec57982_10032_1_2593 m))) (ec57982_10032_1_2023 m (ec57982_10032_1_1994 m (ec57982_10032_1_2009 m (ec57982_10032_1_2003 m (ec57982_10032_1_2243 C threshold m genericMarker)))))))))) (ec57982_10032_1_2141 m (ec57982_10032_1_2005 m) (ec57982_10032_1_1920 m) ec57982_10032_1_674 ec57982_10032_1_827 (ec57982_10032_1_2137 m (ec57982_10032_1_1936 m) ec57982_10032_1_606 (nat_lit 65536) (ec57982_10032_1_2111 m ec57982_10032_1_85 (ec57982_10032_1_1936 m) (ec57982_10032_1_1930 m) (ec57982_10032_1_2102 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_10032_1_2118 m) (ec57982_10032_1_1892 m) ec57982_10032_1_282 ec57982_10032_1_521 ec57982_10032_1_507 (ec57982_10032_1_2089 m ec57982_10032_1_22 (ec57982_10032_1_1892 m) ec57982_10032_1_491 (ec57982_10032_1_2368 m)) (ec57982_10032_1_2183 m (nat_lit 1048576) (ec57982_10032_1_2519 m))) (ec57982_10032_1_1960 m (ec57982_10032_1_2324 C threshold m genericMarker))))

private theorem ec57982_10032_1_2837 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT ec57982_10032_1_287 (ec57982_10032_1_1893 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_351 (ec57982_10032_1_2073 m) ec57982_10032_1_1513 ec57982_10032_1_287 (ec57982_10032_1_1893 m) ec57982_10032_1_533 ec57982_10032_1_430 (ec57982_10032_1_2169 m (nat_lit 9007130534215680) (ec57982_10032_1_2520 m)) (ec57982_10032_1_2117 m ec57982_10032_1_22 (ec57982_10032_1_1893 m) ec57982_10032_1_491 (ec57982_10032_1_2376 m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2105 m) ec57982_10032_1_971 ec57982_10032_1_1202 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2105 m) ec57982_10032_1_882 Bool.true (nat_lit 65535) (ec57982_10032_1_2129 m ec57982_10032_1_290 (ec57982_10032_1_1918 m) ec57982_10032_1_447 ec57982_10032_1_563 (ec57982_10032_1_2134 m ec57982_10032_1_151 ec57982_10032_1_298 (nat_lit 137437904896) (ec57982_10032_1_2117 m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522141319172)) (ec57982_10032_1_2459 m))) (ec57982_10032_1_2090 m ec57982_10032_1_85 (ec57982_10032_1_1918 m) (ec57982_10032_1_1934 m) (ec57982_10032_1_2114 m)) (ec57982_10032_1_390 (ec57982_10032_1_2180 m) ec57982_10032_1_1514 ec57982_10032_1_290 (ec57982_10032_1_1918 m) ec57982_10032_1_528 ec57982_10032_1_460 (ec57982_10032_1_2237 m (nat_lit 137437904896) (ec57982_10032_1_2594 m)) (ec57982_10032_1_2186 m ec57982_10032_1_26 (ec57982_10032_1_1918 m) ec57982_10032_1_469 (ec57982_10032_1_2440 m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2194 m) ec57982_10032_1_970 ec57982_10032_1_1197 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2194 m) ec57982_10032_1_876 Bool.true (nat_lit 65535) (ec57982_10032_1_2213 m ec57982_10032_1_245 (ec57982_10032_1_2004 m) ec57982_10032_1_468 ec57982_10032_1_584 (ec57982_10032_1_2211 m ec57982_10032_1_151 ec57982_10032_1_310 (nat_lit 2097152) (ec57982_10032_1_2186 m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 549756076036)) (ec57982_10032_1_2517 m))) (ec57982_10032_1_2201 m ec57982_10032_1_106 (ec57982_10032_1_2004 m) (ec57982_10032_1_1999 m) (ec57982_10032_1_2192 m)) (ec57982_10032_1_2421 C threshold m genericMarker))) (ec57982_10032_1_2213 m (ec57982_10032_1_2035 m) (ec57982_10032_1_2010 m) ec57982_10032_1_639 ec57982_10032_1_836 (ec57982_10032_1_2211 m (ec57982_10032_1_2004 m) ec57982_10032_1_573 (nat_lit 65536) (ec57982_10032_1_2186 m ec57982_10032_1_106 (ec57982_10032_1_2004 m) (ec57982_10032_1_1999 m) (ec57982_10032_1_2192 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_10032_1_2194 m) (ec57982_10032_1_1918 m) ec57982_10032_1_282 ec57982_10032_1_527 ec57982_10032_1_476 (ec57982_10032_1_2201 m ec57982_10032_1_26 (ec57982_10032_1_1918 m) ec57982_10032_1_469 (ec57982_10032_1_2440 m)) (ec57982_10032_1_2237 m (nat_lit 1048576) (ec57982_10032_1_2594 m))) (ec57982_10032_1_2445 C threshold m genericMarker)))))) (ec57982_10032_1_2129 m (ec57982_10032_1_1987 m) (ec57982_10032_1_1923 m) ec57982_10032_1_674 ec57982_10032_1_827 (ec57982_10032_1_2134 m (ec57982_10032_1_1918 m) ec57982_10032_1_606 (nat_lit 65536) (ec57982_10032_1_2117 m ec57982_10032_1_85 (ec57982_10032_1_1918 m) (ec57982_10032_1_1934 m) (ec57982_10032_1_2114 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_10032_1_2105 m) (ec57982_10032_1_1893 m) ec57982_10032_1_282 ec57982_10032_1_521 ec57982_10032_1_507 (ec57982_10032_1_2090 m ec57982_10032_1_22 (ec57982_10032_1_1893 m) ec57982_10032_1_491 (ec57982_10032_1_2376 m)) (ec57982_10032_1_2169 m (nat_lit 1048576) (ec57982_10032_1_2520 m))) (ec57982_10032_1_2382 C threshold m genericMarker)))

private theorem ec57982_10032_1_2838 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) ec57982_10032_1_643 (ec57982_10032_1_2384 C threshold m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ ec57982_10032_1_2642 C threshold m ec57982_10032_1_643 (ec57982_10032_1_2006 m) (ec57982_10032_1_2384 C threshold m) (ec57982_10032_1_2830 C threshold m)

private theorem ec57982_10032_1_2840 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) ec57982_10032_1_680 (ec57982_10032_1_2454 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2624 C m ec57982_10032_1_680 (ec57982_10032_1_1975 C m) (ec57982_10032_1_2454 C m) (ec57982_10032_1_2831 C m)

private theorem ec57982_10032_1_2843 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) ec57982_10032_1_589 (ec57982_10032_1_2323 C threshold m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ ec57982_10032_1_2642 C threshold m ec57982_10032_1_589 (ec57982_10032_1_1936 m) (ec57982_10032_1_2323 C threshold m) (ec57982_10032_1_2838 C threshold m)

private theorem ec57982_10032_1_2845 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) ec57982_10032_1_588 (ec57982_10032_1_2389 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2624 C m ec57982_10032_1_588 (ec57982_10032_1_2052 C m) (ec57982_10032_1_2389 C m) (ec57982_10032_1_2840 C m)

private theorem ec57982_10032_1_2849 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_10032_1_1892 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_983 ec57982_10032_1_520) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ ec57982_10032_1_2637 C threshold m ec57982_10032_1_520 (ec57982_10032_1_1892 m) (ec57982_10032_1_2295 C threshold m) (ec57982_10032_1_2843 C threshold m)

private theorem ec57982_10032_1_2851 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) ec57982_10032_1_520 (ec57982_10032_1_2295 C threshold m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ ec57982_10032_1_2642 C threshold m ec57982_10032_1_520 (ec57982_10032_1_1892 m) (ec57982_10032_1_2295 C threshold m) (ec57982_10032_1_2843 C threshold m)

private theorem ec57982_10032_1_2853 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) ec57982_10032_1_526 (ec57982_10032_1_2329 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2624 C m ec57982_10032_1_526 (ec57982_10032_1_1941 m) (ec57982_10032_1_2329 C m) (ec57982_10032_1_2845 C m)

private theorem ec57982_10032_1_2854 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) ec57982_10032_1_319 (ec57982_10032_1_2240 C threshold m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ ec57982_10032_1_2642 C threshold m ec57982_10032_1_319 (ec57982_10032_1_1109 threshold) (ec57982_10032_1_2240 C threshold m) (ec57982_10032_1_2851 C threshold m)

private theorem ec57982_10032_1_2855 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m)) (ec57982_10032_1_1109 threshold) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_983 ec57982_10032_1_319) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ ec57982_10032_1_2633 C threshold m ec57982_10032_1_319 (ec57982_10032_1_1109 threshold) (ec57982_10032_1_2240 C threshold m) (ec57982_10032_1_2851 C threshold m)

private theorem ec57982_10032_1_2859 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) ec57982_10032_1_344 (ec57982_10032_1_2172 m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2624 C m ec57982_10032_1_344 (ec57982_10032_1_2148 C m) (ec57982_10032_1_2172 m) (ec57982_10032_1_2853 C m)

private theorem ec57982_10032_1_2860 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) ec57982_10032_1_187 (ec57982_10032_1_2187 C m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ ec57982_10032_1_2642 C threshold m ec57982_10032_1_187 threshold (ec57982_10032_1_2187 C m) (ec57982_10032_1_2854 C threshold m)

private theorem ec57982_10032_1_2862 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) ec57982_10032_1_183 (ec57982_10032_1_2011 m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2624 C m ec57982_10032_1_183 (ec57982_10032_1_1918 m) (ec57982_10032_1_2011 m) (ec57982_10032_1_2859 C m)

private theorem ec57982_10032_1_2863 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_10032_1_1918 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_1002 ec57982_10032_1_183) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2626 C m ec57982_10032_1_183 (ec57982_10032_1_1918 m) (ec57982_10032_1_2011 m) (ec57982_10032_1_2859 C m)

private theorem ec57982_10032_1_2865 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) ec57982_10032_1_130 ec57982_10032_1_1139 :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ ec57982_10032_1_2642 C threshold m ec57982_10032_1_130 (ec57982_10032_1_2099 C m) ec57982_10032_1_1139 (ec57982_10032_1_2860 C threshold m)

private theorem ec57982_10032_1_2866 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec57982_10032_1_1893 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_1002 ec57982_10032_1_121) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2626 C m ec57982_10032_1_121 (ec57982_10032_1_1893 m) ec57982_10032_1_864 (ec57982_10032_1_2862 C m)

private theorem ec57982_10032_1_2867 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) ec57982_10032_1_121 ec57982_10032_1_864 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2624 C m ec57982_10032_1_121 (ec57982_10032_1_1893 m) ec57982_10032_1_864 (ec57982_10032_1_2862 C m)

private theorem ec57982_10032_1_2868 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) ec57982_10032_1_21 ec57982_10032_1_419 :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ ec57982_10032_1_2642 C threshold m ec57982_10032_1_21 ec57982_10032_1_756 ec57982_10032_1_419 (ec57982_10032_1_2865 C threshold m)

private theorem ec57982_10032_1_2870 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) ec57982_10032_1_65 ec57982_10032_1_470 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2624 C m ec57982_10032_1_65 ec57982_10032_1_274 ec57982_10032_1_470 (ec57982_10032_1_2867 C m)

private theorem ec57982_10032_1_2873 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_983 (nat_lit 1)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ ec57982_10032_1_2633 C threshold m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 594211596649183559567831728128)) (ec57982_10032_1_2868 C threshold m)

private theorem ec57982_10032_1_2874 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_1002 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2625 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 909112216350201139450348900)) (ec57982_10032_1_2870 C m)

private theorem ec57982_10032_1_2875 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2643 C threshold m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec57982_10032_1_151) (Nat.mul (nat_lit 1048576) ec57982_10032_1_1022) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2643 C threshold m) ec57982_10032_1_151 ec57982_10032_1_1022 (nat_lit 1048576) (ec57982_10032_1_2873 C threshold m)

private theorem ec57982_10032_1_2876 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2627 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec57982_10032_1_151) (Nat.mul (nat_lit 1048576) ec57982_10032_1_1036) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2634 C m ec57982_10032_1_151 ec57982_10032_1_1036 (nat_lit 1048576) (ec57982_10032_1_2874 C m)

private theorem ec57982_10032_1_2902 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) ec57982_10032_1_1797 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) (Nat.add ec57982_10032_1_1764 ec57982_10032_1_1797) (Bool.or Bool.true Bool.false) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2651 C threshold m ec57982_10032_1_1764 ec57982_10032_1_1797 Bool.true Bool.false (ec57982_10032_1_2651 C threshold m ec57982_10032_1_1620 ec57982_10032_1_1524 Bool.true Bool.false (ec57982_10032_1_2650 C threshold m ec57982_10032_1_1607 Bool.true (nat_lit 47223664828696452136959) (ec57982_10032_1_2644 C threshold m (ec57982_10032_1_1109 threshold) (ec57982_10032_1_2006 m) ec57982_10032_1_1204 ec57982_10032_1_1274 (ec57982_10032_1_2637 C threshold m ec57982_10032_1_319 (ec57982_10032_1_1109 threshold) (ec57982_10032_1_2240 C threshold m) (ec57982_10032_1_2851 C threshold m)) (ec57982_10032_1_2633 C threshold m ec57982_10032_1_643 (ec57982_10032_1_2006 m) (ec57982_10032_1_2384 C threshold m) (ec57982_10032_1_2830 C threshold m)) (ec57982_10032_1_1152 threshold (nat_lit 0) (ec57982_10032_1_2006 m) (ec57982_10032_1_1159 threshold (nat_lit 0) (ec57982_10032_1_1936 m) (ec57982_10032_1_2305 C threshold m genericMarker))))) (ec57982_10032_1_2650 C threshold m ec57982_10032_1_1507 Bool.false (nat_lit 49517601571415210995963920383) (ec57982_10032_1_2648 C threshold m ec57982_10032_1_289 ec57982_10032_1_756 ec57982_10032_1_1103 ec57982_10032_1_1097 (ec57982_10032_1_2646 C threshold m ec57982_10032_1_151 ec57982_10032_1_1044 (nat_lit 2) (ec57982_10032_1_2637 C threshold m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 594211596649183559567831728128)) (ec57982_10032_1_2868 C threshold m))) (ec57982_10032_1_2633 C threshold m ec57982_10032_1_21 ec57982_10032_1_756 ec57982_10032_1_419 (ec57982_10032_1_2865 C threshold m)) ec57982_10032_1_1045)))

private theorem ec57982_10032_1_2903 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) (Nat.add ec57982_10032_1_1689 ec57982_10032_1_1690) (Bool.or Bool.false Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2630 C m ec57982_10032_1_1689 ec57982_10032_1_1690 Bool.false Bool.true (ec57982_10032_1_2639 C m ec57982_10032_1_1680 Bool.false (nat_lit 59) (ec57982_10032_1_2631 C m (ec57982_10032_1_1924 C m) (ec57982_10032_1_1931 C m) ec57982_10032_1_1385 ec57982_10032_1_1374 (ec57982_10032_1_2626 C m ec57982_10032_1_907 (ec57982_10032_1_1924 C m) (ec57982_10032_1_2599 C m) (ec57982_10032_1_2743 C m)) (ec57982_10032_1_2625 C m ec57982_10032_1_834 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2552 C m) (ec57982_10032_1_2769 C m)) (ec57982_10032_1_1950 C m))) (ec57982_10032_1_2639 C m ec57982_10032_1_1681 Bool.true (nat_lit 159) (ec57982_10032_1_2640 C m (ec57982_10032_1_1987 m) (ec57982_10032_1_1923 m) ec57982_10032_1_1199 ec57982_10032_1_1521 (ec57982_10032_1_2638 C m (ec57982_10032_1_1918 m) ec57982_10032_1_1189 (nat_lit 65536) (ec57982_10032_1_2863 C m)) (ec57982_10032_1_2641 C m (ec57982_10032_1_1893 m) ec57982_10032_1_282 ec57982_10032_1_1119 ec57982_10032_1_1104 (ec57982_10032_1_2625 C m ec57982_10032_1_121 (ec57982_10032_1_1893 m) ec57982_10032_1_864 (ec57982_10032_1_2862 C m)) (ec57982_10032_1_2876 C m)) (ec57982_10032_1_2382 C threshold m genericMarker)))

private theorem ec57982_10032_1_2905 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2355 C m) (Nat.add ec57982_10032_1_967 ec57982_10032_1_1215) (Bool.or Bool.true Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2355 C m) ec57982_10032_1_967 ec57982_10032_1_1215 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2355 C m) ec57982_10032_1_915 Bool.true (nat_lit 65535) (ec57982_10032_1_2377 C m ec57982_10032_1_283 (ec57982_10032_1_2148 C m) ec57982_10032_1_510 ec57982_10032_1_560 (ec57982_10032_1_2373 C m ec57982_10032_1_151 ec57982_10032_1_365 (nat_lit 1441140885474508800) (ec57982_10032_1_2362 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 377786436281829635129348)) (ec57982_10032_1_2695 C m))) (ec57982_10032_1_2366 C m ec57982_10032_1_133 (ec57982_10032_1_2148 C m) (ec57982_10032_1_2197 C m) (ec57982_10032_1_2363 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5764563541898035212) ec57982_10032_1_300 (ec57982_10032_1_2385 C m) (Nat.add ec57982_10032_1_995 ec57982_10032_1_1581) ec57982_10032_1_283 (ec57982_10032_1_2148 C m) (Nat.mul (nat_lit 1441140885474508800) ec57982_10032_1_514) (ec57982_10032_1_403 ec57982_10032_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2403 C m) ec57982_10032_1_151 ec57982_10032_1_514 (nat_lit 1441140885474508800) (ec57982_10032_1_2399 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5764563541898035212)) (ec57982_10032_1_2728 C m))) (ec57982_10032_1_2396 C m ec57982_10032_1_15 (ec57982_10032_1_2148 C m) ec57982_10032_1_472 (ec57982_10032_1_2720 C m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec57982_10032_1_2404 C m ec57982_10032_1_995 ec57982_10032_1_1581 Bool.true Bool.true (ec57982_10032_1_2407 C m ec57982_10032_1_279 (ec57982_10032_1_1941 m) ec57982_10032_1_586 ec57982_10032_1_669 (ec57982_10032_1_2414 C m (nat_lit 900713053421568000) (ec57982_10032_1_2740 C m)) (ec57982_10032_1_2399 C m ec57982_10032_1_123 (ec57982_10032_1_1941 m) (ec57982_10032_1_2226 C m) (ec57982_10032_1_2656 C m)) (ec57982_10032_1_352 (ec57982_10032_1_2071 m) ec57982_10032_1_1380 ec57982_10032_1_279 (ec57982_10032_1_1941 m) ec57982_10032_1_475 ec57982_10032_1_566 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2113 m) ec57982_10032_1_151 ec57982_10032_1_326 (nat_lit 900713053421568000) (ec57982_10032_1_2094 m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3602852213686272404)) (ec57982_10032_1_2458 m))) (ec57982_10032_1_2091 m ec57982_10032_1_139 (ec57982_10032_1_1941 m) (ec57982_10032_1_1919 m) (ec57982_10032_1_2088 m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2113 m) ec57982_10032_1_925 ec57982_10032_1_931 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2113 m) ec57982_10032_1_852 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2113 m) ec57982_10032_1_287 (ec57982_10032_1_1893 m) ec57982_10032_1_441 ec57982_10032_1_513 (ec57982_10032_1_2133 m ec57982_10032_1_151 ec57982_10032_1_322 (nat_lit 9007130534215680) (ec57982_10032_1_2091 m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3602852213686272404)) (ec57982_10032_1_2458 m))) (ec57982_10032_1_2094 m ec57982_10032_1_25 (ec57982_10032_1_1893 m) ec57982_10032_1_436 (ec57982_10032_1_2378 m)) (ec57982_10032_1_2837 C threshold m genericMarker))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2113 m) (ec57982_10032_1_1939 m) (ec57982_10032_1_1941 m) ec57982_10032_1_600 ec57982_10032_1_592 (ec57982_10032_1_2133 m (ec57982_10032_1_1893 m) ec57982_10032_1_464 (nat_lit 100) (ec57982_10032_1_2091 m ec57982_10032_1_25 (ec57982_10032_1_1893 m) ec57982_10032_1_436 (ec57982_10032_1_2378 m))) (ec57982_10032_1_2094 m ec57982_10032_1_139 (ec57982_10032_1_1941 m) (ec57982_10032_1_1919 m) (ec57982_10032_1_2088 m)) (ec57982_10032_1_2033 m))))) (ec57982_10032_1_2404 C m ec57982_10032_1_1026 ec57982_10032_1_1301 Bool.true Bool.false (ec57982_10032_1_2407 C m ec57982_10032_1_255 (ec57982_10032_1_2052 C m) ec57982_10032_1_554 ec57982_10032_1_710 (ec57982_10032_1_2414 C m (nat_lit 540427832052940800) (ec57982_10032_1_2740 C m)) (ec57982_10032_1_2399 C m ec57982_10032_1_181 (ec57982_10032_1_2052 C m) (ec57982_10032_1_2310 C m) (ec57982_10032_1_2397 C m)) (ec57982_10032_1_336 (ec57982_10032_1_2247 C m) ec57982_10032_1_1382 ec57982_10032_1_255 (ec57982_10032_1_2052 C m) ec57982_10032_1_487 ec57982_10032_1_613 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2271 C m) ec57982_10032_1_151 ec57982_10032_1_360 (nat_lit 540427832052940800) (ec57982_10032_1_2256 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2161711328211763444)) (ec57982_10032_1_2601 C m))) (ec57982_10032_1_2259 C m ec57982_10032_1_108 (ec57982_10032_1_2052 C m) (ec57982_10032_1_2045 C m) (ec57982_10032_1_2263 C m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2271 C m) ec57982_10032_1_920 ec57982_10032_1_942 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2271 C m) ec57982_10032_1_855 Bool.true (nat_lit 59) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2271 C m) ec57982_10032_1_287 (ec57982_10032_1_2026 C m) ec57982_10032_1_515 ec57982_10032_1_457 (ec57982_10032_1_2274 C m ec57982_10032_1_151 ec57982_10032_1_347 (nat_lit 9007130534215680) (ec57982_10032_1_2259 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2161711328211763444)) (ec57982_10032_1_2601 C m))) (ec57982_10032_1_2256 C m ec57982_10032_1_37 (ec57982_10032_1_2026 C m) ec57982_10032_1_456 (ec57982_10032_1_2490 C m)) (ec57982_10032_1_466 (ec57982_10032_1_2248 C m) (Nat.add ec57982_10032_1_1037 ec57982_10032_1_1500) ec57982_10032_1_287 (ec57982_10032_1_2026 C m) (Nat.mul (nat_lit 9007130534215680) ec57982_10032_1_438) ec57982_10032_1_587 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2270 C m) ec57982_10032_1_151 ec57982_10032_1_438 (nat_lit 9007130534215680) (ec57982_10032_1_2250 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522136862732)) (ec57982_10032_1_2674 C m))) (ec57982_10032_1_2261 C m ec57982_10032_1_12 (ec57982_10032_1_2026 C m) ec57982_10032_1_498 (ec57982_10032_1_2608 C m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec57982_10032_1_2283 C m ec57982_10032_1_1037 ec57982_10032_1_1500 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2270 C m) ec57982_10032_1_287 (ec57982_10032_1_1893 m) ec57982_10032_1_562 ec57982_10032_1_713 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2270 C m) ec57982_10032_1_151 ec57982_10032_1_462 (nat_lit 9007130534215680) (ec57982_10032_1_2261 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522136862732)) (ec57982_10032_1_2674 C m))) (ec57982_10032_1_2250 C m ec57982_10032_1_216 (ec57982_10032_1_1893 m) (ec57982_10032_1_2202 C m) (ec57982_10032_1_2253 C m)) (ec57982_10032_1_2837 C threshold m genericMarker)) (ec57982_10032_1_2283 C m ec57982_10032_1_692 ec57982_10032_1_1295 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_2270 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1931 C m) (nat_lit 0) ec57982_10032_1_658 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_2270 C m)) (ec57982_10032_1_2250 C m ec57982_10032_1_104 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2053 C m) (ec57982_10032_1_2493 C m)) (ec57982_10032_1_2521 C threshold m genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2270 C m) (ec57982_10032_1_2041 C m) (ec57982_10032_1_2026 C m) ec57982_10032_1_1079 ec57982_10032_1_550 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_10032_1_2270 C m) (ec57982_10032_1_1893 m) (ec57982_10032_1_1931 C m) ec57982_10032_1_723 ec57982_10032_1_637 (ec57982_10032_1_2261 C m ec57982_10032_1_216 (ec57982_10032_1_1893 m) (ec57982_10032_1_2202 C m) (ec57982_10032_1_2253 C m)) (ec57982_10032_1_2261 C m ec57982_10032_1_104 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2053 C m) (ec57982_10032_1_2493 C m))) (ec57982_10032_1_2250 C m ec57982_10032_1_12 (ec57982_10032_1_2026 C m) ec57982_10032_1_498 (ec57982_10032_1_2608 C m)) (ec57982_10032_1_2483 C threshold m genericMarker))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2271 C m) (ec57982_10032_1_2044 C m) (ec57982_10032_1_2052 C m) ec57982_10032_1_570 ec57982_10032_1_568 (ec57982_10032_1_2274 C m (ec57982_10032_1_2026 C m) ec57982_10032_1_442 (nat_lit 60) (ec57982_10032_1_2259 C m ec57982_10032_1_37 (ec57982_10032_1_2026 C m) ec57982_10032_1_456 (ec57982_10032_1_2490 C m))) (ec57982_10032_1_2256 C m ec57982_10032_1_108 (ec57982_10032_1_2052 C m) (ec57982_10032_1_2045 C m) (ec57982_10032_1_2263 C m)) (ec57982_10032_1_2119 C m))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2403 C m) (ec57982_10032_1_2204 C m) (ec57982_10032_1_2148 C m) ec57982_10032_1_1084 ec57982_10032_1_603 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_10032_1_2403 C m) (ec57982_10032_1_1941 m) (ec57982_10032_1_2052 C m) ec57982_10032_1_679 ec57982_10032_1_722 (ec57982_10032_1_2396 C m ec57982_10032_1_123 (ec57982_10032_1_1941 m) (ec57982_10032_1_2226 C m) (ec57982_10032_1_2656 C m)) (ec57982_10032_1_2396 C m ec57982_10032_1_181 (ec57982_10032_1_2052 C m) (ec57982_10032_1_2310 C m) (ec57982_10032_1_2397 C m))) (ec57982_10032_1_2399 C m ec57982_10032_1_15 (ec57982_10032_1_2148 C m) ec57982_10032_1_472 (ec57982_10032_1_2720 C m)) (ec57982_10032_1_2658 C threshold m genericMarker))))))) (ec57982_10032_1_2377 C m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec57982_10032_1_2148 C m)) (ec57982_10032_1_2168 C m) ec57982_10032_1_640 ec57982_10032_1_818 (ec57982_10032_1_2373 C m (ec57982_10032_1_2148 C m) ec57982_10032_1_632 (nat_lit 65536) (ec57982_10032_1_2362 C m ec57982_10032_1_133 (ec57982_10032_1_2148 C m) (ec57982_10032_1_2197 C m) (ec57982_10032_1_2363 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_10032_1_2355 C m) (ec57982_10032_1_2099 C m) ec57982_10032_1_282 ec57982_10032_1_492 ec57982_10032_1_508 (ec57982_10032_1_2366 C m ec57982_10032_1_51 (ec57982_10032_1_2099 C m) ec57982_10032_1_500 (ec57982_10032_1_2612 C m)) (ec57982_10032_1_2386 C m (nat_lit 1048576) (ec57982_10032_1_2724 C m))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec57982_10032_1_2099 C m)).2.1 ((ec57982_10032_1_2171 C m).1 (ec57982_10032_1_1951 m) (ec57982_10032_1_2055 C m))))

private theorem ec57982_10032_1_2910 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT ec57982_10032_1_258 (ec57982_10032_1_2099 C m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 377786436281829635129348) ec57982_10032_1_176 (ec57982_10032_1_2336 C m) (Nat.add ec57982_10032_1_967 ec57982_10032_1_1215) ec57982_10032_1_258 (ec57982_10032_1_2099 C m) (Nat.mul (nat_lit 94446609070457407668224) ec57982_10032_1_384) (ec57982_10032_1_286 ec57982_10032_1_51) (ec57982_10032_1_2386 C m (nat_lit 94446609070457407668224) (ec57982_10032_1_2724 C m)) (ec57982_10032_1_2362 C m ec57982_10032_1_51 (ec57982_10032_1_2099 C m) ec57982_10032_1_500 (ec57982_10032_1_2612 C m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec57982_10032_1_2905 C threshold m genericMarker)

private theorem ec57982_10032_1_2911 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LE.le Real Real.instLE (ec57982_10032_1_2099 C m) (ec57982_10032_1_1901 C m) → @LT.lt Real Real.instLT ec57982_10032_1_258 (ec57982_10032_1_1901 C m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec57982_10032_1_258 (ec57982_10032_1_2099 C m) (ec57982_10032_1_1901 C m) (ec57982_10032_1_2910 C threshold m genericMarker)

private theorem ec57982_10032_1_2913 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) (Nat.add ec57982_10032_1_1755 ec57982_10032_1_1714) (Bool.or Bool.true Bool.false) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2630 C m ec57982_10032_1_1755 ec57982_10032_1_1714 Bool.true Bool.false (ec57982_10032_1_2639 C m ec57982_10032_1_1747 Bool.true (nat_lit 27) (ec57982_10032_1_2640 C m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec57982_10032_1_2000 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1924 C m) ec57982_10032_1_282) ec57982_10032_1_1456 ec57982_10032_1_1626 (ec57982_10032_1_2638 C m (ec57982_10032_1_2000 C m) ec57982_10032_1_1417 (nat_lit 65536) (ec57982_10032_1_2626 C m ec57982_10032_1_949 (ec57982_10032_1_2000 C m) (ec57982_10032_1_2609 C m) (ec57982_10032_1_2629 C m))) (ec57982_10032_1_2641 C m (ec57982_10032_1_1924 C m) ec57982_10032_1_282 ec57982_10032_1_1390 ec57982_10032_1_1104 (ec57982_10032_1_2768 C m) (ec57982_10032_1_2876 C m)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec57982_10032_1_1924 C m)).2.1 (ec57982_10032_1_2390 C threshold m genericMarker)))) (ec57982_10032_1_2631 C m (ec57982_10032_1_2204 C m) (ec57982_10032_1_2148 C m) ec57982_10032_1_1605 ec57982_10032_1_1222 (ec57982_10032_1_2632 C m (ec57982_10032_1_1941 m) (ec57982_10032_1_2052 C m) ec57982_10032_1_1235 ec57982_10032_1_1257 (ec57982_10032_1_2626 C m ec57982_10032_1_526 (ec57982_10032_1_1941 m) (ec57982_10032_1_2329 C m) (ec57982_10032_1_2845 C m)) (ec57982_10032_1_2626 C m ec57982_10032_1_588 (ec57982_10032_1_2052 C m) (ec57982_10032_1_2389 C m) (ec57982_10032_1_2840 C m))) (ec57982_10032_1_2625 C m ec57982_10032_1_344 (ec57982_10032_1_2148 C m) (ec57982_10032_1_2172 m) (ec57982_10032_1_2853 C m)) (ec57982_10032_1_2658 C threshold m genericMarker))

private theorem ec57982_10032_1_2916 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2402 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2402 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2402 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ ec57982_10032_1_2406 C m

private theorem ec57982_10032_1_2918 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2367 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2367 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2375 C m

private theorem ec57982_10032_1_2920 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m) ec57982_10032_1_218 (ec57982_10032_1_2309 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2655 C m

private theorem ec57982_10032_1_2921 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2367 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2367 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2367 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ ec57982_10032_1_2374 C m

private theorem ec57982_10032_1_2923 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m) ec57982_10032_1_220 (ec57982_10032_1_2334 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2352 C m

private theorem ec57982_10032_1_2927 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829635653632) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635653632) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 377786436281829635653632) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_380 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2394 C m

private theorem ec57982_10032_1_2929 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2289 C m) ec57982_10032_1_12 (ec57982_10032_1_2057 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2692 C m

private theorem ec57982_10032_1_2930 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829635653632) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635653632) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 377786436281829635653632) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_380 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2400 C m

private theorem ec57982_10032_1_2931 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2289 C m) ec57982_10032_1_104 (ec57982_10032_1_2107 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2628 C m

private theorem ec57982_10032_1_2932 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2402 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2402 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ ec57982_10032_1_2409 C m

private theorem ec57982_10032_1_2935 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2303 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2303 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2303 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2306 C m

private theorem ec57982_10032_1_2936 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2246 C m) ec57982_10032_1_173 (ec57982_10032_1_2246 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2255 C m

private theorem ec57982_10032_1_2939 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_220 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2364 C m

private theorem ec57982_10032_1_2943 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2246 C m) ec57982_10032_1_108 (ec57982_10032_1_2051 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2489 C m

private theorem ec57982_10032_1_2945 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_10032_1_151) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_380 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2738 C m

private theorem ec57982_10032_1_2946 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m) ec57982_10032_1_119 (ec57982_10032_1_2188 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2610 C m

private theorem ec57982_10032_1_2947 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_380 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2739 C m

private theorem ec57982_10032_1_2948 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2246 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161711328211763444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2246 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_173 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2254 C m

private theorem ec57982_10032_1_2949 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2289 C m) ec57982_10032_1_216 (ec57982_10032_1_2232 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2522 C m

private theorem ec57982_10032_1_2950 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2402 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_10032_1_151) ec57982_10032_1_465 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2402 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec57982_10032_1_151)) (Nat.mul n ec57982_10032_1_465) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2417 C m

private theorem ec57982_10032_1_2951 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2246 C m) ec57982_10032_1_37 ec57982_10032_1_456 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2602 C m

private theorem ec57982_10032_1_2952 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_220 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2723 C m

private theorem ec57982_10032_1_2955 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2289 C m) ec57982_10032_1_335 (ec57982_10032_1_2289 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2294 C m

private theorem ec57982_10032_1_2956 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m) ec57982_10032_1_81 (ec57982_10032_1_2221 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2721 C m

private theorem ec57982_10032_1_2957 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2246 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161711328211763444) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2161711328211763444) ec57982_10032_1_173 (ec57982_10032_1_2246 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_173 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2251 C m

private theorem ec57982_10032_1_2958 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2266 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2266 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2288 C m

private theorem ec57982_10032_1_2959 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2367 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2367 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2372 C m

private theorem ec57982_10032_1_2960 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m) ec57982_10032_1_380 (ec57982_10032_1_2383 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2398 C m

private theorem ec57982_10032_1_2961 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_220 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2356 C m

private theorem ec57982_10032_1_2963 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2402 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2402 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2402 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2408 C m

private theorem ec57982_10032_1_2964 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2289 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862732) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2289 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_335 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2298 C m

private theorem ec57982_10032_1_2965 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2289 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862732) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522136862732) ec57982_10032_1_335 (ec57982_10032_1_2289 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_335 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2297 C m

private theorem ec57982_10032_1_2966 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_57 m) (ec57982_10032_1_1889 C m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2448 C threshold m genericMarker

private theorem ec57982_10032_1_2967 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT ec57982_10032_1_287 (ec57982_10032_1_1892 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2836 C threshold m genericMarker

private theorem ec57982_10032_1_2968 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → Not (ec57982_10032_1_341 (ec57982_10032_1_2099 C m)) → False :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) (h : Not (ec57982_10032_1_341 (ec57982_10032_1_2099 C m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m) (Nat.add ec57982_10032_1_1505 ec57982_10032_1_1658) (ec57982_10032_1_2963 C m ec57982_10032_1_1505 ec57982_10032_1_1658 Bool.true Bool.true (ec57982_10032_1_2963 C m ec57982_10032_1_1063 ec57982_10032_1_1107 Bool.true Bool.true (ec57982_10032_1_2932 C m ec57982_10032_1_991 Bool.true (nat_lit 65535) (ec57982_10032_1_2916 C m ec57982_10032_1_279 (ec57982_10032_1_1929 m) ec57982_10032_1_599 ec57982_10032_1_657 (ec57982_10032_1_2950 C m (nat_lit 900713053421568000) (ec57982_10032_1_2945 C m)) (ec57982_10032_1_2930 C m ec57982_10032_1_81 (ec57982_10032_1_1929 m) (ec57982_10032_1_2926 C m) (ec57982_10032_1_2920 C m)) (ec57982_10032_1_352 (ec57982_10032_1_2075 m) ec57982_10032_1_1380 ec57982_10032_1_279 (ec57982_10032_1_1929 m) ec57982_10032_1_475 ec57982_10032_1_566 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2116 m) ec57982_10032_1_151 ec57982_10032_1_326 (nat_lit 900713053421568000) (ec57982_10032_1_2108 m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3602852213686272404)) (ec57982_10032_1_2456 m))) (ec57982_10032_1_2100 m ec57982_10032_1_139 (ec57982_10032_1_1929 m) (ec57982_10032_1_1946 m) (ec57982_10032_1_2110 m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2116 m) ec57982_10032_1_925 ec57982_10032_1_931 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2116 m) ec57982_10032_1_852 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2116 m) ec57982_10032_1_287 (ec57982_10032_1_1892 m) ec57982_10032_1_441 ec57982_10032_1_513 (ec57982_10032_1_2144 m ec57982_10032_1_151 ec57982_10032_1_322 (nat_lit 9007130534215680) (ec57982_10032_1_2100 m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3602852213686272404)) (ec57982_10032_1_2456 m))) (ec57982_10032_1_2108 m ec57982_10032_1_25 (ec57982_10032_1_1892 m) ec57982_10032_1_436 (ec57982_10032_1_2370 m)) (ec57982_10032_1_2967 C threshold m genericMarker))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2116 m) (ec57982_10032_1_1942 m) (ec57982_10032_1_1929 m) ec57982_10032_1_600 ec57982_10032_1_592 (ec57982_10032_1_2144 m (ec57982_10032_1_1892 m) ec57982_10032_1_464 (nat_lit 100) (ec57982_10032_1_2100 m ec57982_10032_1_25 (ec57982_10032_1_1892 m) ec57982_10032_1_436 (ec57982_10032_1_2370 m))) (ec57982_10032_1_2108 m ec57982_10032_1_139 (ec57982_10032_1_1929 m) (ec57982_10032_1_1946 m) (ec57982_10032_1_2110 m)) (ec57982_10032_1_2034 m)))))) (ec57982_10032_1_2932 C m ec57982_10032_1_1034 Bool.true (nat_lit 65535) (ec57982_10032_1_2916 C m ec57982_10032_1_255 (ec57982_10032_1_2944 C m) ec57982_10032_1_614 ec57982_10032_1_721 (ec57982_10032_1_2950 C m (nat_lit 540427832052940800) (ec57982_10032_1_2945 C m)) (ec57982_10032_1_2930 C m ec57982_10032_1_218 (ec57982_10032_1_2944 C m) (ec57982_10032_1_2953 C m) (ec57982_10032_1_2960 C m)) (ec57982_10032_1_336 (ec57982_10032_1_2246 C m) ec57982_10032_1_1382 ec57982_10032_1_255 (ec57982_10032_1_2944 C m) ec57982_10032_1_487 ec57982_10032_1_613 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2934 C m) ec57982_10032_1_151 ec57982_10032_1_360 (nat_lit 540427832052940800) (ec57982_10032_1_2957 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2161711328211763444)) (ec57982_10032_1_2951 C m))) (ec57982_10032_1_2948 C m ec57982_10032_1_108 (ec57982_10032_1_2944 C m) (ec57982_10032_1_2925 C m) (ec57982_10032_1_2936 C m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2934 C m) ec57982_10032_1_920 ec57982_10032_1_942 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2934 C m) ec57982_10032_1_855 Bool.true (nat_lit 59) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2934 C m) ec57982_10032_1_287 (ec57982_10032_1_2924 C m) ec57982_10032_1_515 ec57982_10032_1_457 (ec57982_10032_1_2958 C m ec57982_10032_1_151 ec57982_10032_1_347 (nat_lit 9007130534215680) (ec57982_10032_1_2948 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2161711328211763444)) (ec57982_10032_1_2951 C m))) (ec57982_10032_1_2957 C m ec57982_10032_1_37 (ec57982_10032_1_2924 C m) ec57982_10032_1_456 (ec57982_10032_1_2943 C m)) (ec57982_10032_1_466 (ec57982_10032_1_2289 C m) (Nat.add ec57982_10032_1_1075 ec57982_10032_1_1489) ec57982_10032_1_287 (ec57982_10032_1_2924 C m) (Nat.mul (nat_lit 9007130534215680) ec57982_10032_1_550) ec57982_10032_1_462 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2942 C m) ec57982_10032_1_151 ec57982_10032_1_550 (nat_lit 9007130534215680) (ec57982_10032_1_2964 C m ec57982_10032_1_12 ec57982_10032_1_151 (ec57982_10032_1_2941 C m) (ec57982_10032_1_2931 C m))) (ec57982_10032_1_2965 C m (nat_lit 1) (ec57982_10032_1_2924 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522136862732)) (ec57982_10032_1_2929 C m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec57982_10032_1_2935 C m ec57982_10032_1_1075 ec57982_10032_1_1489 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_2942 C m) ec57982_10032_1_287 (ec57982_10032_1_1892 m) ec57982_10032_1_673 ec57982_10032_1_713 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2942 C m) ec57982_10032_1_151 ec57982_10032_1_587 (nat_lit 9007130534215680) (ec57982_10032_1_2965 C m ec57982_10032_1_12 ec57982_10032_1_151 (ec57982_10032_1_2941 C m) (ec57982_10032_1_2931 C m))) (ec57982_10032_1_2964 C m ec57982_10032_1_216 (ec57982_10032_1_1892 m) (ec57982_10032_1_2938 C m) (ec57982_10032_1_2955 C m)) (ec57982_10032_1_2967 C threshold m genericMarker)) (ec57982_10032_1_2935 C m ec57982_10032_1_692 ec57982_10032_1_1276 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_2942 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_2933 C m) (nat_lit 0) ec57982_10032_1_658 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_2942 C m)) (ec57982_10032_1_2964 C m ec57982_10032_1_104 (ec57982_10032_1_2933 C m) (ec57982_10032_1_2922 C m) (ec57982_10032_1_2949 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_2937 C m) (ec57982_10032_1_2933 C m) (ec57982_10032_1_2074 C m (ec57982_10032_1_2324 C threshold m genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec57982_10032_1_2933 C m) (ec57982_10032_1_2937 C m) (ec57982_10032_1_1953 C m)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2942 C m) (ec57982_10032_1_2042 C m) (ec57982_10032_1_2924 C m) ec57982_10032_1_1079 ec57982_10032_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_10032_1_2942 C m) (ec57982_10032_1_1892 m) (ec57982_10032_1_2933 C m) ec57982_10032_1_723 ec57982_10032_1_637 (ec57982_10032_1_2965 C m ec57982_10032_1_216 (ec57982_10032_1_1892 m) (ec57982_10032_1_2938 C m) (ec57982_10032_1_2955 C m)) (ec57982_10032_1_2965 C m ec57982_10032_1_104 (ec57982_10032_1_2933 C m) (ec57982_10032_1_2922 C m) (ec57982_10032_1_2949 C m))) (ec57982_10032_1_2964 C m (nat_lit 1) (ec57982_10032_1_2924 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522136862732)) (ec57982_10032_1_2929 C m)) (ec57982_10032_1_2084 C m (ec57982_10032_1_2966 C threshold m genericMarker)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2934 C m) (ec57982_10032_1_2047 C m) (ec57982_10032_1_2944 C m) ec57982_10032_1_570 ec57982_10032_1_568 (ec57982_10032_1_2958 C m (ec57982_10032_1_2924 C m) ec57982_10032_1_442 (nat_lit 60) (ec57982_10032_1_2948 C m ec57982_10032_1_37 (ec57982_10032_1_2924 C m) ec57982_10032_1_456 (ec57982_10032_1_2943 C m))) (ec57982_10032_1_2957 C m ec57982_10032_1_108 (ec57982_10032_1_2944 C m) (ec57982_10032_1_2925 C m) (ec57982_10032_1_2936 C m)) (ec57982_10032_1_2120 C m))))))) (ec57982_10032_1_2963 C m ec57982_10032_1_990 ec57982_10032_1_1512 Bool.true Bool.true (ec57982_10032_1_2916 C m (ec57982_10032_1_2954 C m) ec57982_10032_1_243 ec57982_10032_1_646 ec57982_10032_1_623 (ec57982_10032_1_2412 C m (ec57982_10032_1_2962 C m) ec57982_10032_1_622 (nat_lit 65536) (ec57982_10032_1_2927 C m ec57982_10032_1_29 (ec57982_10032_1_2962 C m) ec57982_10032_1_488 (ec57982_10032_1_2956 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57982_10032_1_2928 C m) ec57982_10032_1_151 ec57982_10032_1_503 (nat_lit 1048577) (ec57982_10032_1_2947 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m) (Nat.add ec57982_10032_1_790 ec57982_10032_1_1217) (ec57982_10032_1_2954 C m) ec57982_10032_1_243 (Nat.mul (nat_lit 65536) ec57982_10032_1_615) (Nat.mul (nat_lit 1048577) ec57982_10032_1_342) (ec57982_10032_1_2918 C m (ec57982_10032_1_2962 C m) ec57982_10032_1_615 (nat_lit 65536) (ec57982_10032_1_2961 C m ec57982_10032_1_119 (ec57982_10032_1_2962 C m) (ec57982_10032_1_2919 C m) (ec57982_10032_1_2923 C m))) (ec57982_10032_1_2959 C m ec57982_10032_1_151 ec57982_10032_1_342 (nat_lit 1048577) (ec57982_10032_1_2939 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)) (ec57982_10032_1_2696 C m))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_2940 C m) ec57982_10032_1_790 ec57982_10032_1_1217 Bool.true Bool.true (ec57982_10032_1_2921 C m (ec57982_10032_1_2917 C m) ec57982_10032_1_151 ec57982_10032_1_459 ec57982_10032_1_343 (ec57982_10032_1_2939 C m ec57982_10032_1_41 (ec57982_10032_1_2917 C m) ec57982_10032_1_452 (ec57982_10032_1_2946 C m)) (ec57982_10032_1_2952 C m) (ec57982_10032_1_190 (ec57982_10032_1_2917 C m) h)) (ec57982_10032_1_2921 C m (ec57982_10032_1_2954 C m) (ec57982_10032_1_2168 C m) ec57982_10032_1_654 ec57982_10032_1_843 (ec57982_10032_1_2959 C m (ec57982_10032_1_2962 C m) ec57982_10032_1_557 (nat_lit 65536) (ec57982_10032_1_2939 C m ec57982_10032_1_119 (ec57982_10032_1_2962 C m) (ec57982_10032_1_2919 C m) (ec57982_10032_1_2923 C m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57982_10032_1_2940 C m) (ec57982_10032_1_2917 C m) ec57982_10032_1_282 ec57982_10032_1_495 ec57982_10032_1_432 (ec57982_10032_1_2961 C m ec57982_10032_1_41 (ec57982_10032_1_2917 C m) ec57982_10032_1_452 (ec57982_10032_1_2946 C m)) (ec57982_10032_1_2918 C m ec57982_10032_1_151 ec57982_10032_1_343 (nat_lit 1048576) (ec57982_10032_1_2952 C m))) (ec57982_10032_1_2428 C m))))) (ec57982_10032_1_2963 C m ec57982_10032_1_682 ec57982_10032_1_1330 Bool.true Bool.false (ec57982_10032_1_2932 C m ec57982_10032_1_630 Bool.true (nat_lit 94446609070457407668222) (ec57982_10032_1_2916 C m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_503 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_2928 C m)) (ec57982_10032_1_2947 C m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec57982_10032_1_2932 C m ec57982_10032_1_1300 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_2928 C m) (ec57982_10032_1_2196 C m) (ec57982_10032_1_2962 C m) ec57982_10032_1_1070 ec57982_10032_1_578 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_10032_1_2928 C m) (ec57982_10032_1_1929 m) (ec57982_10032_1_2944 C m) ec57982_10032_1_671 ec57982_10032_1_724 (ec57982_10032_1_2927 C m ec57982_10032_1_81 (ec57982_10032_1_1929 m) (ec57982_10032_1_2926 C m) (ec57982_10032_1_2920 C m)) (ec57982_10032_1_2927 C m ec57982_10032_1_218 (ec57982_10032_1_2944 C m) (ec57982_10032_1_2953 C m) (ec57982_10032_1_2960 C m))) (ec57982_10032_1_2930 C m ec57982_10032_1_29 (ec57982_10032_1_2962 C m) ec57982_10032_1_488 (ec57982_10032_1_2956 C m)) (ec57982_10032_1_2228 C m (ec57982_10032_1_2146 C m (ec57982_10032_1_2031 m (ec57982_10032_1_2233 C threshold m genericMarker)) (ec57982_10032_1_2103 C m (ec57982_10032_1_2966 C threshold m genericMarker))))))))) (@Eq.refl Bool Bool.true)

private theorem ec57982_10032_1_2969 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → ec57982_10032_1_341 (ec57982_10032_1_2099 C m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ @Classical.byContradiction (ec57982_10032_1_341 (ec57982_10032_1_2099 C m)) (ec57982_10032_1_2968 C threshold m genericMarker)

private theorem ec57982_10032_1_2970 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → And (ec57982_10032_1_77 threshold (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_2036 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m))))) → And (ec57982_10032_1_341 (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_77 threshold (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_2036 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m)))))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ @And.intro (ec57982_10032_1_341 (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_77 threshold (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_2036 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m)))))) (ec57982_10032_1_2969 C threshold m genericMarker)

private theorem ec57982_10032_1_2987 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) (Nat.add ec57982_10032_1_1711 ec57982_10032_1_1716) (Bool.or Bool.true Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2651 C threshold m ec57982_10032_1_1711 ec57982_10032_1_1716 Bool.true Bool.true (ec57982_10032_1_2650 C threshold m ec57982_10032_1_1707 Bool.true (nat_lit 10995116277759) (ec57982_10032_1_2644 C threshold m (ec57982_10032_1_2005 m) (ec57982_10032_1_1920 m) ec57982_10032_1_1267 ec57982_10032_1_1565 (ec57982_10032_1_2646 C threshold m (ec57982_10032_1_1936 m) ec57982_10032_1_1253 (nat_lit 65536) (ec57982_10032_1_2637 C threshold m ec57982_10032_1_589 (ec57982_10032_1_1936 m) (ec57982_10032_1_2323 C threshold m) (ec57982_10032_1_2838 C threshold m))) (ec57982_10032_1_2649 C threshold m (ec57982_10032_1_1892 m) ec57982_10032_1_282 ec57982_10032_1_1241 ec57982_10032_1_1102 (ec57982_10032_1_2633 C threshold m ec57982_10032_1_520 (ec57982_10032_1_1892 m) (ec57982_10032_1_2295 C threshold m) (ec57982_10032_1_2843 C threshold m)) (ec57982_10032_1_2875 C threshold m)) (ec57982_10032_1_1960 m (ec57982_10032_1_2380 C threshold m genericMarker)))) (ec57982_10032_1_2650 C threshold m ec57982_10032_1_1713 Bool.true (nat_lit 720575940379279359) (ec57982_10032_1_2644 C threshold m (ec57982_10032_1_2038 m) (ec57982_10032_1_2012 m) ec57982_10032_1_1299 ec57982_10032_1_1572 (ec57982_10032_1_2646 C threshold m (ec57982_10032_1_2006 m) ec57982_10032_1_1273 (nat_lit 65536) (ec57982_10032_1_2637 C threshold m ec57982_10032_1_643 (ec57982_10032_1_2006 m) (ec57982_10032_1_2384 C threshold m) (ec57982_10032_1_2830 C threshold m))) (ec57982_10032_1_2649 C threshold m (ec57982_10032_1_1936 m) ec57982_10032_1_282 ec57982_10032_1_1255 ec57982_10032_1_1102 (ec57982_10032_1_2633 C threshold m ec57982_10032_1_589 (ec57982_10032_1_1936 m) (ec57982_10032_1_2323 C threshold m) (ec57982_10032_1_2838 C threshold m)) (ec57982_10032_1_2875 C threshold m)) (ec57982_10032_1_2023 m (ec57982_10032_1_1994 m (ec57982_10032_1_1157 threshold (ec57982_10032_1_1936 m) (ec57982_10032_1_1872 threshold) (ec57982_10032_1_1152 threshold (nat_lit 1) (ec57982_10032_1_1936 m) (ec57982_10032_1_2305 C threshold m genericMarker)))))))

private theorem ec57982_10032_1_2989 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) (Nat.add ec57982_10032_1_1764 ec57982_10032_1_1797) (Bool.or Bool.true Bool.false) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2902 C threshold m genericMarker (ec57982_10032_1_2651 C threshold m ec57982_10032_1_1653 ec57982_10032_1_1686 Bool.false Bool.false (ec57982_10032_1_2650 C threshold m ec57982_10032_1_1641 Bool.false (nat_lit 68719476735) (ec57982_10032_1_2648 C threshold m (ec57982_10032_1_1942 m) (ec57982_10032_1_1929 m) ec57982_10032_1_1256 ec57982_10032_1_1319 (ec57982_10032_1_2646 C threshold m (ec57982_10032_1_1892 m) ec57982_10032_1_1245 (nat_lit 100) (ec57982_10032_1_2849 C threshold m)) (ec57982_10032_1_2633 C threshold m ec57982_10032_1_748 (ec57982_10032_1_1929 m) (ec57982_10032_1_2500 C threshold m) (ec57982_10032_1_2809 C threshold m)) (ec57982_10032_1_2034 m))) (ec57982_10032_1_2650 C threshold m ec57982_10032_1_1677 Bool.false (nat_lit 68719476735) (ec57982_10032_1_2648 C threshold m (ec57982_10032_1_2047 C m) (ec57982_10032_1_2049 C m) ec57982_10032_1_1396 ec57982_10032_1_1352 (ec57982_10032_1_2646 C threshold m (ec57982_10032_1_2019 C m) ec57982_10032_1_1364 (nat_lit 60) (ec57982_10032_1_2637 C threshold m ec57982_10032_1_854 (ec57982_10032_1_2019 C m) (ec57982_10032_1_2551 C threshold m) (ec57982_10032_1_2770 C threshold m))) (ec57982_10032_1_2633 C threshold m ec57982_10032_1_800 (ec57982_10032_1_2049 C m) (ec57982_10032_1_2525 C threshold m) (ec57982_10032_1_2792 C threshold m)) (ec57982_10032_1_2120 C m))))

private theorem ec57982_10032_1_2991 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2501 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2501 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2501 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2506 C m

private theorem ec57982_10032_1_2992 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) ec57982_10032_1_372 (ec57982_10032_1_2007 m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2774 C m

private theorem ec57982_10032_1_2995 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) ec57982_10032_1_196 ec57982_10032_1_1540 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2779 C m

private theorem ec57982_10032_1_2996 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5404322988844646812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5404322988844646812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_757 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2502 C m

private theorem ec57982_10032_1_2997 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5404322988844646812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5404322988844646812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_757 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2498 C m

private theorem ec57982_10032_1_2999 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2501 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2501 C m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2501 C m) (Nat.add k l) Bool.false :=
  fun (C m : Nat) ↦ ec57982_10032_1_2504 C m

private theorem ec57982_10032_1_3000 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2499 C m

private theorem ec57982_10032_1_3001 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) ec57982_10032_1_661 (ec57982_10032_1_2413 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2742 C m

private theorem ec57982_10032_1_3002 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2501 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2501 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2501 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ ec57982_10032_1_2508 C m

private theorem ec57982_10032_1_3004 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) ec57982_10032_1_598 (ec57982_10032_1_2307 m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2753 C m

private theorem ec57982_10032_1_3005 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2501 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2501 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ ec57982_10032_1_2512 C m

private theorem ec57982_10032_1_3008 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2501 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec57982_10032_1_151) (Nat.mul (nat_lit 1048576) ec57982_10032_1_803) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2804 C m

private theorem ec57982_10032_1_3009 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) ec57982_10032_1_450 (ec57982_10032_1_2181 m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2763 C m

private theorem ec57982_10032_1_3010 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2501 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2501 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2501 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2509 C m

private theorem ec57982_10032_1_3011 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2501 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2501 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2510 C m

private theorem ec57982_10032_1_3012 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) ec57982_10032_1_91 ec57982_10032_1_1124 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2790 C m

private theorem ec57982_10032_1_3013 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) ec57982_10032_1_717 (ec57982_10032_1_2444 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2722 C m

private theorem ec57982_10032_1_3014 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec57982_10032_1_1012 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1892 m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2249 C threshold m genericMarker

private theorem ec57982_10032_1_3015 :
    ∀ (C m : Nat), Not (ec57982_10032_1_2036 C m (ec57982_10032_1_2099 C m)) → @LT.lt Real Real.instLT (ec57982_10032_1_2993 C m) (ec57982_10032_1_2990 C m) :=
  fun (C m : Nat) (h : Not (ec57982_10032_1_2036 C m (ec57982_10032_1_2099 C m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec57982_10032_1_2990 C m) (ec57982_10032_1_2993 C m) h

private theorem ec57982_10032_1_3016 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → Not (ec57982_10032_1_2036 C m (ec57982_10032_1_2099 C m)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_1891 m) (ec57982_10032_1_2018 C m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) (h : Not (ec57982_10032_1_2036 C m (ec57982_10032_1_2099 C m))) ↦ ec57982_10032_1_2146 C m (ec57982_10032_1_2031 m (ec57982_10032_1_1885 m (ec57982_10032_1_1894 m (ec57982_10032_1_2069 C threshold m genericMarker)))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_2993 C m) (ec57982_10032_1_2990 C m) (ec57982_10032_1_2327 C m) (ec57982_10032_1_3015 C m h))

private theorem ec57982_10032_1_3017 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → Not (ec57982_10032_1_2036 C m (ec57982_10032_1_2099 C m)) → False :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) (h : Not (ec57982_10032_1_2036 C m (ec57982_10032_1_2099 C m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m) (Nat.add ec57982_10032_1_1799 ec57982_10032_1_1846) (ec57982_10032_1_2991 C m ec57982_10032_1_1799 ec57982_10032_1_1846 Bool.true Bool.true (ec57982_10032_1_2991 C m ec57982_10032_1_1661 ec57982_10032_1_1688 Bool.true Bool.true (ec57982_10032_1_2991 C m ec57982_10032_1_1533 ec57982_10032_1_917 Bool.true Bool.true (ec57982_10032_1_3002 C m (ec57982_10032_1_3006 C m) (ec57982_10032_1_2998 C m) ec57982_10032_1_1092 ec57982_10032_1_1171 (ec57982_10032_1_2997 C m ec57982_10032_1_598 (ec57982_10032_1_3006 C m) (ec57982_10032_1_2307 m) (ec57982_10032_1_3001 C m)) (ec57982_10032_1_2996 C m ec57982_10032_1_717 (ec57982_10032_1_2998 C m) (ec57982_10032_1_2994 C m) (ec57982_10032_1_3000 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec57982_10032_1_2993 C m) (ec57982_10032_1_2990 C m) (ec57982_10032_1_3015 C m h) (ec57982_10032_1_3016 C threshold m genericMarker h))) (ec57982_10032_1_3005 C m ec57982_10032_1_857 Bool.true (nat_lit 900713053421567999) (ec57982_10032_1_3002 C m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_803 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_3007 C m)) (ec57982_10032_1_2800 C m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec57982_10032_1_2991 C m ec57982_10032_1_1471 ec57982_10032_1_1332 Bool.true Bool.false (ec57982_10032_1_3005 C m ec57982_10032_1_1419 Bool.true (nat_lit 429496729599) (ec57982_10032_1_3002 C m ec57982_10032_1_1012 (ec57982_10032_1_2006 m) ec57982_10032_1_893 ec57982_10032_1_1051 (ec57982_10032_1_2997 C m ec57982_10032_1_91 ec57982_10032_1_1012 ec57982_10032_1_1124 (ec57982_10032_1_2995 C m)) (ec57982_10032_1_2996 C m ec57982_10032_1_450 (ec57982_10032_1_2006 m) (ec57982_10032_1_2181 m) (ec57982_10032_1_3004 C m)) (ec57982_10032_1_2037 m (ec57982_10032_1_1985 m (ec57982_10032_1_3014 C threshold m genericMarker))))) (ec57982_10032_1_3005 C m ec57982_10032_1_1303 Bool.false (nat_lit 450359962737049599) (ec57982_10032_1_2999 C m ec57982_10032_1_289 ec57982_10032_1_756 ec57982_10032_1_813 ec57982_10032_1_846 (ec57982_10032_1_3011 C m ec57982_10032_1_151 ec57982_10032_1_795 (nat_lit 2) (ec57982_10032_1_2997 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5404322988844646812)) (ec57982_10032_1_2793 C m))) (ec57982_10032_1_2996 C m ec57982_10032_1_3 ec57982_10032_1_756 ec57982_10032_1_434 (ec57982_10032_1_3012 C m)) ec57982_10032_1_1045)))) (ec57982_10032_1_2991 C m ec57982_10032_1_1705 ec57982_10032_1_1825 Bool.false Bool.true (ec57982_10032_1_2991 C m ec57982_10032_1_1496 ec57982_10032_1_1381 Bool.false Bool.false (ec57982_10032_1_2999 C m (ec57982_10032_1_1942 m) (ec57982_10032_1_1929 m) ec57982_10032_1_977 ec57982_10032_1_1130 (ec57982_10032_1_3011 C m (ec57982_10032_1_1892 m) ec57982_10032_1_957 (nat_lit 100) (ec57982_10032_1_2997 C m ec57982_10032_1_196 (ec57982_10032_1_1892 m) ec57982_10032_1_1540 (ec57982_10032_1_2992 C m))) (ec57982_10032_1_2996 C m ec57982_10032_1_661 (ec57982_10032_1_1929 m) (ec57982_10032_1_3003 C m) (ec57982_10032_1_3013 C m)) (ec57982_10032_1_2034 m)) (ec57982_10032_1_3005 C m ec57982_10032_1_1339 Bool.false (nat_lit 429496729599) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_3007 C m) ec57982_10032_1_804 ec57982_10032_1_1012 ec57982_10032_1_892 ec57982_10032_1_868 (ec57982_10032_1_3011 C m ec57982_10032_1_756 ec57982_10032_1_841 (nat_lit 1048576) (ec57982_10032_1_2997 C m ec57982_10032_1_3 ec57982_10032_1_756 ec57982_10032_1_434 (ec57982_10032_1_3012 C m))) (ec57982_10032_1_2996 C m ec57982_10032_1_91 ec57982_10032_1_1012 ec57982_10032_1_1124 (ec57982_10032_1_2995 C m)) ec57982_10032_1_1739))) (ec57982_10032_1_2991 C m ec57982_10032_1_1611 ec57982_10032_1_1792 Bool.true Bool.true (ec57982_10032_1_3005 C m ec57982_10032_1_1597 Bool.true (nat_lit 99) (ec57982_10032_1_3002 C m (ec57982_10032_1_2005 m) (ec57982_10032_1_1920 m) ec57982_10032_1_1019 ec57982_10032_1_1341 (ec57982_10032_1_3011 C m (ec57982_10032_1_1936 m) ec57982_10032_1_998 (nat_lit 65536) (ec57982_10032_1_2997 C m ec57982_10032_1_372 (ec57982_10032_1_1936 m) (ec57982_10032_1_2007 m) (ec57982_10032_1_3009 C m))) (ec57982_10032_1_3010 C m (ec57982_10032_1_1892 m) ec57982_10032_1_282 ec57982_10032_1_937 ec57982_10032_1_824 (ec57982_10032_1_2996 C m ec57982_10032_1_196 (ec57982_10032_1_1892 m) ec57982_10032_1_1540 (ec57982_10032_1_2992 C m)) (ec57982_10032_1_3008 C m)) (ec57982_10032_1_1960 m (ec57982_10032_1_1926 m (ec57982_10032_1_1947 m (ec57982_10032_1_1922 m (ec57982_10032_1_2179 C threshold m genericMarker))))))) (ec57982_10032_1_2991 C m ec57982_10032_1_1630 ec57982_10032_1_1678 Bool.true Bool.false (ec57982_10032_1_3005 C m ec57982_10032_1_1616 Bool.true (nat_lit 6553599) (ec57982_10032_1_3002 C m (ec57982_10032_1_2038 m) (ec57982_10032_1_2012 m) ec57982_10032_1_1087 ec57982_10032_1_1372 (ec57982_10032_1_3011 C m (ec57982_10032_1_2006 m) ec57982_10032_1_1043 (nat_lit 65536) (ec57982_10032_1_2997 C m ec57982_10032_1_450 (ec57982_10032_1_2006 m) (ec57982_10032_1_2181 m) (ec57982_10032_1_3004 C m))) (ec57982_10032_1_3010 C m (ec57982_10032_1_1936 m) ec57982_10032_1_282 ec57982_10032_1_975 ec57982_10032_1_824 (ec57982_10032_1_2996 C m ec57982_10032_1_372 (ec57982_10032_1_1936 m) (ec57982_10032_1_2007 m) (ec57982_10032_1_3009 C m)) (ec57982_10032_1_3008 C m)) (ec57982_10032_1_2023 m (ec57982_10032_1_1994 m (ec57982_10032_1_2009 m (ec57982_10032_1_2003 m (ec57982_10032_1_3014 C threshold m genericMarker))))))) (ec57982_10032_1_2999 C m (ec57982_10032_1_2196 C m) (ec57982_10032_1_3006 C m) ec57982_10032_1_1554 ec57982_10032_1_1081 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_10032_1_3007 C m) (ec57982_10032_1_1929 m) (ec57982_10032_1_2998 C m) ec57982_10032_1_1122 ec57982_10032_1_1180 (ec57982_10032_1_2997 C m ec57982_10032_1_661 (ec57982_10032_1_1929 m) (ec57982_10032_1_3003 C m) (ec57982_10032_1_3013 C m)) (ec57982_10032_1_2997 C m ec57982_10032_1_717 (ec57982_10032_1_2998 C m) (ec57982_10032_1_2994 C m) (ec57982_10032_1_3000 C m))) (ec57982_10032_1_2996 C m ec57982_10032_1_598 (ec57982_10032_1_3006 C m) (ec57982_10032_1_2307 m) (ec57982_10032_1_3001 C m)) (ec57982_10032_1_2228 C m (ec57982_10032_1_3016 C threshold m genericMarker h))))))) (@Eq.refl Bool Bool.true)

private theorem ec57982_10032_1_3018 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → ec57982_10032_1_2036 C m (ec57982_10032_1_2099 C m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ @Classical.byContradiction (ec57982_10032_1_2036 C m (ec57982_10032_1_2099 C m)) (ec57982_10032_1_3017 C threshold m genericMarker)

private theorem ec57982_10032_1_3019 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) (Nat.add ec57982_10032_1_1737 ec57982_10032_1_1823) (Bool.or Bool.false Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2630 C m ec57982_10032_1_1737 ec57982_10032_1_1823 Bool.false Bool.true (ec57982_10032_1_2639 C m ec57982_10032_1_1735 Bool.false (nat_lit 59) (ec57982_10032_1_2631 C m (ec57982_10032_1_2041 C m) (ec57982_10032_1_2026 C m) ec57982_10032_1_1624 ec57982_10032_1_1315 (ec57982_10032_1_2632 C m (ec57982_10032_1_1893 m) (ec57982_10032_1_1931 C m) ec57982_10032_1_1123 ec57982_10032_1_1360 (ec57982_10032_1_2866 C m) (ec57982_10032_1_2626 C m ec57982_10032_1_834 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2552 C m) (ec57982_10032_1_2769 C m))) (ec57982_10032_1_2625 C m ec57982_10032_1_755 (ec57982_10032_1_2026 C m) (ec57982_10032_1_2518 C m) (ec57982_10032_1_2807 C m)) (ec57982_10032_1_2483 C threshold m genericMarker))) (ec57982_10032_1_2913 C threshold m genericMarker)

private theorem ec57982_10032_1_3020 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → And (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m))) → And (ec57982_10032_1_2036 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m)))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ @And.intro (ec57982_10032_1_2036 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m)))) (ec57982_10032_1_3018 C threshold m genericMarker)

private theorem ec57982_10032_1_3021 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) ec57982_10032_1_1844 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) (Nat.add ec57982_10032_1_1849 ec57982_10032_1_1844) (Bool.or Bool.true Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2630 C m ec57982_10032_1_1849 ec57982_10032_1_1844 Bool.true Bool.true (ec57982_10032_1_3019 C threshold m genericMarker)

private theorem ec57982_10032_1_3024 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) (Nat.add ec57982_10032_1_1784 ec57982_10032_1_1829) (Bool.or Bool.true Bool.false) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2651 C threshold m ec57982_10032_1_1784 ec57982_10032_1_1829 Bool.true Bool.false (ec57982_10032_1_2651 C threshold m ec57982_10032_1_1709 ec57982_10032_1_1483 Bool.true Bool.false (ec57982_10032_1_2650 C threshold m ec57982_10032_1_1704 Bool.true (nat_lit 1048575) (ec57982_10032_1_2644 C threshold m (ec57982_10032_1_2199 C m) (ec57982_10032_1_2168 C m) ec57982_10032_1_1318 ec57982_10032_1_1520 (ec57982_10032_1_2646 C threshold m (ec57982_10032_1_2151 C m) ec57982_10032_1_1291 (nat_lit 65536) (ec57982_10032_1_2637 C threshold m ec57982_10032_1_701 (ec57982_10032_1_2151 C m) (ec57982_10032_1_2441 C threshold m) (ec57982_10032_1_2820 C threshold m))) (ec57982_10032_1_2649 C threshold m (ec57982_10032_1_2099 C m) ec57982_10032_1_282 ec57982_10032_1_1143 ec57982_10032_1_1102 (ec57982_10032_1_2633 C threshold m ec57982_10032_1_130 (ec57982_10032_1_2099 C m) ec57982_10032_1_1139 (ec57982_10032_1_2860 C threshold m)) (ec57982_10032_1_2875 C threshold m)) (ec57982_10032_1_2428 C m))) (ec57982_10032_1_2650 C threshold m ec57982_10032_1_1448 Bool.false (nat_lit 4123168604159) (ec57982_10032_1_2645 C threshold m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1943 C m) (nat_lit 0) ec57982_10032_1_1435 (ec57982_10032_1_2647 C threshold m) (ec57982_10032_1_2633 C threshold m ec57982_10032_1_943 (ec57982_10032_1_1943 C m) (ec57982_10032_1_2616 C threshold m) (ec57982_10032_1_2636 C threshold m)) (ec57982_10032_1_2074 C m (ec57982_10032_1_2380 C threshold m genericMarker))))) (ec57982_10032_1_2651 C threshold m ec57982_10032_1_1759 ec57982_10032_1_1757 Bool.false Bool.false (ec57982_10032_1_2650 C threshold m ec57982_10032_1_1753 Bool.false (nat_lit 4123168604159) (ec57982_10032_1_2648 C threshold m (ec57982_10032_1_2042 C m) (ec57982_10032_1_2019 C m) ec57982_10032_1_1659 ec57982_10032_1_1379 (ec57982_10032_1_2652 C threshold m (ec57982_10032_1_1892 m) (ec57982_10032_1_1935 C m) ec57982_10032_1_1245 ec57982_10032_1_1399 (ec57982_10032_1_2849 C threshold m) (ec57982_10032_1_2637 C threshold m ec57982_10032_1_906 (ec57982_10032_1_1935 C m) (ec57982_10032_1_2604 C threshold m) (ec57982_10032_1_2744 C threshold m))) (ec57982_10032_1_2633 C threshold m ec57982_10032_1_854 (ec57982_10032_1_2019 C m) (ec57982_10032_1_2551 C threshold m) (ec57982_10032_1_2770 C threshold m)) (ec57982_10032_1_2084 C m (ec57982_10032_1_2479 C threshold m genericMarker)))) (ec57982_10032_1_2650 C threshold m ec57982_10032_1_1748 Bool.false (nat_lit 68719476735) (ec57982_10032_1_2648 C threshold m (ec57982_10032_1_2196 C m) (ec57982_10032_1_2151 C m) ec57982_10032_1_1668 ec57982_10032_1_1285 (ec57982_10032_1_2652 C threshold m (ec57982_10032_1_1929 m) (ec57982_10032_1_2049 C m) ec57982_10032_1_1317 ec57982_10032_1_1337 (ec57982_10032_1_2637 C threshold m ec57982_10032_1_748 (ec57982_10032_1_1929 m) (ec57982_10032_1_2500 C threshold m) (ec57982_10032_1_2809 C threshold m)) (ec57982_10032_1_2637 C threshold m ec57982_10032_1_800 (ec57982_10032_1_2049 C m) (ec57982_10032_1_2525 C threshold m) (ec57982_10032_1_2792 C threshold m))) (ec57982_10032_1_2633 C threshold m ec57982_10032_1_701 (ec57982_10032_1_2151 C m) (ec57982_10032_1_2441 C threshold m) (ec57982_10032_1_2820 C threshold m)) (ec57982_10032_1_2228 C m (ec57982_10032_1_2146 C m (ec57982_10032_1_2031 m (ec57982_10032_1_2299 C threshold m genericMarker)) (ec57982_10032_1_2103 C m (ec57982_10032_1_2479 C threshold m genericMarker)))))))

private theorem ec57982_10032_1_3025 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) (Nat.add ec57982_10032_1_1779 ec57982_10032_1_1803) (Bool.or Bool.false Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2630 C m ec57982_10032_1_1779 ec57982_10032_1_1803 Bool.false Bool.true (ec57982_10032_1_2630 C m ec57982_10032_1_1578 ec57982_10032_1_1649 Bool.false Bool.false (ec57982_10032_1_2631 C m (ec57982_10032_1_1939 m) (ec57982_10032_1_1941 m) ec57982_10032_1_1192 ec57982_10032_1_1236 (ec57982_10032_1_2638 C m (ec57982_10032_1_1893 m) ec57982_10032_1_1123 (nat_lit 100) (ec57982_10032_1_2866 C m)) (ec57982_10032_1_2625 C m ec57982_10032_1_526 (ec57982_10032_1_1941 m) (ec57982_10032_1_2329 C m) (ec57982_10032_1_2845 C m)) (ec57982_10032_1_2033 m)) (ec57982_10032_1_2631 C m (ec57982_10032_1_2044 C m) (ec57982_10032_1_2052 C m) ec57982_10032_1_1350 ec57982_10032_1_1251 (ec57982_10032_1_2638 C m (ec57982_10032_1_2026 C m) ec57982_10032_1_1325 (nat_lit 60) (ec57982_10032_1_2626 C m ec57982_10032_1_755 (ec57982_10032_1_2026 C m) (ec57982_10032_1_2518 C m) (ec57982_10032_1_2807 C m))) (ec57982_10032_1_2625 C m ec57982_10032_1_588 (ec57982_10032_1_2052 C m) (ec57982_10032_1_2389 C m) (ec57982_10032_1_2840 C m)) (ec57982_10032_1_2119 C m))) (ec57982_10032_1_2903 C threshold m genericMarker)

private theorem ec57982_10032_1_3028 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) (Nat.add ec57982_10032_1_1791 ec57982_10032_1_1817) (Bool.or Bool.false Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2651 C threshold m ec57982_10032_1_1791 ec57982_10032_1_1817 Bool.false Bool.true (ec57982_10032_1_2651 C threshold m ec57982_10032_1_1696 ec57982_10032_1_1574 Bool.false Bool.false (ec57982_10032_1_2650 C threshold m ec57982_10032_1_1691 Bool.false (nat_lit 4123168604159) (ec57982_10032_1_2648 C threshold m (ec57982_10032_1_1943 C m) (ec57982_10032_1_1935 C m) ec57982_10032_1_1426 ec57982_10032_1_1386 (ec57982_10032_1_2637 C threshold m ec57982_10032_1_943 (ec57982_10032_1_1943 C m) (ec57982_10032_1_2616 C threshold m) (ec57982_10032_1_2636 C threshold m)) (ec57982_10032_1_2633 C threshold m ec57982_10032_1_906 (ec57982_10032_1_1935 C m) (ec57982_10032_1_2604 C threshold m) (ec57982_10032_1_2744 C threshold m)) (ec57982_10032_1_1953 C m))) (ec57982_10032_1_2650 C threshold m ec57982_10032_1_1563 Bool.false (nat_lit 47223664828696452136958) (ec57982_10032_1_2645 C threshold m ec57982_10032_1_804 (ec57982_10032_1_1109 threshold) ec57982_10032_1_1125 ec57982_10032_1_1210 (ec57982_10032_1_2646 C threshold m ec57982_10032_1_756 ec57982_10032_1_1073 (nat_lit 1048576) (ec57982_10032_1_2637 C threshold m ec57982_10032_1_21 ec57982_10032_1_756 ec57982_10032_1_419 (ec57982_10032_1_2865 C threshold m))) (ec57982_10032_1_2855 C threshold m) (ec57982_10032_1_1155 threshold ec57982_10032_1_756 (ec57982_10032_1_1128 threshold ec57982_10032_1_788 (ec57982_10032_1_7 threshold) (ec57982_10032_1_1671 threshold))).1))) (ec57982_10032_1_2987 C threshold m genericMarker)

private theorem ec57982_10032_1_3029 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) ec57982_10032_1_1854 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) (Nat.add ec57982_10032_1_1850 ec57982_10032_1_1854) (Bool.or Bool.true Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2651 C threshold m ec57982_10032_1_1850 ec57982_10032_1_1854 Bool.true Bool.true (ec57982_10032_1_3028 C threshold m genericMarker)

private theorem ec57982_10032_1_3037 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) (Nat.add ec57982_10032_1_1774 ec57982_10032_1_1845) (Bool.or Bool.true Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2630 C m ec57982_10032_1_1774 ec57982_10032_1_1845 Bool.true Bool.true (ec57982_10032_1_2630 C m ec57982_10032_1_1151 ec57982_10032_1_1724 Bool.true Bool.false (ec57982_10032_1_2639 C m ec57982_10032_1_1094 Bool.true (nat_lit 227278054087550284647628799) (ec57982_10032_1_2640 C m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_1036 (ec57982_10032_1_2635 C m) (ec57982_10032_1_2874 C m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec57982_10032_1_2630 C m ec57982_10032_1_1193 ec57982_10032_1_1638 Bool.false Bool.false (ec57982_10032_1_2639 C m ec57982_10032_1_1132 Bool.false (nat_lit 1835007) (ec57982_10032_1_2631 C m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_274 (nat_lit 0) ec57982_10032_1_1089 (ec57982_10032_1_2635 C m) (ec57982_10032_1_2625 C m ec57982_10032_1_65 ec57982_10032_1_274 ec57982_10032_1_470 (ec57982_10032_1_2867 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec57982_10032_1_2627 C m) (ec57982_10032_1_1975 C m) (ec57982_10032_1_1957 C m) ec57982_10032_1_1278 ec57982_10032_1_1297 (ec57982_10032_1_2626 C m ec57982_10032_1_680 (ec57982_10032_1_1975 C m) (ec57982_10032_1_2454 C m) (ec57982_10032_1_2831 C m)) (ec57982_10032_1_2625 C m ec57982_10032_1_720 (ec57982_10032_1_1957 C m) (ec57982_10032_1_2481 C m) (ec57982_10032_1_2819 C m)) (ec57982_10032_1_1980 C m)))) (ec57982_10032_1_3025 C threshold m genericMarker)

private theorem ec57982_10032_1_3038 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) ec57982_10032_1_1863 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) (Nat.add ec57982_10032_1_1859 ec57982_10032_1_1863) (Bool.or Bool.true Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2630 C m ec57982_10032_1_1859 ec57982_10032_1_1863 Bool.true Bool.true (ec57982_10032_1_3037 C threshold m genericMarker)

private theorem ec57982_10032_1_3044 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) (Nat.add ec57982_10032_1_1850 ec57982_10032_1_1854) (Bool.or Bool.true Bool.true) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_3029 C threshold m genericMarker (ec57982_10032_1_3024 C threshold m genericMarker)

private theorem ec57982_10032_1_3049 :
    ∀ (C : Nat) (threshold : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 594211596649183559567831728128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 594211596649183559567831728128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_983 d) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ ec57982_10032_1_2637 C threshold m

private theorem ec57982_10032_1_3050 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) ec57982_10032_1_319 (ec57982_10032_1_2240 C threshold m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ ec57982_10032_1_2854 C threshold m

private theorem ec57982_10032_1_3051 :
    ∀ (C : Nat) (threshold : Real) (m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) (Nat.mul (Nat.succ n) k) s :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ ec57982_10032_1_2650 C threshold m

private theorem ec57982_10032_1_3052 :
    ∀ (C : Nat) (threshold : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2643 C threshold m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2643 C threshold m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) (Nat.add k l) Bool.true :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ ec57982_10032_1_2644 C threshold m

private theorem ec57982_10032_1_3053 :
    ∀ (C : Nat) (threshold : Real) (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2643 C threshold m) (Nat.add k l) (Bool.or s t) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ ec57982_10032_1_2651 C threshold m

private theorem ec57982_10032_1_3054 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → Not (ec57982_10032_1_77 threshold (ec57982_10032_1_2099 C m)) → False :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) (h : Not (ec57982_10032_1_77 threshold (ec57982_10032_1_2099 C m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m) (Nat.add ec57982_10032_1_1858 ec57982_10032_1_1865) (ec57982_10032_1_3053 C threshold m ec57982_10032_1_1858 ec57982_10032_1_1865 Bool.true Bool.true (ec57982_10032_1_3053 C threshold m ec57982_10032_1_1788 ec57982_10032_1_1839 Bool.true Bool.true (ec57982_10032_1_3053 C threshold m ec57982_10032_1_1579 ec57982_10032_1_1692 Bool.false Bool.true (ec57982_10032_1_2645 C threshold m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) threshold) (ec57982_10032_1_1109 threshold) ec57982_10032_1_1218 ec57982_10032_1_1210 (ec57982_10032_1_2646 C threshold m threshold ec57982_10032_1_1166 (nat_lit 1048576) (ec57982_10032_1_3049 C threshold m ec57982_10032_1_187 threshold (ec57982_10032_1_3047 C m) (ec57982_10032_1_3050 C threshold m))) (ec57982_10032_1_2855 C threshold m) (ec57982_10032_1_1155 threshold threshold (ec57982_10032_1_1142 threshold ec57982_10032_1_788 (ec57982_10032_1_7 threshold) (ec57982_10032_1_1671 threshold))).1) (ec57982_10032_1_3053 C threshold m ec57982_10032_1_1154 ec57982_10032_1_1569 Bool.true Bool.true (ec57982_10032_1_3051 C threshold m ec57982_10032_1_1099 Bool.true (nat_lit 99034447552663946703113551871) (ec57982_10032_1_3052 C threshold m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_1022 (ec57982_10032_1_2647 C threshold m) (ec57982_10032_1_2873 C threshold m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec57982_10032_1_3051 C threshold m ec57982_10032_1_1550 Bool.true (nat_lit 1048575) (ec57982_10032_1_3052 C threshold m (ec57982_10032_1_3048 C m) threshold ec57982_10032_1_1145 ec57982_10032_1_1185 (ec57982_10032_1_3049 C threshold m ec57982_10032_1_130 (ec57982_10032_1_3048 C m) ec57982_10032_1_1139 (ec57982_10032_1_2860 C threshold m)) (ec57982_10032_1_2633 C threshold m ec57982_10032_1_187 threshold (ec57982_10032_1_3047 C m) (ec57982_10032_1_3050 C threshold m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe threshold (ec57982_10032_1_3048 C m) h))))) (ec57982_10032_1_2989 C threshold m genericMarker)) (ec57982_10032_1_3044 C threshold m genericMarker)) (@Eq.refl Bool Bool.true)

private theorem ec57982_10032_1_3055 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → ec57982_10032_1_77 threshold (ec57982_10032_1_2099 C m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ @Classical.byContradiction (ec57982_10032_1_77 threshold (ec57982_10032_1_2099 C m)) (ec57982_10032_1_3054 C threshold m genericMarker)

private theorem ec57982_10032_1_3056 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → And (ec57982_10032_1_2036 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m)))) → And (ec57982_10032_1_77 threshold (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_2036 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m))))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ @And.intro (ec57982_10032_1_77 threshold (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_2036 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m))))) (ec57982_10032_1_3055 C threshold m genericMarker)

private theorem ec57982_10032_1_3059 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_10032_1_151) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_641 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2764 C m

private theorem ec57982_10032_1_3062 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m)) (ec57982_10032_1_1918 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_641 ec57982_10032_1_386) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2735 C m

private theorem ec57982_10032_1_3063 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2438 C m

private theorem ec57982_10032_1_3064 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178147457411109320720384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178147457411109320720384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_641 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2422 C m

private theorem ec57982_10032_1_3065 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2056 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2056 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2056 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ ec57982_10032_1_2078 C m

private theorem ec57982_10032_1_3068 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2337 C m) ec57982_10032_1_237 (ec57982_10032_1_2337 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2341 C m

private theorem ec57982_10032_1_3070 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 377786436281829630672900) ec57982_10032_1_86 (ec57982_10032_1_2030 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_86 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2410 C m

private theorem ec57982_10032_1_3071 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 (ec57982_10032_1_2258 C m) ec57982_10032_1_23 (ec57982_10032_1_2063 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2507 C m

private theorem ec57982_10032_1_3072 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2337 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2337 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_237 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2345 C m

private theorem ec57982_10032_1_3073 :
    ∀ (C m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57982_10032_1_151) ec57982_10032_1_705 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec57982_10032_1_151)) (Nat.mul n ec57982_10032_1_705) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2442 C m

private theorem ec57982_10032_1_3075 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) ec57982_10032_1_834 (ec57982_10032_1_2552 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2791 C m

private theorem ec57982_10032_1_3076 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m) ec57982_10032_1_641 (ec57982_10032_1_2416 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2426 C m

private theorem ec57982_10032_1_3077 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2337 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2337 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_237 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2342 C m

private theorem ec57982_10032_1_3078 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2627 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2627 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ ec57982_10032_1_2640 C m

private theorem ec57982_10032_1_3080 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2337 C m) ec57982_10032_1_19 (ec57982_10032_1_2209 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2699 C m

private theorem ec57982_10032_1_3081 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829630672900) ec57982_10032_1_86 (ec57982_10032_1_2030 C m) ec57982_10032_1_86 (ec57982_10032_1_2030 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2058 C m

private theorem ec57982_10032_1_3082 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829630672900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 377786436281829630672900) ec57982_10032_1_86 (ec57982_10032_1_2030 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829630672900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 377786436281829630672900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 377786436281829630672900) ec57982_10032_1_86 (ec57982_10032_1_2030 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_86 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2059 C m

private theorem ec57982_10032_1_3083 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 909112216350201139450348900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 909112216350201139450348900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_1002 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2625 C m

private theorem ec57982_10032_1_3084 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 (ec57982_10032_1_2258 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 244) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 244) ec57982_10032_1_90 (ec57982_10032_1_2258 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_90 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2279 C m

private theorem ec57982_10032_1_3085 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m) ec57982_10032_1_386 (ec57982_10032_1_2205 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2736 C m

private theorem ec57982_10032_1_3086 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m) ec57982_10032_1_184 (ec57982_10032_1_2072 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2745 C m

private theorem ec57982_10032_1_3087 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 (ec57982_10032_1_2258 C m) ec57982_10032_1_90 (ec57982_10032_1_2258 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2285 C m

private theorem ec57982_10032_1_3088 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m) ec57982_10032_1_572 (ec57982_10032_1_2339 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2676 C m

private theorem ec57982_10032_1_3089 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ ec57982_10032_1_2639 C m

private theorem ec57982_10032_1_3090 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m)) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_641 (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2765 C m

private theorem ec57982_10032_1_3091 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2424 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2424 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2424 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2437 C m

private theorem ec57982_10032_1_3092 :
    ∀ (C m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2343 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2353 C m

private theorem ec57982_10032_1_3095 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 244) ec57982_10032_1_90 (ec57982_10032_1_2258 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 244) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 244) ec57982_10032_1_90 (ec57982_10032_1_2258 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_90 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2286 C m

private theorem ec57982_10032_1_3097 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2424 C m) (Nat.add k l) Bool.true :=
  fun (C m : Nat) ↦ ec57982_10032_1_2435 C m

private theorem ec57982_10032_1_3103 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2433 C m

private theorem ec57982_10032_1_3104 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2627 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2630 C m

private theorem ec57982_10032_1_3105 :
    ∀ (C m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2436 C m

private theorem ec57982_10032_1_3106 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 909112216350201139450348900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 909112216350201139450348900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_1002 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2626 C m

private theorem ec57982_10032_1_3108 :
    ∀ (C m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178147457411109320720384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178147457411109320720384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_641 d) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2423 C m

private theorem ec57982_10032_1_3111 :
    ∀ (C m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57982_10032_1_2424 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2429 C m

private theorem ec57982_10032_1_3113 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m) ec57982_10032_1_88 ec57982_10032_1_1173 :=
  fun (C m : Nat) ↦ ec57982_10032_1_2752 C m

private theorem ec57982_10032_1_3114 :
    ∀ (C m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_2337 C m) ec57982_10032_1_110 (ec57982_10032_1_2291 C m) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2615 C m

private theorem ec57982_10032_1_3115 :
    ∀ (C m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2343 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2343 C m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2343 C m) (Nat.add k l) (Bool.or s t) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2360 C m

private theorem ec57982_10032_1_3116 :
    ∀ (C m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2424 C m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57982_10032_1_2424 C m) (Nat.mul (Nat.succ n) k) s :=
  fun (C m : Nat) ↦ ec57982_10032_1_2439 C m

private theorem ec57982_10032_1_3118 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT ec57982_10032_1_247 (ec57982_10032_1_1918 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2811 C threshold m genericMarker

private theorem ec57982_10032_1_3119 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1893 m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2311 C threshold m genericMarker

private theorem ec57982_10032_1_3120 :
    ∀ (C m : Nat), Not (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) → @LT.lt Real Real.instLT (ec57982_10032_1_3060 C m) (ec57982_10032_1_3117 C m) :=
  fun (C m : Nat) (h : Not (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec57982_10032_1_3117 C m) (ec57982_10032_1_3060 C m) h

private theorem ec57982_10032_1_3121 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → Not (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_3060 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_3117 C m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) (h : Not (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec57982_10032_1_3060 C m) (ec57982_10032_1_3117 C m) (ec57982_10032_1_3120 C m h) (ec57982_10032_1_2613 C threshold m genericMarker)

private theorem ec57982_10032_1_3122 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → Not (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_78 C) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) (h : Not (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec57982_10032_1_78 C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_10032_1_78 C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec57982_10032_1_3117 C m) ec57982_10032_1_151 (ec57982_10032_1_1978 C m).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 377786436281829630672900) ec57982_10032_1_86 (ec57982_10032_1_2030 C m) (Nat.add ec57982_10032_1_744 ec57982_10032_1_544) ec57982_10032_1_151 (ec57982_10032_1_3117 C m) ec57982_10032_1_166 (ec57982_10032_1_158 ec57982_10032_1_66) (ec57982_10032_1_3070 C m) (ec57982_10032_1_3082 C m ec57982_10032_1_66 (ec57982_10032_1_3117 C m) ec57982_10032_1_467 (ec57982_10032_1_3081 C m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_3057 C m) ec57982_10032_1_744 ec57982_10032_1_544 Bool.true Bool.true (ec57982_10032_1_3065 C m ec57982_10032_1_258 (ec57982_10032_1_3117 C m) ec57982_10032_1_328 ec57982_10032_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_3057 C m) ec57982_10032_1_151 ec57982_10032_1_207 (nat_lit 94446609070457407668224) (ec57982_10032_1_3082 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 377786436281829630672900)) (ec57982_10032_1_2316 C m))) (ec57982_10032_1_2064 C m ec57982_10032_1_66 (ec57982_10032_1_3117 C m) ec57982_10032_1_467 (ec57982_10032_1_3081 C m)) (ec57982_10032_1_2911 C threshold m genericMarker (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec57982_10032_1_3060 C m) (ec57982_10032_1_3117 C m) (ec57982_10032_1_3120 C m h)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_3057 C m) ec57982_10032_1_307 Bool.true (nat_lit 94446609070457407668222) (ec57982_10032_1_3065 C m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_166 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_3057 C m)) (ec57982_10032_1_3070 C m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))

private theorem ec57982_10032_1_3123 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → Not (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) (h : Not (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m))) ↦ ec57982_10032_1_1952 C m (ec57982_10032_1_3122 C threshold m genericMarker h) (ec57982_10032_1_3119 C threshold m genericMarker)

private theorem ec57982_10032_1_3124 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → Not (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57982_10032_1_78 C) (ec57982_10032_1_1893 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_78 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1893 m))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) (h : Not (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m))) ↦ ec57982_10032_1_2054 C m (ec57982_10032_1_3123 C threshold m genericMarker h)

private theorem ec57982_10032_1_3125 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → Not (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) → False :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) (h : Not (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m) (Nat.add ec57982_10032_1_1741 ec57982_10032_1_1826) (ec57982_10032_1_3091 C m ec57982_10032_1_1741 ec57982_10032_1_1826 Bool.true Bool.true (ec57982_10032_1_3091 C m ec57982_10032_1_1568 ec57982_10032_1_1510 Bool.false Bool.true (ec57982_10032_1_3116 C m ec57982_10032_1_1553 Bool.false (nat_lit 327679) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_3101 C m) (ec57982_10032_1_2020 C m ec57982_10032_1_842) (ec57982_10032_1_3067 C m) ec57982_10032_1_1338 ec57982_10032_1_783 (ec57982_10032_1_3063 C m (ec57982_10032_1_3100 C m) ec57982_10032_1_842 ec57982_10032_1_982 ec57982_10032_1_793 (ec57982_10032_1_3064 C m ec57982_10032_1_572 (ec57982_10032_1_3100 C m) (ec57982_10032_1_3096 C m) (ec57982_10032_1_3076 C m)) (ec57982_10032_1_3103 C m ec57982_10032_1_802 ec57982_10032_1_752 (nat_lit 5) (ec57982_10032_1_3064 C m ec57982_10032_1_40 ec57982_10032_1_802 ec57982_10032_1_453 (ec57982_10032_1_3113 C m)))) (ec57982_10032_1_3108 C m ec57982_10032_1_88 (ec57982_10032_1_3067 C m) ec57982_10032_1_1173 (ec57982_10032_1_3086 C m)) (ec57982_10032_1_74 (nat_lit 5) (nat_lit 0) (ec57982_10032_1_3112 C m) (ec57982_10032_1_3079 C m) (ec57982_10032_1_3123 C threshold m genericMarker h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m) (Nat.add ec57982_10032_1_1859 ec57982_10032_1_1863) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec57982_10032_1_3112 C m)) (ec57982_10032_1_3079 C m) (Nat.mul (nat_lit 32) ec57982_10032_1_1390) (ec57982_10032_1_1009 ec57982_10032_1_720) (ec57982_10032_1_2634 C m (ec57982_10032_1_3112 C m) ec57982_10032_1_1390 (nat_lit 32) (ec57982_10032_1_2768 C m)) (ec57982_10032_1_3106 C m ec57982_10032_1_720 (ec57982_10032_1_3079 C m) (ec57982_10032_1_2481 C m) (ec57982_10032_1_2819 C m)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec57982_10032_1_3038 C threshold m genericMarker (ec57982_10032_1_3021 C threshold m genericMarker (ec57982_10032_1_3104 C m ec57982_10032_1_1810 ec57982_10032_1_1770 Bool.true Bool.true (ec57982_10032_1_3104 C m ec57982_10032_1_1610 ec57982_10032_1_1750 Bool.true Bool.false (ec57982_10032_1_3078 C m (ec57982_10032_1_3102 C m) (ec57982_10032_1_3094 C m) ec57982_10032_1_1212 ec57982_10032_1_1281 (ec57982_10032_1_3106 C m ec57982_10032_1_344 (ec57982_10032_1_3102 C m) (ec57982_10032_1_2172 m) (ec57982_10032_1_2853 C m)) (ec57982_10032_1_3083 C m ec57982_10032_1_680 (ec57982_10032_1_3094 C m) (ec57982_10032_1_2454 C m) (ec57982_10032_1_2831 C m)) (ec57982_10032_1_3121 C threshold m genericMarker h)) (ec57982_10032_1_3089 C m ec57982_10032_1_1744 Bool.false (nat_lit 1835007) (ec57982_10032_1_2631 C m (ec57982_10032_1_3066 C m) (ec57982_10032_1_3100 C m) ec57982_10032_1_1623 ec57982_10032_1_1409 (ec57982_10032_1_2632 C m (ec57982_10032_1_143 C) (ec57982_10032_1_1918 m) ec57982_10032_1_1342 ec57982_10032_1_1189 (ec57982_10032_1_3106 C m ec57982_10032_1_792 (ec57982_10032_1_143 C) (ec57982_10032_1_3107 C m) (ec57982_10032_1_3075 C m)) (ec57982_10032_1_2863 C m)) (ec57982_10032_1_3083 C m ec57982_10032_1_949 (ec57982_10032_1_3100 C m) (ec57982_10032_1_2609 C m) (ec57982_10032_1_2629 C m)) (ec57982_10032_1_3124 C threshold m genericMarker h)))) (ec57982_10032_1_3104 C m ec57982_10032_1_1618 ec57982_10032_1_1559 Bool.false Bool.true (ec57982_10032_1_3089 C m ec57982_10032_1_1602 Bool.false (nat_lit 1835007) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_2627 C m) ec57982_10032_1_274 (ec57982_10032_1_143 C) ec57982_10032_1_1078 ec57982_10032_1_1353 (ec57982_10032_1_3106 C m ec57982_10032_1_65 ec57982_10032_1_274 ec57982_10032_1_470 (ec57982_10032_1_2867 C m)) (ec57982_10032_1_3083 C m ec57982_10032_1_792 (ec57982_10032_1_143 C) (ec57982_10032_1_3107 C m) (ec57982_10032_1_3075 C m)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec57982_10032_1_151 (ec57982_10032_1_78 C) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules C).2 (ec57982_10032_1_3122 C threshold m genericMarker h)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec57982_10032_1_3089 C m ec57982_10032_1_1532 Bool.true (nat_lit 12320767) (ec57982_10032_1_3078 C m ec57982_10032_1_247 (ec57982_10032_1_1918 m) ec57982_10032_1_1091 ec57982_10032_1_1176 (ec57982_10032_1_2638 C m ec57982_10032_1_151 ec57982_10032_1_1030 (nat_lit 18446744073709551616) (ec57982_10032_1_3106 C m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 909112216350201139450348900)) (ec57982_10032_1_2870 C m))) (ec57982_10032_1_3083 C m ec57982_10032_1_183 (ec57982_10032_1_1918 m) (ec57982_10032_1_2011 m) (ec57982_10032_1_2859 C m)) (ec57982_10032_1_3118 C threshold m genericMarker))))))))))) (ec57982_10032_1_3091 C m ec57982_10032_1_809 ec57982_10032_1_1261 Bool.true Bool.true (ec57982_10032_1_3116 C m ec57982_10032_1_742 Bool.true (nat_lit 6044536864352777321660415) (ec57982_10032_1_3097 C m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_711 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_3101 C m)) (ec57982_10032_1_3090 C m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec57982_10032_1_3116 C m ec57982_10032_1_1233 Bool.true (nat_lit 16383) (ec57982_10032_1_3097 C m ec57982_10032_1_254 ec57982_10032_1_838 ec57982_10032_1_753 ec57982_10032_1_780 (ec57982_10032_1_3073 C m (nat_lit 69) (ec57982_10032_1_3059 C m)) (ec57982_10032_1_3111 C m ec57982_10032_1_802 ec57982_10032_1_758 (nat_lit 100) (ec57982_10032_1_3108 C m ec57982_10032_1_40 ec57982_10032_1_802 ec57982_10032_1_453 (ec57982_10032_1_3113 C m))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)))) (ec57982_10032_1_3091 C m ec57982_10032_1_1760 ec57982_10032_1_1721 Bool.true Bool.true (ec57982_10032_1_3091 C m ec57982_10032_1_1575 ec57982_10032_1_1570 Bool.true Bool.false (ec57982_10032_1_3116 C m ec57982_10032_1_1567 Bool.true (nat_lit 4) (ec57982_10032_1_3097 C m (ec57982_10032_1_2035 m) (ec57982_10032_1_2010 m) ec57982_10032_1_978 ec57982_10032_1_1268 (ec57982_10032_1_3103 C m (ec57982_10032_1_2004 m) ec57982_10032_1_930 (nat_lit 65536) (ec57982_10032_1_3064 C m ec57982_10032_1_482 (ec57982_10032_1_2004 m) (ec57982_10032_1_3074 C m) (ec57982_10032_1_3088 C m))) (ec57982_10032_1_3105 C m (ec57982_10032_1_1918 m) ec57982_10032_1_282 ec57982_10032_1_912 ec57982_10032_1_745 (ec57982_10032_1_3062 C m) (ec57982_10032_1_3111 C m ec57982_10032_1_151 ec57982_10032_1_711 (nat_lit 1048576) (ec57982_10032_1_3090 C m))) (ec57982_10032_1_2445 C threshold m genericMarker))) (ec57982_10032_1_3116 C m ec57982_10032_1_1555 Bool.false (nat_lit 327679) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec57982_10032_1_3101 C m) (ec57982_10032_1_3067 C m) (ec57982_10032_1_224 C (ec57982_10032_1_2004 m)) ec57982_10032_1_791 ec57982_10032_1_1343 (ec57982_10032_1_3064 C m ec57982_10032_1_88 (ec57982_10032_1_3067 C m) ec57982_10032_1_1173 (ec57982_10032_1_3086 C m)) (ec57982_10032_1_3105 C m (ec57982_10032_1_143 C) (ec57982_10032_1_2004 m) ec57982_10032_1_844 ec57982_10032_1_935 (ec57982_10032_1_3108 C m ec57982_10032_1_184 (ec57982_10032_1_143 C) (ec57982_10032_1_3069 C m) (ec57982_10032_1_3085 C m)) (ec57982_10032_1_3108 C m ec57982_10032_1_482 (ec57982_10032_1_2004 m) (ec57982_10032_1_3074 C m) (ec57982_10032_1_3088 C m))) ((ec57982_10032_1_2021 C m).2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_3094 C m) (ec57982_10032_1_3079 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_3102 C m) (ec57982_10032_1_3094 C m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_3102 C m) (ec57982_10032_1_358 (ec57982_10032_1_2337 C m) (ec57982_10032_1_635 ec57982_10032_1_1346) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_3102 C m) (nat_lit 0) ec57982_10032_1_362 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec57982_10032_1_3110 C m)) (ec57982_10032_1_3077 C m (nat_lit 1) (ec57982_10032_1_3102 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec57982_10032_1_3080 C m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec57982_10032_1_3115 C m ec57982_10032_1_555 ec57982_10032_1_1346 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_3110 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_1941 m) (nat_lit 0) ec57982_10032_1_435 (ec57982_10032_1_3092 C m) (ec57982_10032_1_3072 C m ec57982_10032_1_19 (ec57982_10032_1_1941 m) (ec57982_10032_1_3098 C m) (ec57982_10032_1_3114 C m)) (ec57982_10032_1_2543 m (ec57982_10032_1_2219 m (ec57982_10032_1_2207 m (ec57982_10032_1_2600 m (ec57982_10032_1_3119 C threshold m genericMarker))) (ec57982_10032_1_2697 m)))) (ec57982_10032_1_3115 C m ec57982_10032_1_651 ec57982_10032_1_1141 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57982_10032_1_3110 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_3093 C m) (nat_lit 0) ec57982_10032_1_577 (ec57982_10032_1_3092 C m) (ec57982_10032_1_3072 C m ec57982_10032_1_110 (ec57982_10032_1_3093 C m) (ec57982_10032_1_3058 C m) (ec57982_10032_1_3068 C m)) (ec57982_10032_1_2068 C m (ec57982_10032_1_205 (ec57982_10032_1_2258 C m) (Nat.add ec57982_10032_1_542 ec57982_10032_1_743) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_3093 C m) (nat_lit 0) ec57982_10032_1_382 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec57982_10032_1_3061 C m)) (ec57982_10032_1_3095 C m ec57982_10032_1_23 (ec57982_10032_1_3093 C m) (ec57982_10032_1_3099 C m) (ec57982_10032_1_3087 C m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_3061 C m) ec57982_10032_1_542 ec57982_10032_1_743 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_3061 C m) ec57982_10032_1_333 Bool.true (nat_lit 59) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57982_10032_1_3061 C m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57982_10032_1_3109 C m) (nat_lit 0) ec57982_10032_1_235 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_3061 C m)) (ec57982_10032_1_3084 C m (nat_lit 1) (ec57982_10032_1_3109 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 244)) (ec57982_10032_1_3071 C m)) (ec57982_10032_1_2725 C m (ec57982_10032_1_2314 C m (ec57982_10032_1_2657 C m (ec57982_10032_1_3119 C threshold m genericMarker)) (ec57982_10032_1_2312 C m (ec57982_10032_1_2698 C m (ec57982_10032_1_2521 C threshold m genericMarker)) (ec57982_10032_1_2751 C m (ec57982_10032_1_2483 C threshold m genericMarker))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_3061 C m) (ec57982_10032_1_2044 C m) (ec57982_10032_1_3093 C m) ec57982_10032_1_311 ec57982_10032_1_392 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_3061 C m) (ec57982_10032_1_3109 C m) ec57982_10032_1_167 (nat_lit 60) (ec57982_10032_1_3095 C m (nat_lit 1) (ec57982_10032_1_3109 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 244)) (ec57982_10032_1_3071 C m))) (ec57982_10032_1_3084 C m ec57982_10032_1_23 (ec57982_10032_1_3093 C m) (ec57982_10032_1_3099 C m) (ec57982_10032_1_3087 C m)) (ec57982_10032_1_2119 C m)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_3110 C m) (ec57982_10032_1_2204 C m) (ec57982_10032_1_3102 C m) ec57982_10032_1_913 ec57982_10032_1_338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_10032_1_3110 C m) (ec57982_10032_1_1941 m) (ec57982_10032_1_3093 C m) ec57982_10032_1_451 ec57982_10032_1_583 (ec57982_10032_1_3077 C m ec57982_10032_1_19 (ec57982_10032_1_1941 m) (ec57982_10032_1_3098 C m) (ec57982_10032_1_3114 C m)) (ec57982_10032_1_3077 C m ec57982_10032_1_110 (ec57982_10032_1_3093 C m) (ec57982_10032_1_3058 C m) (ec57982_10032_1_3068 C m))) (ec57982_10032_1_3072 C m (nat_lit 1) (ec57982_10032_1_3102 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec57982_10032_1_3080 C m)) (ec57982_10032_1_2658 C threshold m genericMarker)))))) (ec57982_10032_1_3121 C threshold m genericMarker h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec57982_10032_1_3094 C m) (ec57982_10032_1_3079 C m) (ec57982_10032_1_1980 C m))))))) (ec57982_10032_1_3091 C m ec57982_10032_1_1596 ec57982_10032_1_1309 Bool.false Bool.true (ec57982_10032_1_3116 C m ec57982_10032_1_1577 Bool.false (nat_lit 327679) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57982_10032_1_3101 C m) (ec57982_10032_1_3066 C m) (ec57982_10032_1_3100 C m) ec57982_10032_1_1328 ec57982_10032_1_981 (ec57982_10032_1_3063 C m (ec57982_10032_1_143 C) (ec57982_10032_1_1918 m) ec57982_10032_1_848 ec57982_10032_1_910 (ec57982_10032_1_3064 C m ec57982_10032_1_184 (ec57982_10032_1_143 C) (ec57982_10032_1_3069 C m) (ec57982_10032_1_3085 C m)) (ec57982_10032_1_3064 C m ec57982_10032_1_386 (ec57982_10032_1_1918 m) (ec57982_10032_1_2205 C m) (ec57982_10032_1_2726 C m))) (ec57982_10032_1_3108 C m ec57982_10032_1_572 (ec57982_10032_1_3100 C m) (ec57982_10032_1_3096 C m) (ec57982_10032_1_3076 C m)) (ec57982_10032_1_3124 C threshold m genericMarker h))) (ec57982_10032_1_3116 C m ec57982_10032_1_1280 Bool.true (nat_lit 327674) (ec57982_10032_1_3097 C m ec57982_10032_1_247 (ec57982_10032_1_1918 m) ec57982_10032_1_763 ec57982_10032_1_912 (ec57982_10032_1_3073 C m (nat_lit 18446744073709551616) (ec57982_10032_1_3059 C m)) (ec57982_10032_1_3062 C m) (ec57982_10032_1_3118 C threshold m genericMarker)))))) (@Eq.refl Bool Bool.true)

private theorem ec57982_10032_1_3126 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ @Classical.byContradiction (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) (ec57982_10032_1_3125 C threshold m genericMarker)

private theorem ec57982_10032_1_3127 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → And (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m)) → And (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ @And.intro (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m))) (ec57982_10032_1_3126 C threshold m genericMarker)

private theorem ec57982_10032_1_3446 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → And (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_3127 C threshold m genericMarker (ec57982_10032_1_3445_q846 C threshold m genericMarker)

private theorem ec57982_10032_1_3447 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → And (ec57982_10032_1_2036 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m)))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_3020 C threshold m genericMarker (ec57982_10032_1_3446 C threshold m genericMarker)

private theorem ec57982_10032_1_3448 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → And (ec57982_10032_1_77 threshold (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_2036 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m))))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_3056 C threshold m genericMarker (ec57982_10032_1_3447 C threshold m genericMarker)

private theorem ec57982_10032_1_3449 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → And (ec57982_10032_1_341 (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_77 threshold (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_2036 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_1948 C m (ec57982_10032_1_2099 C m)) (And (ec57982_10032_1_20 (ec57982_10032_1_2267 C m) (ec57982_10032_1_1915 C m)) (ec57982_10032_1_20 (ec57982_10032_1_2217 C m) (ec57982_10032_1_1906 m)))))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ ec57982_10032_1_2970 C threshold m genericMarker (ec57982_10032_1_3448 C threshold m genericMarker)

private theorem ec57982_10032_1_3450 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → @Exists Real (ec57982_10032_1_2455 C threshold m) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ @Exists.intro Real (ec57982_10032_1_2455 C threshold m) (ec57982_10032_1_2099 C m) (ec57982_10032_1_3449 C threshold m genericMarker)

private theorem ec57982_10032_1_3451 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → And (ec57982_10032_1_341 (ec57982_10032_1_1881 m)) (@Exists Real (ec57982_10032_1_2455 C threshold m)) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ @And.intro (ec57982_10032_1_341 (ec57982_10032_1_1881 m)) (@Exists Real (ec57982_10032_1_2455 C threshold m)) (@Classical.byContradiction (ec57982_10032_1_341 (ec57982_10032_1_1881 m)) fun (h : Not (ec57982_10032_1_341 (ec57982_10032_1_1881 m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4194308) ec57982_10032_1_114 ec57982_10032_1_861 (Nat.add ec57982_10032_1_706 ec57982_10032_1_1068) (ec57982_10032_1_1054 ec57982_10032_1_706 ec57982_10032_1_1068 Bool.true Bool.true (ec57982_10032_1_1057 ec57982_10032_1_288 ec57982_10032_1_151 ec57982_10032_1_398 ec57982_10032_1_169 (ec57982_10032_1_1015 ec57982_10032_1_47 ec57982_10032_1_288 ec57982_10032_1_478 ec57982_10032_1_1046) ec57982_10032_1_1712 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec57982_10032_1_288 (ec57982_10032_1_1893 m) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec57982_10032_1_288 (nat_lit 2) (ec57982_10032_1_1893 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec57982_10032_1_288 (nat_lit 2) (ec57982_10032_1_57 m) (@id (ec57982_10032_1_424 (ec57982_10032_1_57 m)) (@ec57982_10032_1_136 ec57982_10032_1_683 ec57982_10032_1_808 m (ec57982_10032_1_1898 C threshold m genericMarker).2)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec57982_10032_1_1893 m) ec57982_10032_1_151 (ec57982_10032_1_190 (ec57982_10032_1_1881 m) h)))) (ec57982_10032_1_1054 ec57982_10032_1_543 ec57982_10032_1_747 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57982_10032_1_1014 ec57982_10032_1_401 Bool.true (nat_lit 1048574) (ec57982_10032_1_1057 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec57982_10032_1_1014) ec57982_10032_1_1712 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec57982_10032_1_1014 ec57982_10032_1_282 ec57982_10032_1_288 ec57982_10032_1_312 ec57982_10032_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57982_10032_1_1014 ec57982_10032_1_151 ec57982_10032_1_234 (nat_lit 1048576) (ec57982_10032_1_1015 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec57982_10032_1_1599)) (ec57982_10032_1_1032 ec57982_10032_1_47 ec57982_10032_1_288 ec57982_10032_1_478 ec57982_10032_1_1046) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec57982_10032_1_288 (nat_lit 1048576) ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec57982_10032_1_288)).1))) (@Eq.refl Bool Bool.true)) (ec57982_10032_1_3450 C threshold m genericMarker)

private theorem ec57982_10032_1_3452 :
    ∀ (C : Nat) (threshold : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m → And (ec57982_10032_1_293 m) (And (ec57982_10032_1_341 (ec57982_10032_1_1881 m)) (@Exists Real (ec57982_10032_1_2455 C threshold m))) :=
  fun (C : Nat) (threshold : Real) (m : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec57982_10032_1_55 (ec57982_10032_1_1868 C threshold) m) ↦ @And.intro (ec57982_10032_1_293 m) (And (ec57982_10032_1_341 (ec57982_10032_1_1881 m)) (@Exists Real (ec57982_10032_1_2455 C threshold m))) (@Classical.byContradiction (ec57982_10032_1_293 m) fun (h : Not (ec57982_10032_1_293 m)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 8388616) ec57982_10032_1_174 (ec57982_10032_1_2039 m) (Nat.add ec57982_10032_1_1200 ec57982_10032_1_1229) (ec57982_10032_1_2093 m ec57982_10032_1_1200 ec57982_10032_1_1229 Bool.false Bool.true (ec57982_10032_1_2093 m ec57982_10032_1_580 ec57982_10032_1_890 Bool.false Bool.false (ec57982_10032_1_2097 m (ec57982_10032_1_57 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_449 (nat_lit 0) (ec57982_10032_1_2077 m ec57982_10032_1_28 (ec57982_10032_1_57 m) ec57982_10032_1_427 (ec57982_10032_1_2322 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec57982_10032_1_2079 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec57982_10032_1_237 (ec57982_10032_1_1945 m) (Nat.add ec57982_10032_1_814 ec57982_10032_1_1138) (ec57982_10032_1_57 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_435 (nat_lit 0) (ec57982_10032_1_1963 m ec57982_10032_1_19 (ec57982_10032_1_57 m) ec57982_10032_1_481 (ec57982_10032_1_2223 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_1962 m)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57982_10032_1_1962 m) ec57982_10032_1_814 ec57982_10032_1_1138 Bool.false Bool.false (ec57982_10032_1_1983 m ec57982_10032_1_261 ec57982_10032_1_151 ec57982_10032_1_583 ec57982_10032_1_338 (ec57982_10032_1_1967 m ec57982_10032_1_110 ec57982_10032_1_261 (ec57982_10032_1_1887 m) (ec57982_10032_1_1966 m)) (ec57982_10032_1_1963 m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec57982_10032_1_2318 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec57982_10032_1_261 ec57982_10032_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec57982_10032_1_261 ec57982_10032_1_151 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec57982_10032_1_138)))) (ec57982_10032_1_1983 m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_57 m) ec57982_10032_1_151) ec57982_10032_1_261 ec57982_10032_1_806 ec57982_10032_1_577 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57982_10032_1_1962 m) (ec57982_10032_1_57 m) ec57982_10032_1_151 ec57982_10032_1_451 ec57982_10032_1_362 (ec57982_10032_1_1967 m ec57982_10032_1_19 (ec57982_10032_1_57 m) ec57982_10032_1_481 (ec57982_10032_1_2223 m)) (ec57982_10032_1_1967 m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec57982_10032_1_2318 m))) (ec57982_10032_1_1963 m ec57982_10032_1_110 ec57982_10032_1_261 (ec57982_10032_1_1887 m) (ec57982_10032_1_1966 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe ec57982_10032_1_138 m h).2)))) (ec57982_10032_1_2097 m ec57982_10032_1_245 ec57982_10032_1_788 ec57982_10032_1_530 ec57982_10032_1_601 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57982_10032_1_2079 m) ec57982_10032_1_151 ec57982_10032_1_399 (nat_lit 2097152) (ec57982_10032_1_2077 m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8388616)) (ec57982_10032_1_2420 m))) (ec57982_10032_1_2082 m ec57982_10032_1_127 ec57982_10032_1_788 (ec57982_10032_1_1925 m) (ec57982_10032_1_2070 m)) (ec57982_10032_1_334 ec57982_10032_1_1493 ec57982_10032_1_1384 ec57982_10032_1_245 ec57982_10032_1_788 ec57982_10032_1_440 ec57982_10032_1_610 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec57982_10032_1_1549 ec57982_10032_1_151 ec57982_10032_1_364 (nat_lit 2097152) (ec57982_10032_1_1543 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec57982_10032_1_1831)) (ec57982_10032_1_1541 ec57982_10032_1_109 ec57982_10032_1_788 ec57982_10032_1_1147 ec57982_10032_1_1548) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57982_10032_1_1549 ec57982_10032_1_916 ec57982_10032_1_940 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57982_10032_1_1549 ec57982_10032_1_832 Bool.false (nat_lit 1048575) (ec57982_10032_1_1552 ec57982_10032_1_289 ec57982_10032_1_756 ec57982_10032_1_531 ec57982_10032_1_486 (ec57982_10032_1_1557 ec57982_10032_1_151 ec57982_10032_1_337 (nat_lit 2) (ec57982_10032_1_1541 (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec57982_10032_1_1831)) (ec57982_10032_1_1543 ec57982_10032_1_43 ec57982_10032_1_756 ec57982_10032_1_458 ec57982_10032_1_1796) ec57982_10032_1_1449)) (ec57982_10032_1_1552 ec57982_10032_1_804 ec57982_10032_1_788 ec57982_10032_1_631 ec57982_10032_1_627 (ec57982_10032_1_1557 ec57982_10032_1_756 ec57982_10032_1_532 (nat_lit 1048576) (ec57982_10032_1_1541 ec57982_10032_1_43 ec57982_10032_1_756 ec57982_10032_1_458 ec57982_10032_1_1796)) (ec57982_10032_1_1543 ec57982_10032_1_109 ec57982_10032_1_788 ec57982_10032_1_1147 ec57982_10032_1_1548) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec57982_10032_1_788 (nat_lit 1048576) ec57982_10032_1_756 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec57982_10032_1_788)).1))))) (ec57982_10032_1_2093 m ec57982_10032_1_636 ec57982_10032_1_905 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57982_10032_1_2079 m) ec57982_10032_1_431 Bool.true (nat_lit 2097151) (ec57982_10032_1_2112 m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57982_10032_1_151 (nat_lit 0) ec57982_10032_1_396 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57982_10032_1_2079 m)) (ec57982_10032_1_2082 m (nat_lit 1) ec57982_10032_1_151 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8388616)) (ec57982_10032_1_2420 m)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec57982_10032_1_2112 m ec57982_10032_1_788 (ec57982_10032_1_57 m) ec57982_10032_1_594 ec57982_10032_1_516 (ec57982_10032_1_2077 m ec57982_10032_1_127 ec57982_10032_1_788 (ec57982_10032_1_1925 m) (ec57982_10032_1_2070 m)) (ec57982_10032_1_2082 m ec57982_10032_1_28 (ec57982_10032_1_57 m) ec57982_10032_1_427 (ec57982_10032_1_2322 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.true ec57982_10032_1_788 (nat_lit 3) (ec57982_10032_1_57 m) (@id (ec57982_10032_1_863 (ec57982_10032_1_57 m)) (@ec57982_10032_1_136 ec57982_10032_1_1001 ec57982_10032_1_1134 m (ec57982_10032_1_1898 C threshold m genericMarker).1)))))) (@Eq.refl Bool Bool.true)) (ec57982_10032_1_3451 C threshold m genericMarker)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- For large `m`, one can choose the parameter `B` for all the re-splits so as to have
small enough error after summing (`m ^ C` calls per lane), strong enough new walls, and
width bounds still polylogarithmic. -/
theorem eventually_settings (C : ℕ) (threshold : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      1 ≤ m ∧ 1 ≤ Real.log m ∧
      ∃ B : ℝ,
        1 ≤ B ∧ threshold ≤ B ∧
        ((m : ℝ) * (m : ℝ) ^ C) ^ 60 ≤ B ∧
        Real.log m ^ C ≤ B ∧
        Real.log m ^ C + 10000 * Real.log B ^ 2 ≤ Real.log m ^ (C + 5) ∧
        (m : ℝ) ^ C * (1 / B) ≤ 1 / (m : ℝ) ^ 100 := by
  exact (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.enter Nat ec57982_10032_1_55 (fun (m : Nat) ↦ And (ec57982_10032_1_293 m) (And (ec57982_10032_1_341 (ec57982_10032_1_3453 m)) (@Exists Real fun (B : Real) ↦ And (ec57982_10032_1_341 B) (And (ec57982_10032_1_77 threshold B) (And (ec57982_10032_1_20 (ec57982_10032_1_546 (ec57982_10032_1_180 (ec57982_10032_1_57 m) (ec57982_10032_1_3458 C m)) ec57982_10032_1_94) B) (And (ec57982_10032_1_20 (ec57982_10032_1_3459 C m) B) (And (ec57982_10032_1_20 (ec57982_10032_1_186 (ec57982_10032_1_3459 C m) (ec57982_10032_1_922 (ec57982_10032_1_546 (Real.log B) ec57982_10032_1_117))) (ec57982_10032_1_3455 m (ec57982_10032_1_619 C))) (ec57982_10032_1_20 (ec57982_10032_1_180 (ec57982_10032_1_3458 C m) (ec57982_10032_1_652 B)) (ec57982_10032_1_652 (ec57982_10032_1_3454 m ec57982_10032_1_120)))))))))) (ec57982_10032_1_1868 C threshold) (ec57982_10032_1_3452 C threshold))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

/-! ## Production of localized seeds -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Birth NumberField Primes

variable {K : Type} [Field K] [NumberField K] {n C : ℕ}

variable {Q : DigitPrime K} {sa : ScaleParams}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

/-- Produce localized seeds from raw seeds. -/
theorem CanRawSeed.toCanSeed_q846_oai [FiniteRead]
    (h : CanRawSeed Q sa H J) (split : Fan.SplittingThm) :
    CanSeed Q sa H J := by
  obtain ⟨C, h⟩ := h
  obtain ⟨threshold, hsp⟩ := split K
  refine ⟨C + 5, ?_⟩
  filter_upwards [h, Scale.tendsto_m.eventually (SeedBank.eventually_settings C threshold)]
    with s hs hsettings
  obtain ⟨hm, hl, B, hB, hB', hz, hw, hc, herr⟩ := hsettings
  intro d hd F hF
  filter_upwards [hs d hd F hF] with n hn
  obtain ⟨E, _, _, V, o, ho⟩ := hn
  let S : State := ⟨E, V⟩
  obtain ⟨bank, hb⟩ := ho.bank
  have hq : 1 ≤ (Q.q : ℝ) := by exact_mod_cast Q.prime_q.one_lt.le
  obtain ⟨T, f, hf, bank', hb'⟩ := SeedBank.exists_split_q846 (S := S) hb hq hm hl
    (hsp B hB') hB hz hw hc
  have he : n * ((s.m : ℝ) ^ C * (1 / B)) + n * (C / d.R) ≤ n * (↑(C + 5 : ℕ) / d.R) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc
      _ ≤ 1 / d.R + C / d.R := by
        gcongr
        exact herr.trans (one_div_le_one_div_of_le d.R_pos d.R_upper)
      _ ≤ _ := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ d.R_pos.le
        push_cast
        linarith only
  refine ⟨T.E, inferInstance, inferInstance, T.view, (fun i ↦ o i ∘ f), ?_⟩
  refine ⟨?_, ho.standalone.pull hf he, ?_, bank', hb'⟩
  · obtain ⟨b, hb⟩ := hf.nominal
    linarith only [he, ho.birth, (hb.interval H).2, (hb.interval J).1]
  · intro i e
    exact (ho.height i (f e)).mono (pow_le_pow_right₀ d.one_le_log_R (Nat.le_add_right ..))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.CanRawSeed.toCanSeed_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.CanRawSeed.toCanSeed_q846_oai
