-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin.near_sector_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:57:52.142712+00:00
-- url     : https://prove2.me/submissions/c4b37b32-2db9-4f87-994a-6bdccc4bef8a

import Lean
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_20.hex_e2.Def_OAIQ846ER022
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

local infixl:65 " +ₗ " => RealTerm.add

-- The shape of the following lemmas is used by a light-weight rule parser.
section

private theorem weak_mul {x y : ℝ} (hy : 1 ≤ y) :
    L b (x * y) ≤ L b x + L b y := by
  by_cases e : x = 0
  · have := L_le (b := b) zero_lt_one hy
    rw [e, zero_mul]
    rw [log_one_rule] at this
    exact le_add_of_nonneg_right this
  · exact (L_mul e (zero_lt_one.trans_le hy).ne').le

theorem weak_mul_rules (b : Bool) (x y : ℝ) :
    (1 ≤ y → L b (x * y) ≤ L b x +ₗ L b y) ∧
    (1 ≤ x → L b (x * y) ≤ L b x +ₗ L b y) :=
  ⟨weak_mul, fun h => by rw [RealTerm.add, add_comm, mul_comm]; exact weak_mul h⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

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

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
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

theorem splitGuard (a b : ℝ) (h : a ≤ b → False) (g : b < a → False) : False :=
  (le_or_gt a b).elim h g

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_BinGeometry
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometry of the regular bins

* Bin count and width bounds.
* Open sector characterization.
* Negative and positive input bins.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

variable {q : ℕ} (p : Params q)

theorem cut_zero : p.fan.cut 0 = -p.U := by simp [fan]

theorem cut_last : p.fan.cut (Fin.last _) = p.U := by
  change -p.U + p.mesh * (p.count : ℝ) = _
  rw [mesh, div_mul_cancel₀ _ (Nat.cast_pos.mpr p.count_pos).ne']
  ring

variable {p} {P : Plane}

namespace Bin

variable {i : p.Bin}

theorem reg.neg_U_le_lo (h : i.reg) : -p.U ≤ i.lo := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  rw [← cut_zero]
  exact p.fan.mono (Fin.zero_le _)

theorem reg.hi_le_U (h : i.reg) : i.hi ≤ p.U := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  rw [← cut_last]
  exact p.fan.mono (Fin.le_last _)

theorem reg.abs_le (h : i.reg) {t : ℝ} (ht : t ∈ i.I) : |t| ≤ p.U :=
  _root_.abs_le.mpr ⟨h.neg_U_le_lo.trans ht.1, ht.2.trans h.hi_le_U⟩

private theorem inner_x : ⟪p.fan.x, P⟫ = P 0 := by
  simp [fan, PiLp.inner_apply, Fin.sum_univ_two]

private theorem inner_y : ⟪p.fan.y, P⟫ = P 1 := by
  simp [fan, PiLp.inner_apply, Fin.sum_univ_two]

/-- For regular bins, the open sector is exactly the open interval of
slopes in the positive-horizontal half-plane. -/
theorem reg.sector_iff (h : i.reg) :
    P ∈ i.sector ↔ 0 < P 0 ∧ slope P ∈ Ioo i.lo i.hi := by
  obtain ⟨j, rfl⟩ := reg_iff.mp h
  simp only [_root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin.sector, Fan.inside, mem_ofPred_eq, inner_x, inner_y,
    slope, mem_Ioo, lo, hi]
  refine and_congr_right fun h => ?_
  rw [lt_div_iff₀ h, div_lt_iff₀ h]

theorem reg.sector (h : i.reg) (hP : P ∈ i.sector) :
    0 < P 0 ∧ slope P ∈ i.I :=
  (h.sector_iff.mp hP).imp_right fun h => ⟨h.1.le, h.2.le⟩

end Bin

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Fraction
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometry of the horizontal fraction test

For separated bins the ratio used in Definition t:retention is stable:
if some triple in the bins is good, every other triple satisfies the
same estimate with twice the tolerance. As a consequence, when two
input momenta in those sectors (also allowing very small inputs) sum to a
momentum in the retained output sector, each factor receives nearly the
desired horizontal momentum. We give an absolute error estimate when the
total horizontal momentum is bounded.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin

variable {q : ℕ} {p : Params q} {x y w : p.Bin} {n : ℕ} {a b c : ℝ}

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {P X Y : Plane}

private theorem ec9403_4037_1_10 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec9403_4037_1_28 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) n)) (@LT.lt Real Real.instLT (ec9403_4037_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) n)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec9403_4037_1_14 q p)

private theorem ec9403_4037_1_42 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_14 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_14 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_14 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_14 q p) → @LE.le Real Real.instLE (ec9403_4037_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec9403_4037_1_14 q p)

private theorem ec9403_4037_1_49 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0)

private theorem ec9403_4037_1_101 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec9403_4037_1_123 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec9403_4037_1_80) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec9403_4037_1_80 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec9403_4037_1_80 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1956) ec9403_4037_1_80

private theorem ec9403_4037_1_125 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec9403_4037_1_80), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec9403_4037_1_80 s ec9403_4037_1_80 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1956) ec9403_4037_1_80

private theorem ec9403_4037_1_128 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec9403_4037_1_80) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec9403_4037_1_80 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec9403_4037_1_80 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1956) ec9403_4037_1_80

private theorem ec9403_4037_1_139 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec9403_4037_1_80) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec9403_4037_1_80 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec9403_4037_1_80 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1956) ec9403_4037_1_80 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec9403_4037_1_80 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1956) ec9403_4037_1_80

private theorem ec9403_4037_1_145 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec9403_4037_1_80) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec9403_4037_1_80 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec9403_4037_1_80 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1956) ec9403_4037_1_80

private theorem ec9403_4037_1_193 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec9403_4037_1_196 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec9403_4037_1_45) (@Nat.cast Real Real.instNatCast (ec9403_4037_1_16 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec9403_4037_1_45 (ec9403_4037_1_16 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_ge q p)

private theorem ec9403_4037_1_198 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec9403_4037_1_225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_14 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) ec9403_4037_1_56)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) ec9403_4037_1_56)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec9403_4037_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_14 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_14 q p) → @LE.le Real Real.instLE (ec9403_4037_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) ec9403_4037_1_56) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec9403_4037_1_42 q p ec9403_4037_1_56 (@Eq.refl Bool Bool.true)).2

private theorem ec9403_4037_1_226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_14 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) ec9403_4037_1_50)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) ec9403_4037_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec9403_4037_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_14 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_14 q p) → @LE.le Real Real.instLE (ec9403_4037_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) ec9403_4037_1_50) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec9403_4037_1_42 q p ec9403_4037_1_50 (@Eq.refl Bool Bool.true)).2

private theorem ec9403_4037_1_227 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_14 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) ec9403_4037_1_40)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) ec9403_4037_1_40)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec9403_4037_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_14 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_14 q p) → @LE.le Real Real.instLE (ec9403_4037_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) ec9403_4037_1_40) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec9403_4037_1_42 q p ec9403_4037_1_40 (@Eq.refl Bool Bool.true)).2

private theorem ec9403_4037_1_229 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) ec9403_4037_1_39)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec9403_4037_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_14 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec9403_4037_1_42 q p ec9403_4037_1_39 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec9403_4037_1_230 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) ec9403_4037_1_40)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec9403_4037_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_14 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec9403_4037_1_227 q p).2.1

private theorem ec9403_4037_1_231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) ec9403_4037_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec9403_4037_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_14 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec9403_4037_1_226 q p).2.1

private theorem ec9403_4037_1_232 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) ec9403_4037_1_56)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec9403_4037_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_14 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec9403_4037_1_225 q p).2.1

private theorem ec9403_4037_1_289 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec9403_4037_1_273 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_273 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_273 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec9403_4037_1_273 q p))) (And (@LT.lt Real Real.instLT (ec9403_4037_1_273 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec9403_4037_1_273 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_273 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec9403_4037_1_273 q p))) (@LE.le Real Real.instLE (ec9403_4037_1_273 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec9403_4037_1_273 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec9403_4037_1_273 q p)

private theorem ec9403_4037_1_291 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_273 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec9403_4037_1_273 q p))) (And (@LT.lt Real Real.instLT (ec9403_4037_1_273 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec9403_4037_1_273 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_273 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec9403_4037_1_273 q p))) (@LE.le Real Real.instLE (ec9403_4037_1_273 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec9403_4037_1_273 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec9403_4037_1_289 q p).2

private theorem ec9403_4037_1_292 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec9403_4037_1_273 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_273 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec9403_4037_1_289 q p).1

private theorem ec9403_4037_1_323 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec9403_4037_1_294 q p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec9403_4037_1_294 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec9403_4037_1_294 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_49 (nat_lit 1) (ec9403_4037_1_294 q p)

private theorem ec9403_4037_1_328 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec9403_4037_1_268 ec9403_4037_1_39) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec9403_4037_1_39) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec9403_4037_1_39) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec9403_4037_1_268 ec9403_4037_1_39 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec9403_4037_1_343 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec9403_4037_1_282) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec9403_4037_1_58)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec9403_4037_1_282 ec9403_4037_1_58 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec9403_4037_1_380 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec9403_4037_1_98 ec9403_4037_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec9403_4037_1_98 ec9403_4037_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_98 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7312) ec9403_4037_1_98 ec9403_4037_1_335

private theorem ec9403_4037_1_382 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec9403_4037_1_98 ec9403_4037_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec9403_4037_1_98 ec9403_4037_1_335) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_98 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7312) ec9403_4037_1_98 ec9403_4037_1_335

private theorem ec9403_4037_1_383 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec9403_4037_1_98 ec9403_4037_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec9403_4037_1_98 ec9403_4037_1_335 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7312) ec9403_4037_1_98 ec9403_4037_1_335

private theorem ec9403_4037_1_385 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec9403_4037_1_98 ec9403_4037_1_335 ec9403_4037_1_98 ec9403_4037_1_335 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7312) ec9403_4037_1_98 ec9403_4037_1_335

private theorem ec9403_4037_1_389 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_4037_1_386 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_4037_1_386 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec9403_4037_1_386

private theorem ec9403_4037_1_392 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec9403_4037_1_386 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec9403_4037_1_386 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec9403_4037_1_386

private theorem ec9403_4037_1_394 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_4037_1_386 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_4037_1_386 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec9403_4037_1_386

private theorem ec9403_4037_1_395 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_4037_1_48 ec9403_4037_1_360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_4037_1_48 ec9403_4037_1_360) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec9403_4037_1_48 ec9403_4037_1_360

private theorem ec9403_4037_1_397 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_4037_1_48 ec9403_4037_1_360 ec9403_4037_1_48 ec9403_4037_1_360 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec9403_4037_1_48 ec9403_4037_1_360

private theorem ec9403_4037_1_398 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_4037_1_48 ec9403_4037_1_360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_4037_1_48 ec9403_4037_1_360) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec9403_4037_1_48 ec9403_4037_1_360

private theorem ec9403_4037_1_401 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468) ec9403_4037_1_55 (ec9403_4037_1_362 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206468) ec9403_4037_1_55 (ec9403_4037_1_362 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_55 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 73786976294838206468) ec9403_4037_1_55 (ec9403_4037_1_362 q p)

private theorem ec9403_4037_1_403 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468) ec9403_4037_1_55 (ec9403_4037_1_362 q p) ec9403_4037_1_55 (ec9403_4037_1_362 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 73786976294838206468) ec9403_4037_1_55 (ec9403_4037_1_362 q p)

private theorem ec9403_4037_1_411 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468) ec9403_4037_1_55 (ec9403_4037_1_362 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206468) ec9403_4037_1_55 (ec9403_4037_1_362 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_55 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 73786976294838206468) ec9403_4037_1_55 (ec9403_4037_1_362 q p)

private theorem ec9403_4037_1_413 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec9403_4037_1_38 (ec9403_4037_1_367 q p) ec9403_4037_1_38 (ec9403_4037_1_367 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec9403_4037_1_38 (ec9403_4037_1_367 q p)

private theorem ec9403_4037_1_414 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_412 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_412 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_412 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec9403_4037_1_412 q p)

private theorem ec9403_4037_1_416 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec9403_4037_1_38 (ec9403_4037_1_367 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec9403_4037_1_38 (ec9403_4037_1_367 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_38 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec9403_4037_1_38 (ec9403_4037_1_367 q p)

private theorem ec9403_4037_1_417 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec9403_4037_1_38 (ec9403_4037_1_367 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec9403_4037_1_38 (ec9403_4037_1_367 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_38 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec9403_4037_1_38 (ec9403_4037_1_367 q p)

private theorem ec9403_4037_1_457 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec9403_4037_1_118 ec9403_4037_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec9403_4037_1_118 ec9403_4037_1_415 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2468) ec9403_4037_1_118 ec9403_4037_1_415

private theorem ec9403_4037_1_459 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec9403_4037_1_118 ec9403_4037_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec9403_4037_1_118 ec9403_4037_1_415) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_118 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2468) ec9403_4037_1_118 ec9403_4037_1_415

private theorem ec9403_4037_1_460 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec9403_4037_1_118 ec9403_4037_1_415 ec9403_4037_1_118 ec9403_4037_1_415 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2468) ec9403_4037_1_118 ec9403_4037_1_415

private theorem ec9403_4037_1_461 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec9403_4037_1_118 ec9403_4037_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec9403_4037_1_118 ec9403_4037_1_415) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_118 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2468) ec9403_4037_1_118 ec9403_4037_1_415

private theorem ec9403_4037_1_466 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_4037_1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_4037_1_463 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec9403_4037_1_463 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec9403_4037_1_463

private theorem ec9403_4037_1_467 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec9403_4037_1_463 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec9403_4037_1_463 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec9403_4037_1_463 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec9403_4037_1_463

private theorem ec9403_4037_1_468 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec9403_4037_1_463 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec9403_4037_1_463 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec9403_4037_1_463

private theorem ec9403_4037_1_469 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_4037_1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_4037_1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec9403_4037_1_463

private theorem ec9403_4037_1_470 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_4037_1_463 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_4037_1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec9403_4037_1_463

private theorem ec9403_4037_1_474 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec9403_4037_1_78 ec9403_4037_1_432 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec9403_4037_1_78 ec9403_4037_1_432) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_78 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec9403_4037_1_78 ec9403_4037_1_432

private theorem ec9403_4037_1_475 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec9403_4037_1_78 ec9403_4037_1_432 ec9403_4037_1_78 ec9403_4037_1_432 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec9403_4037_1_78 ec9403_4037_1_432

private theorem ec9403_4037_1_478 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec9403_4037_1_78 ec9403_4037_1_432 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec9403_4037_1_78 ec9403_4037_1_432) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_78 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec9403_4037_1_78 ec9403_4037_1_432

private theorem ec9403_4037_1_480 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec9403_4037_1_78 ec9403_4037_1_432 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec9403_4037_1_78 ec9403_4037_1_432 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec9403_4037_1_78 ec9403_4037_1_432

private theorem ec9403_4037_1_484 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_4037_1_482 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_4037_1_482 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec9403_4037_1_482

private theorem ec9403_4037_1_485 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_4037_1_482 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_4037_1_482 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec9403_4037_1_482 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec9403_4037_1_482

private theorem ec9403_4037_1_486 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_4037_1_482 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_4037_1_482 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec9403_4037_1_482

private theorem ec9403_4037_1_487 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec9403_4037_1_74 (ec9403_4037_1_440 q p) ec9403_4037_1_74 (ec9403_4037_1_440 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 237768) ec9403_4037_1_74 (ec9403_4037_1_440 q p)

private theorem ec9403_4037_1_489 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 237768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec9403_4037_1_74 (ec9403_4037_1_440 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 237768) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec9403_4037_1_74 (ec9403_4037_1_440 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 237768) ec9403_4037_1_74 (ec9403_4037_1_440 q p)

private theorem ec9403_4037_1_490 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 237768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec9403_4037_1_74 (ec9403_4037_1_440 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 237768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237768) ec9403_4037_1_74 (ec9403_4037_1_440 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_74 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 237768) ec9403_4037_1_74 (ec9403_4037_1_440 q p)

private theorem ec9403_4037_1_491 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec9403_4037_1_32 ec9403_4037_1_447 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec9403_4037_1_32 ec9403_4037_1_447) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec9403_4037_1_32 ec9403_4037_1_447

private theorem ec9403_4037_1_495 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 237768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec9403_4037_1_74 (ec9403_4037_1_440 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 237768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 237768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 237768) ec9403_4037_1_74 (ec9403_4037_1_440 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_74 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 237768) ec9403_4037_1_74 (ec9403_4037_1_440 q p)

private theorem ec9403_4037_1_496 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec9403_4037_1_32 ec9403_4037_1_447 ec9403_4037_1_32 ec9403_4037_1_447 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec9403_4037_1_32 ec9403_4037_1_447

private theorem ec9403_4037_1_497 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec9403_4037_1_32 ec9403_4037_1_447 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec9403_4037_1_32 ec9403_4037_1_447) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec9403_4037_1_32 ec9403_4037_1_447

private theorem ec9403_4037_1_498 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_488 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_488 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec9403_4037_1_488 q p)

private theorem ec9403_4037_1_499 :
    @LE.le Real Real.instLE ec9403_4037_1_58 ec9403_4037_1_282 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec9403_4037_1_282 ec9403_4037_1_58 ec9403_4037_1_343

private theorem ec9403_4037_1_500 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_488 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_488 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_4037_1_488 q p)

private theorem ec9403_4037_1_501 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_488 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_488 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec9403_4037_1_488 q p)

private theorem ec9403_4037_1_508 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_275 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_396 X) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_275 q p) → @LT.lt Real Real.instLT (ec9403_4037_1_396 X) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec9403_4037_1_275 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_396 X) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec9403_4037_1_275 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec9403_4037_1_396 X) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_275 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_396 X) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_275 q p) → @LE.le Real Real.instLE (ec9403_4037_1_396 X) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec9403_4037_1_275 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_396 X) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec9403_4037_1_275 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec9403_4037_1_396 X) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_275 q p) → @LE.le Real Real.instLE (ec9403_4037_1_275 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_396 X) → @LE.le Real Real.instLE (ec9403_4037_1_396 X) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_275 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_396 X)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_275 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_396 X)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X)

private theorem ec9403_4037_1_512 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_275 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_396 X) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_275 q p) → @LE.le Real Real.instLE (ec9403_4037_1_396 X) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec9403_4037_1_275 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_396 X) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec9403_4037_1_275 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec9403_4037_1_396 X) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_275 q p) → @LE.le Real Real.instLE (ec9403_4037_1_275 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec9403_4037_1_396 X) → @LE.le Real Real.instLE (ec9403_4037_1_396 X) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_275 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_396 X)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_275 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_396 X)))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (ec9403_4037_1_508 q p X).2.2.2.2

private theorem ec9403_4037_1_517 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec9403_4037_1_361) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec9403_4037_1_361 Bool.false (nat_lit 10000) (nat_lit 1) ec9403_4037_1_328

private theorem ec9403_4037_1_525 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec9403_4037_1_80 ec9403_4037_1_510 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec9403_4037_1_80 ec9403_4037_1_510) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_80 d) :=
  ec9403_4037_1_145 ec9403_4037_1_510

private theorem ec9403_4037_1_526 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec9403_4037_1_80 ec9403_4037_1_510 ec9403_4037_1_80 ec9403_4037_1_510 :=
  ec9403_4037_1_125 ec9403_4037_1_510

private theorem ec9403_4037_1_527 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec9403_4037_1_80 ec9403_4037_1_510 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec9403_4037_1_80 ec9403_4037_1_510 d t :=
  ec9403_4037_1_123 ec9403_4037_1_510

private theorem ec9403_4037_1_530 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec9403_4037_1_80 ec9403_4037_1_510 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec9403_4037_1_80 ec9403_4037_1_510) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_80 d) :=
  ec9403_4037_1_128 ec9403_4037_1_510

private theorem ec9403_4037_1_531 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec9403_4037_1_80 (ec9403_4037_1_513 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec9403_4037_1_80 (ec9403_4037_1_513 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_123 (ec9403_4037_1_513 q p)

private theorem ec9403_4037_1_532 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_4037_1_529 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_4037_1_529 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec9403_4037_1_529

private theorem ec9403_4037_1_533 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec9403_4037_1_80 (ec9403_4037_1_513 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec9403_4037_1_80 (ec9403_4037_1_513 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_80 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_145 (ec9403_4037_1_513 q p)

private theorem ec9403_4037_1_535 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_4037_1_529 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_4037_1_529 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec9403_4037_1_529

private theorem ec9403_4037_1_536 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec9403_4037_1_80 (ec9403_4037_1_513 q p) ec9403_4037_1_80 (ec9403_4037_1_513 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_125 (ec9403_4037_1_513 q p)

private theorem ec9403_4037_1_537 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec9403_4037_1_80 (ec9403_4037_1_513 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec9403_4037_1_80 (ec9403_4037_1_513 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_80 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_128 (ec9403_4037_1_513 q p)

private theorem ec9403_4037_1_540 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_534 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_534 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_4037_1_534 q p)

private theorem ec9403_4037_1_541 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_534 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_534 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec9403_4037_1_534 q p)

private theorem ec9403_4037_1_543 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_534 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_534 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_534 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_4037_1_534 q p)

private theorem ec9403_4037_1_548 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec9403_4037_1_23 (ec9403_4037_1_528 q p X) ec9403_4037_1_23 (ec9403_4037_1_528 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4) ec9403_4037_1_23 (ec9403_4037_1_528 q p X)

private theorem ec9403_4037_1_570 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 114724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 114724) ec9403_4037_1_148 (ec9403_4037_1_552 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 114724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 114724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 114724) ec9403_4037_1_148 (ec9403_4037_1_552 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_148 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 114724) ec9403_4037_1_148 (ec9403_4037_1_552 q p)

private theorem ec9403_4037_1_571 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 114724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 114724) ec9403_4037_1_148 (ec9403_4037_1_552 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 114724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 114724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 114724) ec9403_4037_1_148 (ec9403_4037_1_552 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 114724) ec9403_4037_1_148 (ec9403_4037_1_552 q p)

private theorem ec9403_4037_1_572 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 114724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 114724) ec9403_4037_1_148 (ec9403_4037_1_552 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 114724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 114724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 114724) ec9403_4037_1_148 (ec9403_4037_1_552 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_148 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 114724) ec9403_4037_1_148 (ec9403_4037_1_552 q p)

private theorem ec9403_4037_1_574 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 114724) ec9403_4037_1_148 (ec9403_4037_1_552 q p) ec9403_4037_1_148 (ec9403_4037_1_552 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 114724) ec9403_4037_1_148 (ec9403_4037_1_552 q p)

private theorem ec9403_4037_1_576 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_575 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_575 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec9403_4037_1_575 q p)

private theorem ec9403_4037_1_577 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_575 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_575 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_575 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_4037_1_575 q p)

private theorem ec9403_4037_1_578 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_575 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_575 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_575 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_4037_1_575 q p)

private theorem ec9403_4037_1_580 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_575 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_575 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec9403_4037_1_575 q p)

private theorem ec9403_4037_1_593 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec9403_4037_1_98 ec9403_4037_1_335 ec9403_4037_1_44 ec9403_4037_1_274 :=
  ec9403_4037_1_383 ec9403_4037_1_44 ec9403_4037_1_30 ec9403_4037_1_274 ec9403_4037_1_385

private theorem ec9403_4037_1_601 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec9403_4037_1_396 X) (ec9403_4037_1_516 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_4037_1_396 X) (ec9403_4037_1_516 q p X)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec9403_4037_1_396 X) (ec9403_4037_1_516 q p X)

private theorem ec9403_4037_1_609 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_4037_1_48 ec9403_4037_1_360 ec9403_4037_1_24 ec9403_4037_1_157 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec9403_4037_1_48 ec9403_4037_1_360 ec9403_4037_1_24 ec9403_4037_1_266 ec9403_4037_1_157 ec9403_4037_1_397

private theorem ec9403_4037_1_613 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468) ec9403_4037_1_55 (ec9403_4037_1_362 q p) ec9403_4037_1_25 ec9403_4037_1_167 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 73786976294838206468) ec9403_4037_1_55 (ec9403_4037_1_362 q p) ec9403_4037_1_25 (ec9403_4037_1_271 q p) ec9403_4037_1_167 (ec9403_4037_1_403 q p)

private theorem ec9403_4037_1_616 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec9403_4037_1_38 (ec9403_4037_1_367 q p) ec9403_4037_1_22 (ec9403_4037_1_315 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec9403_4037_1_38 (ec9403_4037_1_367 q p) ec9403_4037_1_22 (ec9403_4037_1_35 q p) (ec9403_4037_1_315 q p) (ec9403_4037_1_413 q p)

private theorem ec9403_4037_1_630 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec9403_4037_1_118 ec9403_4037_1_415 ec9403_4037_1_75 ec9403_4037_1_339 :=
  ec9403_4037_1_457 ec9403_4037_1_75 ec9403_4037_1_27 ec9403_4037_1_339 ec9403_4037_1_460

private theorem ec9403_4037_1_632 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec9403_4037_1_78 ec9403_4037_1_432 ec9403_4037_1_52 ec9403_4037_1_370 :=
  ec9403_4037_1_480 ec9403_4037_1_52 ec9403_4037_1_30 ec9403_4037_1_370 ec9403_4037_1_475

private theorem ec9403_4037_1_635 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec9403_4037_1_74 (ec9403_4037_1_440 q p) ec9403_4037_1_36 (ec9403_4037_1_281 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_489 q p ec9403_4037_1_36 (ec9403_4037_1_288 q p) (ec9403_4037_1_281 q p) (ec9403_4037_1_487 q p)

private theorem ec9403_4037_1_636 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec9403_4037_1_98 ec9403_4037_1_335 ec9403_4037_1_5 ec9403_4037_1_173 :=
  ec9403_4037_1_383 ec9403_4037_1_5 ec9403_4037_1_27 ec9403_4037_1_173 ec9403_4037_1_593

private theorem ec9403_4037_1_637 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec9403_4037_1_32 ec9403_4037_1_447 ec9403_4037_1_21 ec9403_4037_1_161 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec9403_4037_1_32 ec9403_4037_1_447 ec9403_4037_1_21 ec9403_4037_1_361 ec9403_4037_1_161 ec9403_4037_1_496

private theorem ec9403_4037_1_638 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206468) ec9403_4037_1_55 (ec9403_4037_1_362 q p)) ec9403_4037_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_55 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_401 q p (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206468)) (ec9403_4037_1_613 q p)

private theorem ec9403_4037_1_648 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec9403_4037_1_80 ec9403_4037_1_510 ec9403_4037_1_47 ec9403_4037_1_277 :=
  ec9403_4037_1_527 ec9403_4037_1_47 ec9403_4037_1_373 ec9403_4037_1_277 ec9403_4037_1_526

private theorem ec9403_4037_1_649 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec9403_4037_1_80 (ec9403_4037_1_513 q p) ec9403_4037_1_47 (ec9403_4037_1_285 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_531 q p ec9403_4037_1_47 ec9403_4037_1_373 (ec9403_4037_1_285 q p) (ec9403_4037_1_536 q p)

private theorem ec9403_4037_1_657 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec9403_4037_1_118 ec9403_4037_1_415 ec9403_4037_1_43 ec9403_4037_1_278 :=
  ec9403_4037_1_457 ec9403_4037_1_43 ec9403_4037_1_31 ec9403_4037_1_278 ec9403_4037_1_630

private theorem ec9403_4037_1_658 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 237768) ec9403_4037_1_74 (ec9403_4037_1_440 q p) ec9403_4037_1_13 ec9403_4037_1_177 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_489 q p ec9403_4037_1_13 (ec9403_4037_1_35 q p) ec9403_4037_1_177 (ec9403_4037_1_635 q p)

private theorem ec9403_4037_1_660 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec9403_4037_1_78 ec9403_4037_1_432 ec9403_4037_1_1 ec9403_4037_1_171 :=
  ec9403_4037_1_480 ec9403_4037_1_1 ec9403_4037_1_282 ec9403_4037_1_171 ec9403_4037_1_632

private theorem ec9403_4037_1_662 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_92 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X)

private theorem ec9403_4037_1_663 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X) ec9403_4037_1_92 (ec9403_4037_1_661 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X)

private theorem ec9403_4037_1_664 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X)

private theorem ec9403_4037_1_666 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_92 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X)

private theorem ec9403_4037_1_667 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_665 q p X) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec9403_4037_1_665 q p X)

private theorem ec9403_4037_1_668 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_665 q p X) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_665 q p X) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_665 q p X) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_4037_1_665 q p X)

private theorem ec9403_4037_1_669 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 114724) ec9403_4037_1_148 (ec9403_4037_1_552 q p) ec9403_4037_1_96 ec9403_4037_1_448 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_571 q p ec9403_4037_1_96 (ec9403_4037_1_288 q p) ec9403_4037_1_448 (ec9403_4037_1_574 q p)

private theorem ec9403_4037_1_674 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_121 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X)

private theorem ec9403_4037_1_675 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_121 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X)

private theorem ec9403_4037_1_676 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X)

private theorem ec9403_4037_1_678 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X)

private theorem ec9403_4037_1_679 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_677 q p X) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_677 q p X) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_677 q p X) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_4037_1_677 q p X)

private theorem ec9403_4037_1_680 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_677 q p X) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_677 q p X) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec9403_4037_1_677 q p X)

private theorem ec9403_4037_1_681 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_677 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_677 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_4037_1_677 q p X)

private theorem ec9403_4037_1_682 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec9403_4037_1_80 ec9403_4037_1_510 ec9403_4037_1_4 ec9403_4037_1_178 :=
  ec9403_4037_1_527 ec9403_4037_1_4 ec9403_4037_1_29 ec9403_4037_1_178 ec9403_4037_1_648

private theorem ec9403_4037_1_683 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_677 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_677 q p X) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_677 q p X) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec9403_4037_1_677 q p X)

private theorem ec9403_4037_1_684 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec9403_4037_1_80 (ec9403_4037_1_513 q p) ec9403_4037_1_4 ec9403_4037_1_178 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_531 q p ec9403_4037_1_4 (ec9403_4037_1_35 q p) ec9403_4037_1_178 (ec9403_4037_1_649 q p)

private theorem ec9403_4037_1_685 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec9403_4037_1_118 ec9403_4037_1_415 ec9403_4037_1_17 ec9403_4037_1_137 :=
  ec9403_4037_1_457 ec9403_4037_1_17 ec9403_4037_1_58 ec9403_4037_1_137 ec9403_4037_1_657

private theorem ec9403_4037_1_686 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec9403_4037_1_118 ec9403_4037_1_415) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9403_4037_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_118 ec9403_4037_1_17) :=
  ec9403_4037_1_461 ec9403_4037_1_17 ec9403_4037_1_58 ec9403_4037_1_137 ec9403_4037_1_657

private theorem ec9403_4037_1_695 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 114724) ec9403_4037_1_148 (ec9403_4037_1_552 q p) ec9403_4037_1_53 ec9403_4037_1_301 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_571 q p ec9403_4037_1_53 ec9403_4037_1_282 ec9403_4037_1_301 (ec9403_4037_1_669 q p)

private theorem ec9403_4037_1_703 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 114724) ec9403_4037_1_148 (ec9403_4037_1_552 q p) ec9403_4037_1_11 ec9403_4037_1_168 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_571 q p ec9403_4037_1_11 ec9403_4037_1_116 ec9403_4037_1_168 (ec9403_4037_1_695 q p)

private theorem ec9403_4037_1_706 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5804752) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5804752) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X)

private theorem ec9403_4037_1_708 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5804752) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5804752) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_322 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X)

private theorem ec9403_4037_1_709 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5804752) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5804752) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5804752) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_322 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X)

private theorem ec9403_4037_1_710 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X) ec9403_4037_1_322 (ec9403_4037_1_704 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X)

private theorem ec9403_4037_1_711 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec9403_4037_1_707 q p X)

private theorem ec9403_4037_1_712 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec9403_4037_1_707 q p X)

private theorem ec9403_4037_1_713 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_4037_1_707 q p X)

private theorem ec9403_4037_1_714 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec9403_4037_1_707 q p X)

private theorem ec9403_4037_1_715 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_4037_1_707 q p X)

private theorem ec9403_4037_1_716 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_4037_1_707 q p X)

private theorem ec9403_4037_1_717 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec9403_4037_1_707 q p X)

private theorem ec9403_4037_1_718 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec9403_4037_1_707 q p X)

private theorem ec9403_4037_1_721 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) (ec9403_4037_1_35 q p) ec9403_4037_1_444 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec9403_4037_1_35 q p)) (Nat.mul n ec9403_4037_1_444) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_711 q p X (ec9403_4037_1_35 q p) ec9403_4037_1_444

private theorem ec9403_4037_1_722 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 114724) ec9403_4037_1_148 (ec9403_4037_1_552 q p)) ec9403_4037_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_148 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_572 q p (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 114724)) (ec9403_4037_1_703 q p)

private theorem ec9403_4037_1_726 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22594224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22594224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_349 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)

private theorem ec9403_4037_1_727 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22594224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22594224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_349 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)

private theorem ec9403_4037_1_728 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)

private theorem ec9403_4037_1_729 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22594224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22594224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22594224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)

private theorem ec9403_4037_1_730 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_4037_1_725 q p X)

private theorem ec9403_4037_1_731 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec9403_4037_1_725 q p X)

private theorem ec9403_4037_1_732 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec9403_4037_1_725 q p X)

private theorem ec9403_4037_1_733 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec9403_4037_1_725 q p X)

private theorem ec9403_4037_1_734 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec9403_4037_1_725 q p X)

private theorem ec9403_4037_1_735 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec9403_4037_1_725 q p X)

private theorem ec9403_4037_1_736 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_4037_1_725 q p X)

private theorem ec9403_4037_1_737 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec9403_4037_1_725 q p X)

private theorem ec9403_4037_1_738 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_4037_1_725 q p X)

private theorem ec9403_4037_1_739 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (ec9403_4037_1_35 q p) ec9403_4037_1_464 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec9403_4037_1_35 q p)) (Nat.mul n ec9403_4037_1_464) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_733 q p X (ec9403_4037_1_35 q p) ec9403_4037_1_464

private theorem ec9403_4037_1_740 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X) ec9403_4037_1_48 (ec9403_4037_1_622 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_664 q p X ec9403_4037_1_48 (ec9403_4037_1_610 q p X) (ec9403_4037_1_622 q p X) (ec9403_4037_1_663 q p X)

private theorem ec9403_4037_1_743 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) ec9403_4037_1_93 (ec9403_4037_1_634 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_678 q p X ec9403_4037_1_93 (ec9403_4037_1_610 q p X) (ec9403_4037_1_634 q p X) (ec9403_4037_1_676 q p X)

private theorem ec9403_4037_1_745 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_4037_1_266 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec9403_4037_1_48 ec9403_4037_1_360 (Nat.add ec9403_4037_1_197 ec9403_4037_1_262) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_4037_1_266 (nat_lit 0) (ec9403_4037_1_62 ec9403_4037_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec9403_4037_1_399) (ec9403_4037_1_395 ec9403_4037_1_24 ec9403_4037_1_266 ec9403_4037_1_157 ec9403_4037_1_397) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec9403_4037_1_399 ec9403_4037_1_197 ec9403_4037_1_262 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec9403_4037_1_399 ec9403_4037_1_124 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec9403_4037_1_399 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_4037_1_58 (nat_lit 0) ec9403_4037_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec9403_4037_1_399) (ec9403_4037_1_398 (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec9403_4037_1_609) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec9403_4037_1_399 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec9403_4037_1_58) ec9403_4037_1_266 ec9403_4037_1_140 ec9403_4037_1_129 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec9403_4037_1_399 ec9403_4037_1_58 ec9403_4037_1_85 (nat_lit 2) (ec9403_4037_1_395 (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec9403_4037_1_609)) (ec9403_4037_1_398 ec9403_4037_1_24 ec9403_4037_1_266 ec9403_4037_1_157 ec9403_4037_1_397) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec9403_4037_1_266 ec9403_4037_1_58 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))

private theorem ec9403_4037_1_746 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X) ec9403_4037_1_24 (ec9403_4037_1_523 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_664 q p X ec9403_4037_1_24 (ec9403_4037_1_456 X) (ec9403_4037_1_523 q p X) (ec9403_4037_1_740 q p X)

private theorem ec9403_4037_1_747 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X)) (ec9403_4037_1_294 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_121 ec9403_4037_1_37) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_675 q p X ec9403_4037_1_37 (ec9403_4037_1_294 q p) (ec9403_4037_1_623 q p X) (ec9403_4037_1_743 q p X)

private theorem ec9403_4037_1_748 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) ec9403_4037_1_37 (ec9403_4037_1_623 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_678 q p X ec9403_4037_1_37 (ec9403_4037_1_294 q p) (ec9403_4037_1_623 q p X) (ec9403_4037_1_743 q p X)

private theorem ec9403_4037_1_749 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_4037_1_361 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec9403_4037_1_32 ec9403_4037_1_447 (Nat.add ec9403_4037_1_194 ec9403_4037_1_269) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_4037_1_361 (nat_lit 0) (ec9403_4037_1_66 ec9403_4037_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec9403_4037_1_492) (ec9403_4037_1_491 ec9403_4037_1_21 ec9403_4037_1_361 ec9403_4037_1_161 ec9403_4037_1_496) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec9403_4037_1_492 ec9403_4037_1_194 ec9403_4037_1_269 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec9403_4037_1_492 ec9403_4037_1_138 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec9403_4037_1_492 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_4037_1_58 (nat_lit 0) ec9403_4037_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec9403_4037_1_492) (ec9403_4037_1_497 (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec9403_4037_1_637) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec9403_4037_1_492 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec9403_4037_1_58) ec9403_4037_1_361 ec9403_4037_1_120 ec9403_4037_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec9403_4037_1_492 ec9403_4037_1_58 ec9403_4037_1_79 (nat_lit 10000) (ec9403_4037_1_491 (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec9403_4037_1_637)) (ec9403_4037_1_497 ec9403_4037_1_21 ec9403_4037_1_361 ec9403_4037_1_161 ec9403_4037_1_496) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec9403_4037_1_361 ec9403_4037_1_58 Bool.false (nat_lit 10000) (nat_lit 0) ec9403_4037_1_328)))

private theorem ec9403_4037_1_750 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_4037_1_14 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_4037_1_361 (ec9403_4037_1_14 q p) ec9403_4037_1_749 (ec9403_4037_1_10 q p)

private theorem ec9403_4037_1_751 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec9403_4037_1_361) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_14 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec9403_4037_1_361 (ec9403_4037_1_14 q p) (ec9403_4037_1_10 q p) ec9403_4037_1_749

private theorem ec9403_4037_1_752 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X) ec9403_4037_1_313 (ec9403_4037_1_700 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_706 q p X ec9403_4037_1_313 ec9403_4037_1_373 (ec9403_4037_1_700 q p X) (ec9403_4037_1_710 q p X)

private theorem ec9403_4037_1_753 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec9403_4037_1_273 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec9403_4037_1_291 q p).1 ((ec9403_4037_1_226 q p).1 (ec9403_4037_1_750 q p))

private theorem ec9403_4037_1_754 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) ec9403_4037_1_2 (ec9403_4037_1_524 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_678 q p X ec9403_4037_1_2 (ec9403_4037_1_456 X) (ec9403_4037_1_524 q p X) (ec9403_4037_1_748 q p X)

private theorem ec9403_4037_1_755 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) ec9403_4037_1_337 (ec9403_4037_1_720 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_729 q p X ec9403_4037_1_337 ec9403_4037_1_373 (ec9403_4037_1_720 q p X) (ec9403_4037_1_728 q p X)

private theorem ec9403_4037_1_756 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X) ec9403_4037_1_303 (ec9403_4037_1_696 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_706 q p X ec9403_4037_1_303 (ec9403_4037_1_287 q p) (ec9403_4037_1_696 q p X) (ec9403_4037_1_752 q p X)

private theorem ec9403_4037_1_757 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) ec9403_4037_1_327 (ec9403_4037_1_719 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_729 q p X ec9403_4037_1_327 (ec9403_4037_1_288 q p) (ec9403_4037_1_719 q p X) (ec9403_4037_1_755 q p X)

private theorem ec9403_4037_1_758 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X) ec9403_4037_1_295 (ec9403_4037_1_691 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_706 q p X ec9403_4037_1_295 (ec9403_4037_1_306 q p) (ec9403_4037_1_691 q p X) (ec9403_4037_1_756 q p X)

private theorem ec9403_4037_1_759 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_515 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_272 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.true (ec9403_4037_1_515 q p X) (ec9403_4037_1_272 q p) h ((ec9403_4037_1_512 q p X).1 (ec9403_4037_1_28 q p ec9403_4037_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2500))).1 (@norm_nonneg OAI.NumberTheory.Transcendence.Tensor.Plane ec9403_4037_1_438 X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_4037_1_290 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec9403_4037_1_38 (ec9403_4037_1_367 q p) (Nat.add ec9403_4037_1_228 ec9403_4037_1_261) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_4037_1_290 q p) (nat_lit 0) (ec9403_4037_1_63 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec9403_4037_1_418 q p)) (ec9403_4037_1_417 q p (nat_lit 1) (ec9403_4037_1_290 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec9403_4037_1_616 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_4037_1_418 q p) ec9403_4037_1_228 ec9403_4037_1_261 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec9403_4037_1_418 q p) ec9403_4037_1_175 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec9403_4037_1_418 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_4037_1_35 q p) (nat_lit 0) ec9403_4037_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec9403_4037_1_418 q p)) (ec9403_4037_1_416 q p ec9403_4037_1_22 (ec9403_4037_1_35 q p) (ec9403_4037_1_315 q p) (ec9403_4037_1_413 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_4037_1_107 q p) (ec9403_4037_1_35 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_4037_1_282 (ec9403_4037_1_107 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_4037_1_58 ec9403_4037_1_282 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule ec9403_4037_1_499) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec9403_4037_1_266 (ec9403_4037_1_73 q p) (ec9403_4037_1_196 q p) ec9403_4037_1_745)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec9403_4037_1_73 q p) (ec9403_4037_1_14 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_le q p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_4037_1_266 (ec9403_4037_1_73 q p) ec9403_4037_1_745 (ec9403_4037_1_196 q p)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec9403_4037_1_418 q p) (ec9403_4037_1_87 q p) (ec9403_4037_1_290 q p) ec9403_4037_1_185 ec9403_4037_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_4037_1_418 q p) (ec9403_4037_1_35 q p) ec9403_4037_1_144 (nat_lit 4) (ec9403_4037_1_417 q p ec9403_4037_1_22 (ec9403_4037_1_35 q p) (ec9403_4037_1_315 q p) (ec9403_4037_1_413 q p))) (ec9403_4037_1_416 q p (nat_lit 1) (ec9403_4037_1_290 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec9403_4037_1_616 q p)) (ec9403_4037_1_229 q p)))))

private theorem ec9403_4037_1_760 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X) ec9403_4037_1_280 (ec9403_4037_1_688 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_706 q p X ec9403_4037_1_280 (ec9403_4037_1_35 q p) (ec9403_4037_1_688 q p X) (ec9403_4037_1_758 q p X)

private theorem ec9403_4037_1_761 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X)) (ec9403_4037_1_35 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_322 ec9403_4037_1_280) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_708 q p X ec9403_4037_1_280 (ec9403_4037_1_35 q p) (ec9403_4037_1_688 q p X) (ec9403_4037_1_758 q p X)

private theorem ec9403_4037_1_762 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) ec9403_4037_1_311 (ec9403_4037_1_699 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_729 q p X ec9403_4037_1_311 (ec9403_4037_1_519 q p X) (ec9403_4037_1_699 q p X) (ec9403_4037_1_757 q p X)

private theorem ec9403_4037_1_763 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X) ec9403_4037_1_265 (ec9403_4037_1_672 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_706 q p X ec9403_4037_1_265 (ec9403_4037_1_290 q p) (ec9403_4037_1_672 q p X) (ec9403_4037_1_760 q p X)

private theorem ec9403_4037_1_764 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) ec9403_4037_1_308 (ec9403_4037_1_697 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_729 q p X ec9403_4037_1_308 (ec9403_4037_1_287 q p) (ec9403_4037_1_697 q p X) (ec9403_4037_1_762 q p X)

private theorem ec9403_4037_1_765 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X) ec9403_4037_1_257 (ec9403_4037_1_652 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_706 q p X ec9403_4037_1_257 (ec9403_4037_1_471 X) (ec9403_4037_1_652 q p X) (ec9403_4037_1_763 q p X)

private theorem ec9403_4037_1_766 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) ec9403_4037_1_296 (ec9403_4037_1_692 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_729 q p X ec9403_4037_1_296 (ec9403_4037_1_306 q p) (ec9403_4037_1_692 q p X) (ec9403_4037_1_764 q p X)

private theorem ec9403_4037_1_767 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X) ec9403_4037_1_233 (ec9403_4037_1_642 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_706 q p X ec9403_4037_1_233 (ec9403_4037_1_286 q p) (ec9403_4037_1_642 q p X) (ec9403_4037_1_765 q p X)

private theorem ec9403_4037_1_768 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X) ec9403_4037_1_199 ec9403_4037_1_565 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_706 q p X ec9403_4037_1_199 (ec9403_4037_1_520 q p X) ec9403_4037_1_565 (ec9403_4037_1_767 q p X)

private theorem ec9403_4037_1_769 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) (ec9403_4037_1_35 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_349 ec9403_4037_1_279) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_726 q p X ec9403_4037_1_279 (ec9403_4037_1_35 q p) (ec9403_4037_1_689 q p X) (ec9403_4037_1_766 q p X)

private theorem ec9403_4037_1_770 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) ec9403_4037_1_279 (ec9403_4037_1_689 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_729 q p X ec9403_4037_1_279 (ec9403_4037_1_35 q p) (ec9403_4037_1_689 q p X) (ec9403_4037_1_766 q p X)

private theorem ec9403_4037_1_771 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X) ec9403_4037_1_182 ec9403_4037_1_544 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_706 q p X ec9403_4037_1_182 ec9403_4037_1_30 ec9403_4037_1_544 (ec9403_4037_1_768 q p X)

private theorem ec9403_4037_1_772 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X) ec9403_4037_1_146 ec9403_4037_1_505 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_706 q p X ec9403_4037_1_146 ec9403_4037_1_27 ec9403_4037_1_505 (ec9403_4037_1_771 q p X)

private theorem ec9403_4037_1_773 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) ec9403_4037_1_264 (ec9403_4037_1_673 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_729 q p X ec9403_4037_1_264 (ec9403_4037_1_290 q p) (ec9403_4037_1_673 q p X) (ec9403_4037_1_770 q p X)

private theorem ec9403_4037_1_774 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9403_4037_1_282) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_322 ec9403_4037_1_82) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_709 q p X ec9403_4037_1_82 ec9403_4037_1_282 ec9403_4037_1_341 (ec9403_4037_1_772 q p X)

private theorem ec9403_4037_1_775 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X) ec9403_4037_1_82 ec9403_4037_1_341 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_706 q p X ec9403_4037_1_82 ec9403_4037_1_282 ec9403_4037_1_341 (ec9403_4037_1_772 q p X)

private theorem ec9403_4037_1_776 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X)) ec9403_4037_1_282 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_322 ec9403_4037_1_82) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_708 q p X ec9403_4037_1_82 ec9403_4037_1_282 ec9403_4037_1_341 (ec9403_4037_1_772 q p X)

private theorem ec9403_4037_1_777 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (ec9403_4037_1_87 q p) ec9403_4037_1_473 → @Eq Real (ec9403_4037_1_290 q p) (ec9403_4037_1_87 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_452 ec9403_4037_1_473) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_735 q p X (ec9403_4037_1_290 q p) (ec9403_4037_1_87 q p) ec9403_4037_1_452 ec9403_4037_1_473 (ec9403_4037_1_727 q p X ec9403_4037_1_264 (ec9403_4037_1_290 q p) (ec9403_4037_1_673 q p X) (ec9403_4037_1_770 q p X))

private theorem ec9403_4037_1_778 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) ec9403_4037_1_252 (ec9403_4037_1_651 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_729 q p X ec9403_4037_1_252 (ec9403_4037_1_471 X) (ec9403_4037_1_651 q p X) (ec9403_4037_1_773 q p X)

private theorem ec9403_4037_1_779 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec9403_4037_1_471 X)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_349 ec9403_4037_1_252) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_727 q p X ec9403_4037_1_252 (ec9403_4037_1_471 X) (ec9403_4037_1_651 q p X) (ec9403_4037_1_773 q p X)

private theorem ec9403_4037_1_780 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) (ec9403_4037_1_471 X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_349 ec9403_4037_1_252) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_726 q p X ec9403_4037_1_252 (ec9403_4037_1_471 X) (ec9403_4037_1_651 q p X) (ec9403_4037_1_773 q p X)

private theorem ec9403_4037_1_781 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec9403_4037_1_529 (Nat.add ec9403_4037_1_304 ec9403_4037_1_321) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec9403_4037_1_529 ec9403_4037_1_304 ec9403_4037_1_321 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec9403_4037_1_529 ec9403_4037_1_106 ec9403_4037_1_72 ec9403_4037_1_174 ec9403_4037_1_221 (ec9403_4037_1_535 ec9403_4037_1_58 ec9403_4037_1_142 (nat_lit 425) (ec9403_4037_1_525 (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec9403_4037_1_682)) (ec9403_4037_1_532 ec9403_4037_1_29 ec9403_4037_1_170 (nat_lit 32) (ec9403_4037_1_530 ec9403_4037_1_4 ec9403_4037_1_29 ec9403_4037_1_178 ec9403_4037_1_648)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2468) ec9403_4037_1_118 ec9403_4037_1_415 (Nat.add ec9403_4037_1_344 ec9403_4037_1_559) ec9403_4037_1_106 ec9403_4037_1_72 (Nat.mul (nat_lit 425) ec9403_4037_1_223) (Nat.mul (nat_lit 32) ec9403_4037_1_163) (ec9403_4037_1_470 ec9403_4037_1_58 ec9403_4037_1_223 (nat_lit 425) (ec9403_4037_1_459 ec9403_4037_1_17 ec9403_4037_1_58 ec9403_4037_1_137 ec9403_4037_1_657)) (ec9403_4037_1_469 ec9403_4037_1_29 ec9403_4037_1_163 (nat_lit 32) (ec9403_4037_1_461 (nat_lit 1) ec9403_4037_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec9403_4037_1_685)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec9403_4037_1_467 ec9403_4037_1_344 ec9403_4037_1_559 Bool.false Bool.false (ec9403_4037_1_468 ec9403_4037_1_326 Bool.false (nat_lit 127) (ec9403_4037_1_466 ec9403_4037_1_58 ec9403_4037_1_31 ec9403_4037_1_203 ec9403_4037_1_239 ec9403_4037_1_686 (ec9403_4037_1_459 ec9403_4037_1_43 ec9403_4037_1_31 ec9403_4037_1_278 ec9403_4037_1_630) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec9403_4037_1_58 ec9403_4037_1_282 ec9403_4037_1_31 ec9403_4037_1_499 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec9403_4037_1_31 ec9403_4037_1_282 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec9403_4037_1_467 ec9403_4037_1_359 ec9403_4037_1_441 Bool.false Bool.false (ec9403_4037_1_466 ec9403_4037_1_112 ec9403_4037_1_69 ec9403_4037_1_242 ec9403_4037_1_267 (ec9403_4037_1_469 ec9403_4037_1_58 ec9403_4037_1_203 (nat_lit 297) ec9403_4037_1_686) (ec9403_4037_1_470 ec9403_4037_1_27 ec9403_4037_1_253 (nat_lit 32) (ec9403_4037_1_459 ec9403_4037_1_75 ec9403_4037_1_27 ec9403_4037_1_339 ec9403_4037_1_460)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7312) ec9403_4037_1_98 ec9403_4037_1_335 (Nat.add ec9403_4037_1_332 ec9403_4037_1_330) ec9403_4037_1_112 ec9403_4037_1_69 (Nat.mul (nat_lit 297) ec9403_4037_1_141) (Nat.mul (nat_lit 32) ec9403_4037_1_156) (ec9403_4037_1_389 ec9403_4037_1_58 ec9403_4037_1_141 (nat_lit 297) (ec9403_4037_1_382 (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec9403_4037_1_636)) (ec9403_4037_1_394 ec9403_4037_1_27 ec9403_4037_1_156 (nat_lit 32) (ec9403_4037_1_380 ec9403_4037_1_5 ec9403_4037_1_27 ec9403_4037_1_173 ec9403_4037_1_593)) (nat_lit 3) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec9403_4037_1_386 ec9403_4037_1_332 ec9403_4037_1_330 Bool.false Bool.false (ec9403_4037_1_392 ec9403_4037_1_318 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec9403_4037_1_386 ec9403_4037_1_112 ec9403_4037_1_61 ec9403_4037_1_176 ec9403_4037_1_237 (ec9403_4037_1_394 ec9403_4037_1_58 ec9403_4037_1_127 (nat_lit 297) (ec9403_4037_1_380 (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec9403_4037_1_636)) (ec9403_4037_1_389 ec9403_4037_1_30 ec9403_4037_1_212 (nat_lit 128) (ec9403_4037_1_382 ec9403_4037_1_44 ec9403_4037_1_30 ec9403_4037_1_274 ec9403_4037_1_385)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec9403_4037_1_78 ec9403_4037_1_432 (Nat.add ec9403_4037_1_300 ec9403_4037_1_324) ec9403_4037_1_112 ec9403_4037_1_61 (Nat.mul (nat_lit 297) ec9403_4037_1_132) (Nat.mul (nat_lit 128) ec9403_4037_1_201) (ec9403_4037_1_484 ec9403_4037_1_58 ec9403_4037_1_132 (nat_lit 297) (ec9403_4037_1_478 (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec9403_4037_1_660)) (ec9403_4037_1_486 ec9403_4037_1_30 ec9403_4037_1_201 (nat_lit 128) (ec9403_4037_1_474 ec9403_4037_1_52 ec9403_4037_1_30 ec9403_4037_1_370 ec9403_4037_1_475)) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec9403_4037_1_482 ec9403_4037_1_300 ec9403_4037_1_324 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec9403_4037_1_482 ec9403_4037_1_284 Bool.false (nat_lit 593) (ec9403_4037_1_485 ec9403_4037_1_58 ec9403_4037_1_282 ec9403_4037_1_143 ec9403_4037_1_179 (ec9403_4037_1_474 (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec9403_4037_1_660) (ec9403_4037_1_478 ec9403_4037_1_1 ec9403_4037_1_282 ec9403_4037_1_171 ec9403_4037_1_632) ec9403_4037_1_499)) (ec9403_4037_1_485 ec9403_4037_1_299 ec9403_4037_1_57 ec9403_4037_1_220 ec9403_4037_1_234 (ec9403_4037_1_486 ec9403_4037_1_282 ec9403_4037_1_180 (nat_lit 594) (ec9403_4037_1_474 ec9403_4037_1_1 ec9403_4037_1_282 ec9403_4037_1_171 ec9403_4037_1_632)) (ec9403_4037_1_484 ec9403_4037_1_30 ec9403_4037_1_217 (nat_lit 256) (ec9403_4037_1_478 ec9403_4037_1_52 ec9403_4037_1_30 ec9403_4037_1_370 ec9403_4037_1_475)) ec9403_4037_1_198))))) (ec9403_4037_1_392 ec9403_4037_1_317 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec9403_4037_1_386 ec9403_4037_1_59 ec9403_4037_1_27 ec9403_4037_1_247 ec9403_4037_1_188 (ec9403_4037_1_394 ec9403_4037_1_30 ec9403_4037_1_206 (nat_lit 4) (ec9403_4037_1_380 ec9403_4037_1_44 ec9403_4037_1_30 ec9403_4037_1_274 ec9403_4037_1_385)) (ec9403_4037_1_382 ec9403_4037_1_5 ec9403_4037_1_27 ec9403_4037_1_173 ec9403_4037_1_593) ec9403_4037_1_101))))) (ec9403_4037_1_468 ec9403_4037_1_427 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec9403_4037_1_463 ec9403_4037_1_169 ec9403_4037_1_29 ec9403_4037_1_354 ec9403_4037_1_162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec9403_4037_1_463 ec9403_4037_1_70 ec9403_4037_1_27 ec9403_4037_1_251 ec9403_4037_1_254 (ec9403_4037_1_469 ec9403_4037_1_31 ec9403_4037_1_235 (nat_lit 4) (ec9403_4037_1_461 ec9403_4037_1_43 ec9403_4037_1_31 ec9403_4037_1_278 ec9403_4037_1_630)) (ec9403_4037_1_461 ec9403_4037_1_75 ec9403_4037_1_27 ec9403_4037_1_339 ec9403_4037_1_460)) (ec9403_4037_1_459 (nat_lit 1) ec9403_4037_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec9403_4037_1_685) ec9403_4037_1_193)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec9403_4037_1_529 ec9403_4037_1_305 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec9403_4037_1_529 ec9403_4037_1_29 ec9403_4037_1_373 ec9403_4037_1_187 ec9403_4037_1_215 (ec9403_4037_1_525 ec9403_4037_1_4 ec9403_4037_1_29 ec9403_4037_1_178 ec9403_4037_1_648) (ec9403_4037_1_530 ec9403_4037_1_47 ec9403_4037_1_373 ec9403_4037_1_277 ec9403_4037_1_526) ec9403_4037_1_517))

private theorem ec9403_4037_1_782 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9403_4037_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_322 ec9403_4037_1_33) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_709 q p X ec9403_4037_1_33 ec9403_4037_1_31 ec9403_4037_1_270 (ec9403_4037_1_775 q p X)

private theorem ec9403_4037_1_783 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X)) ec9403_4037_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_322 ec9403_4037_1_33) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_708 q p X ec9403_4037_1_33 ec9403_4037_1_31 ec9403_4037_1_270 (ec9403_4037_1_775 q p X)

private theorem ec9403_4037_1_784 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X) ec9403_4037_1_33 ec9403_4037_1_270 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_706 q p X ec9403_4037_1_33 ec9403_4037_1_31 ec9403_4037_1_270 (ec9403_4037_1_775 q p X)

private theorem ec9403_4037_1_785 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec9403_4037_1_282) (Nat.mul (nat_lit 1) ec9403_4037_1_366) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_711 q p X ec9403_4037_1_282 ec9403_4037_1_366 (nat_lit 1) (ec9403_4037_1_776 q p X)

private theorem ec9403_4037_1_786 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec9403_4037_1_282)) (Nat.mul (nat_lit 594) ec9403_4037_1_369) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_716 q p X ec9403_4037_1_282 ec9403_4037_1_369 (nat_lit 594) (ec9403_4037_1_774 q p X)

private theorem ec9403_4037_1_787 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) ec9403_4037_1_31 ec9403_4037_1_355 → @Eq Real ec9403_4037_1_31 ec9403_4037_1_282 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_369 ec9403_4037_1_355) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_714 q p X ec9403_4037_1_282 ec9403_4037_1_31 ec9403_4037_1_369 ec9403_4037_1_355 (ec9403_4037_1_774 q p X)

private theorem ec9403_4037_1_788 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X) ec9403_4037_1_3 ec9403_4037_1_183 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_706 q p X ec9403_4037_1_3 ec9403_4037_1_29 ec9403_4037_1_183 (ec9403_4037_1_784 q p X)

private theorem ec9403_4037_1_789 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9403_4037_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_322 ec9403_4037_1_3) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_709 q p X ec9403_4037_1_3 ec9403_4037_1_29 ec9403_4037_1_183 (ec9403_4037_1_784 q p X)

private theorem ec9403_4037_1_790 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X)) ec9403_4037_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_322 ec9403_4037_1_3) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_708 q p X ec9403_4037_1_3 ec9403_4037_1_29 ec9403_4037_1_183 (ec9403_4037_1_784 q p X)

private theorem ec9403_4037_1_791 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec9403_4037_1_31)) (Nat.mul (nat_lit 4) ec9403_4037_1_358) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_716 q p X ec9403_4037_1_31 ec9403_4037_1_358 (nat_lit 4) (ec9403_4037_1_782 q p X)

private theorem ec9403_4037_1_792 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) ec9403_4037_1_57 ec9403_4037_1_407 → @LE.le Real Real.instLE ec9403_4037_1_299 ec9403_4037_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_377 ec9403_4037_1_407) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_715 q p X ec9403_4037_1_299 ec9403_4037_1_57 ec9403_4037_1_377 ec9403_4037_1_407 (ec9403_4037_1_786 q p X)

private theorem ec9403_4037_1_793 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec9403_4037_1_286 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_349 ec9403_4037_1_245) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_727 q p X ec9403_4037_1_245 (ec9403_4037_1_286 q p) (ec9403_4037_1_641 q p X) (ec9403_4037_1_778 q p X)

private theorem ec9403_4037_1_794 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) ec9403_4037_1_245 (ec9403_4037_1_641 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_729 q p X ec9403_4037_1_245 (ec9403_4037_1_286 q p) (ec9403_4037_1_641 q p X) (ec9403_4037_1_778 q p X)

private theorem ec9403_4037_1_795 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) (ec9403_4037_1_286 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_349 ec9403_4037_1_245) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_726 q p X ec9403_4037_1_245 (ec9403_4037_1_286 q p) (ec9403_4037_1_641 q p X) (ec9403_4037_1_778 q p X)

private theorem ec9403_4037_1_796 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec9403_4037_1_373 (ec9403_4037_1_35 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_511 ec9403_4037_1_464) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_738 q p X ec9403_4037_1_373 (ec9403_4037_1_35 q p) ec9403_4037_1_511 ec9403_4037_1_464 (ec9403_4037_1_727 q p X ec9403_4037_1_337 ec9403_4037_1_373 (ec9403_4037_1_720 q p X) (ec9403_4037_1_728 q p X)) (ec9403_4037_1_769 q p X)

private theorem ec9403_4037_1_797 :
    @LE.le Real Real.instLE ec9403_4037_1_106 ec9403_4037_1_381 :=
  ec9403_4037_1_139 ec9403_4037_1_510 (Nat.add ec9403_4037_1_304 ec9403_4037_1_321) ec9403_4037_1_106 ec9403_4037_1_381 ec9403_4037_1_158 (Nat.mul (nat_lit 32) ec9403_4037_1_202) (ec9403_4037_1_532 ec9403_4037_1_58 ec9403_4037_1_147 (nat_lit 425) (ec9403_4037_1_530 (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec9403_4037_1_682)) (ec9403_4037_1_535 ec9403_4037_1_373 ec9403_4037_1_202 (nat_lit 32) (ec9403_4037_1_525 ec9403_4037_1_47 ec9403_4037_1_373 ec9403_4037_1_277 ec9403_4037_1_526)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false ec9403_4037_1_781

private theorem ec9403_4037_1_798 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec9403_4037_1_290 q p) (ec9403_4037_1_87 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_435 ec9403_4037_1_449) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_717 q p X (ec9403_4037_1_290 q p) (ec9403_4037_1_87 q p) ec9403_4037_1_435 ec9403_4037_1_449 (ec9403_4037_1_709 q p X ec9403_4037_1_265 (ec9403_4037_1_290 q p) (ec9403_4037_1_672 q p X) (ec9403_4037_1_760 q p X)) (ec9403_4037_1_721 q p X (nat_lit 4) (ec9403_4037_1_761 q p X))

private theorem ec9403_4037_1_799 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_435 ec9403_4037_1_449) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_798 q p X (ec9403_4037_1_229 q p)

private theorem ec9403_4037_1_800 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9403_4037_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_322 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_709 q p X (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5804752)) (ec9403_4037_1_788 q p X)

private theorem ec9403_4037_1_801 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X)) ec9403_4037_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_322 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_708 q p X (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5804752)) (ec9403_4037_1_788 q p X)

private theorem ec9403_4037_1_802 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9403_4037_1_27) ec9403_4037_1_375 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec9403_4037_1_70 ec9403_4037_1_27)) (Nat.add ec9403_4037_1_365 ec9403_4037_1_375) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_718 q p X ec9403_4037_1_70 ec9403_4037_1_27 ec9403_4037_1_365 ec9403_4037_1_375 (ec9403_4037_1_791 q p X)

private theorem ec9403_4037_1_803 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) ec9403_4037_1_373 ec9403_4037_1_483 → @Eq Real ec9403_4037_1_373 ec9403_4037_1_29 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_346 ec9403_4037_1_483) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_714 q p X ec9403_4037_1_29 ec9403_4037_1_373 ec9403_4037_1_346 ec9403_4037_1_483 (ec9403_4037_1_789 q p X)

private theorem ec9403_4037_1_804 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.mul (Nat.succ (nat_lit 7)) ec9403_4037_1_587) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_712 q p X ec9403_4037_1_587 Bool.false (nat_lit 7) (ec9403_4037_1_799 q p X)

private theorem ec9403_4037_1_805 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec9403_4037_1_520 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_349 ec9403_4037_1_224) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_727 q p X ec9403_4037_1_224 (ec9403_4037_1_520 q p X) ec9403_4037_1_566 (ec9403_4037_1_794 q p X)

private theorem ec9403_4037_1_806 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) (ec9403_4037_1_520 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_349 ec9403_4037_1_224) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_726 q p X ec9403_4037_1_224 (ec9403_4037_1_520 q p X) ec9403_4037_1_566 (ec9403_4037_1_794 q p X)

private theorem ec9403_4037_1_807 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) ec9403_4037_1_224 ec9403_4037_1_566 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_729 q p X ec9403_4037_1_224 (ec9403_4037_1_520 q p X) ec9403_4037_1_566 (ec9403_4037_1_794 q p X)

private theorem ec9403_4037_1_808 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec9403_4037_1_471 X)) ec9403_4037_1_445 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_4037_1_286 q p) (ec9403_4037_1_471 X))) (Nat.add ec9403_4037_1_437 ec9403_4037_1_445) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_737 q p X (ec9403_4037_1_286 q p) (ec9403_4037_1_471 X) ec9403_4037_1_437 ec9403_4037_1_445 (ec9403_4037_1_793 q p X)

private theorem ec9403_4037_1_809 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) ec9403_4037_1_282 ec9403_4037_1_366 → @Eq Real ec9403_4037_1_282 ec9403_4037_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_340 ec9403_4037_1_366) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_714 q p X ec9403_4037_1_58 ec9403_4037_1_282 ec9403_4037_1_340 ec9403_4037_1_366 (ec9403_4037_1_800 q p X)

private theorem ec9403_4037_1_810 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_534 q p) (Nat.add ec9403_4037_1_174 ec9403_4037_1_240) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_543 q p ec9403_4037_1_106 ec9403_4037_1_381 ec9403_4037_1_174 ec9403_4037_1_240 (ec9403_4037_1_540 q p ec9403_4037_1_58 ec9403_4037_1_142 (nat_lit 425) (ec9403_4037_1_533 q p (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec9403_4037_1_684 q p))) (ec9403_4037_1_541 q p ec9403_4037_1_373 ec9403_4037_1_215 (nat_lit 32) (ec9403_4037_1_537 q p ec9403_4037_1_47 ec9403_4037_1_373 (ec9403_4037_1_285 q p) (ec9403_4037_1_536 q p))) ec9403_4037_1_797

private theorem ec9403_4037_1_811 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_534 q p) ec9403_4037_1_319 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_534 q p) (Nat.add ec9403_4037_1_316 ec9403_4037_1_319) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_4037_1_534 q p) ec9403_4037_1_316 ec9403_4037_1_319 Bool.false Bool.false (ec9403_4037_1_810 q p)

private theorem ec9403_4037_1_812 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_4037_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add (nat_lit 0) ec9403_4037_1_338) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec9403_4037_1_707 q p X) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_4037_1_58 (nat_lit 0) ec9403_4037_1_338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec9403_4037_1_707 q p X)) (ec9403_4037_1_801 q p X)

private theorem ec9403_4037_1_813 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add (nat_lit 0) ec9403_4037_1_338) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_812 q p X OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec9403_4037_1_814 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_511 ec9403_4037_1_464) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_796 q p X (ec9403_4037_1_751 q p)

private theorem ec9403_4037_1_815 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) ec9403_4037_1_602 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_589 ec9403_4037_1_602) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_713 q p X ec9403_4037_1_589 ec9403_4037_1_602 Bool.false Bool.false (ec9403_4037_1_804 q p X)

private theorem ec9403_4037_1_816 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) ec9403_4037_1_164 ec9403_4037_1_542 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_729 q p X ec9403_4037_1_164 ec9403_4037_1_30 ec9403_4037_1_542 (ec9403_4037_1_807 q p X)

private theorem ec9403_4037_1_817 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9403_4037_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_349 ec9403_4037_1_164) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_727 q p X ec9403_4037_1_164 ec9403_4037_1_30 ec9403_4037_1_542 (ec9403_4037_1_807 q p X)

private theorem ec9403_4037_1_818 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) ec9403_4037_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_349 ec9403_4037_1_164) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_726 q p X ec9403_4037_1_164 ec9403_4037_1_30 ec9403_4037_1_542 (ec9403_4037_1_807 q p X)

private theorem ec9403_4037_1_819 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (ec9403_4037_1_290 q p) ec9403_4037_1_455 → @LE.le Real Real.instLE (ec9403_4037_1_520 q p X) (ec9403_4037_1_290 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_426 ec9403_4037_1_455) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_738 q p X (ec9403_4037_1_520 q p X) (ec9403_4037_1_290 q p) ec9403_4037_1_426 ec9403_4037_1_455 (ec9403_4037_1_805 q p X)

private theorem ec9403_4037_1_820 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec9403_4037_1_286 q p) (ec9403_4037_1_88 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_451 ec9403_4037_1_420) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_714 q p X (ec9403_4037_1_88 q p) (ec9403_4037_1_286 q p) ec9403_4037_1_451 ec9403_4037_1_420 (ec9403_4037_1_716 q p X (ec9403_4037_1_35 q p) ec9403_4037_1_443 (nat_lit 5000) (ec9403_4037_1_709 q p X ec9403_4037_1_280 (ec9403_4037_1_35 q p) (ec9403_4037_1_688 q p X) (ec9403_4037_1_758 q p X))) (ec9403_4037_1_708 q p X ec9403_4037_1_233 (ec9403_4037_1_286 q p) (ec9403_4037_1_642 q p X) (ec9403_4037_1_765 q p X))

private theorem ec9403_4037_1_821 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_451 ec9403_4037_1_420) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_820 q p X (ec9403_4037_1_232 q p)

private theorem ec9403_4037_1_822 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.mul (Nat.succ (nat_lit 498941)) ec9403_4037_1_348) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_712 q p X ec9403_4037_1_348 Bool.true (nat_lit 498941) (ec9403_4037_1_813 q p X)

private theorem ec9403_4037_1_823 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec9403_4037_1_373 ec9403_4037_1_29 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_346 ec9403_4037_1_483) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_803 q p X (ec9403_4037_1_708 q p X ec9403_4037_1_313 ec9403_4037_1_373 (ec9403_4037_1_700 q p X) (ec9403_4037_1_710 q p X))

private theorem ec9403_4037_1_824 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec9403_4037_1_288 q p) (ec9403_4037_1_77 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_507 ec9403_4037_1_477) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_735 q p X (ec9403_4037_1_288 q p) (ec9403_4037_1_77 q p) ec9403_4037_1_507 ec9403_4037_1_477 (ec9403_4037_1_727 q p X ec9403_4037_1_327 (ec9403_4037_1_288 q p) (ec9403_4037_1_719 q p X) (ec9403_4037_1_755 q p X)) (ec9403_4037_1_739 q p X (nat_lit 130) (ec9403_4037_1_769 q p X))

private theorem ec9403_4037_1_825 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_507 ec9403_4037_1_477) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_824 q p X (ec9403_4037_1_230 q p)

private theorem ec9403_4037_1_826 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_346 ec9403_4037_1_483) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_823 q p X ec9403_4037_1_517

private theorem ec9403_4037_1_827 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.mul (Nat.succ (nat_lit 146111)) ec9403_4037_1_614) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_734 q p X ec9403_4037_1_614 Bool.false (nat_lit 146111) (ec9403_4037_1_814 q p X)

private theorem ec9403_4037_1_828 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec9403_4037_1_30) (Nat.mul (nat_lit 256) ec9403_4037_1_421) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_733 q p X ec9403_4037_1_30 ec9403_4037_1_421 (nat_lit 256) (ec9403_4037_1_818 q p X)

private theorem ec9403_4037_1_829 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec9403_4037_1_30)) (Nat.mul (nat_lit 4) ec9403_4037_1_423) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_730 q p X ec9403_4037_1_30 ec9403_4037_1_423 (nat_lit 4) (ec9403_4037_1_817 q p X)

private theorem ec9403_4037_1_830 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.mul (Nat.succ (nat_lit 7)) ec9403_4037_1_582) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_712 q p X ec9403_4037_1_582 Bool.false (nat_lit 7) (ec9403_4037_1_821 q p X)

private theorem ec9403_4037_1_831 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) ec9403_4037_1_135 ec9403_4037_1_503 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_729 q p X ec9403_4037_1_135 ec9403_4037_1_27 ec9403_4037_1_503 (ec9403_4037_1_816 q p X)

private theorem ec9403_4037_1_832 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) ec9403_4037_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_349 ec9403_4037_1_135) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_726 q p X ec9403_4037_1_135 ec9403_4037_1_27 ec9403_4037_1_503 (ec9403_4037_1_816 q p X)

private theorem ec9403_4037_1_833 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9403_4037_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_349 ec9403_4037_1_135) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_727 q p X ec9403_4037_1_135 ec9403_4037_1_27 ec9403_4037_1_503 (ec9403_4037_1_816 q p X)

private theorem ec9403_4037_1_834 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) ec9403_4037_1_521 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_364 ec9403_4037_1_521) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_713 q p X ec9403_4037_1_364 ec9403_4037_1_521 Bool.true Bool.false (ec9403_4037_1_822 q p X)

private theorem ec9403_4037_1_835 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.mul (Nat.succ (nat_lit 37567)) ec9403_4037_1_563) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_712 q p X ec9403_4037_1_563 Bool.false (nat_lit 37567) (ec9403_4037_1_826 q p X)

private theorem ec9403_4037_1_836 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec9403_4037_1_520 q p X) (ec9403_4037_1_290 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_405 ec9403_4037_1_433) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_715 q p X (ec9403_4037_1_520 q p X) (ec9403_4037_1_290 q p) ec9403_4037_1_405 ec9403_4037_1_433 (ec9403_4037_1_709 q p X ec9403_4037_1_199 (ec9403_4037_1_520 q p X) ec9403_4037_1_565 (ec9403_4037_1_767 q p X)) (ec9403_4037_1_708 q p X ec9403_4037_1_265 (ec9403_4037_1_290 q p) (ec9403_4037_1_672 q p X) (ec9403_4037_1_760 q p X))

private theorem ec9403_4037_1_837 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.mul (Nat.succ (nat_lit 31)) ec9403_4037_1_615) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_734 q p X ec9403_4037_1_615 Bool.false (nat_lit 31) (ec9403_4037_1_825 q p X)

private theorem ec9403_4037_1_838 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_4037_1_286 q p) (ec9403_4037_1_471 X))) (Nat.add ec9403_4037_1_419 ec9403_4037_1_430) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_718 q p X (ec9403_4037_1_286 q p) (ec9403_4037_1_471 X) ec9403_4037_1_419 ec9403_4037_1_430 (ec9403_4037_1_709 q p X ec9403_4037_1_233 (ec9403_4037_1_286 q p) (ec9403_4037_1_642 q p X) (ec9403_4037_1_765 q p X)) (ec9403_4037_1_709 q p X ec9403_4037_1_257 (ec9403_4037_1_471 X) (ec9403_4037_1_652 q p X) (ec9403_4037_1_763 q p X))

private theorem ec9403_4037_1_839 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) ec9403_4037_1_600 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_585 ec9403_4037_1_600) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_713 q p X ec9403_4037_1_585 ec9403_4037_1_600 Bool.false Bool.false (ec9403_4037_1_830 q p X)

private theorem ec9403_4037_1_840 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) ec9403_4037_1_89 ec9403_4037_1_336 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_729 q p X ec9403_4037_1_89 ec9403_4037_1_282 ec9403_4037_1_336 (ec9403_4037_1_831 q p X)

private theorem ec9403_4037_1_841 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9403_4037_1_282) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_349 ec9403_4037_1_89) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_727 q p X ec9403_4037_1_89 ec9403_4037_1_282 ec9403_4037_1_336 (ec9403_4037_1_831 q p X)

private theorem ec9403_4037_1_842 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) ec9403_4037_1_282 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_349 ec9403_4037_1_89) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_726 q p X ec9403_4037_1_89 ec9403_4037_1_282 ec9403_4037_1_336 (ec9403_4037_1_831 q p X)

private theorem ec9403_4037_1_843 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) ec9403_4037_1_27 ec9403_4037_1_402 → @Eq Real ec9403_4037_1_27 ec9403_4037_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_429 ec9403_4037_1_402) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_731 q p X ec9403_4037_1_59 ec9403_4037_1_27 ec9403_4037_1_429 ec9403_4037_1_402 (ec9403_4037_1_829 q p X)

private theorem ec9403_4037_1_844 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_4037_1_288 q p) (ec9403_4037_1_471 X)) (Nat.add ec9403_4037_1_506 ec9403_4037_1_446) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_732 q p X (ec9403_4037_1_288 q p) (ec9403_4037_1_471 X) ec9403_4037_1_506 ec9403_4037_1_446 (ec9403_4037_1_726 q p X ec9403_4037_1_327 (ec9403_4037_1_288 q p) (ec9403_4037_1_719 q p X) (ec9403_4037_1_755 q p X)) (ec9403_4037_1_780 q p X)

private theorem ec9403_4037_1_845 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec9403_4037_1_306 q p) (ec9403_4037_1_297 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_493 ec9403_4037_1_472) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_731 q p X (ec9403_4037_1_297 q p) (ec9403_4037_1_306 q p) ec9403_4037_1_493 ec9403_4037_1_472 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec9403_4037_1_725 q p X) (ec9403_4037_1_287 q p) ec9403_4037_1_493 (ec9403_4037_1_726 q p X ec9403_4037_1_308 (ec9403_4037_1_287 q p) (ec9403_4037_1_697 q p X) (ec9403_4037_1_762 q p X))) (ec9403_4037_1_726 q p X ec9403_4037_1_296 (ec9403_4037_1_306 q p) (ec9403_4037_1_692 q p X) (ec9403_4037_1_764 q p X))

private theorem ec9403_4037_1_846 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_493 ec9403_4037_1_472) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_845 q p X (ec9403_4037_1_292 q p)

private theorem ec9403_4037_1_847 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) ec9403_4037_1_605 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_573 ec9403_4037_1_605) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_713 q p X ec9403_4037_1_573 ec9403_4037_1_605 Bool.false Bool.false (ec9403_4037_1_835 q p X)

private theorem ec9403_4037_1_848 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_534 q p) (Nat.add ec9403_4037_1_316 ec9403_4037_1_319) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_811 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec9403_4037_1_534 q p) ec9403_4037_1_310 Bool.false (nat_lit 31) (ec9403_4037_1_543 q p ec9403_4037_1_373 (ec9403_4037_1_35 q p) ec9403_4037_1_202 ec9403_4037_1_170 (ec9403_4037_1_533 q p ec9403_4037_1_47 ec9403_4037_1_373 (ec9403_4037_1_285 q p) (ec9403_4037_1_536 q p)) (ec9403_4037_1_537 q p ec9403_4037_1_4 (ec9403_4037_1_35 q p) ec9403_4037_1_178 (ec9403_4037_1_649 q p)) (ec9403_4037_1_751 q p)))

private theorem ec9403_4037_1_849 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) (ec9403_4037_1_520 q p X) ec9403_4037_1_406 → @Eq Real (ec9403_4037_1_520 q p X) (ec9403_4037_1_550 q p X) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_564 ec9403_4037_1_406) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_714 q p X (ec9403_4037_1_550 q p X) (ec9403_4037_1_520 q p X) ec9403_4037_1_564 ec9403_4037_1_406 (ec9403_4037_1_838 q p X)

private theorem ec9403_4037_1_850 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) ec9403_4037_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_349 ec9403_4037_1_41) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_726 q p X ec9403_4037_1_41 ec9403_4037_1_31 ec9403_4037_1_276 (ec9403_4037_1_840 q p X)

private theorem ec9403_4037_1_851 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) ec9403_4037_1_41 ec9403_4037_1_276 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_729 q p X ec9403_4037_1_41 ec9403_4037_1_31 ec9403_4037_1_276 (ec9403_4037_1_840 q p X)

private theorem ec9403_4037_1_852 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9403_4037_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_349 ec9403_4037_1_41) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_727 q p X ec9403_4037_1_41 ec9403_4037_1_31 ec9403_4037_1_276 (ec9403_4037_1_840 q p X)

private theorem ec9403_4037_1_853 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec9403_4037_1_282) (Nat.mul (nat_lit 1) ec9403_4037_1_390) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_733 q p X ec9403_4037_1_282 ec9403_4037_1_390 (nat_lit 1) (ec9403_4037_1_842 q p X)

private theorem ec9403_4037_1_854 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec9403_4037_1_282)) (Nat.mul (nat_lit 594) ec9403_4037_1_387) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_730 q p X ec9403_4037_1_282 ec9403_4037_1_387 (nat_lit 594) (ec9403_4037_1_841 q p X)

private theorem ec9403_4037_1_855 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) ec9403_4037_1_31 ec9403_4037_1_376 → @Eq Real ec9403_4037_1_31 ec9403_4037_1_282 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_387 ec9403_4037_1_376) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_731 q p X ec9403_4037_1_282 ec9403_4037_1_31 ec9403_4037_1_387 ec9403_4037_1_376 (ec9403_4037_1_841 q p X)

private theorem ec9403_4037_1_856 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.mul (Nat.succ (nat_lit 31)) ec9403_4037_1_607) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_734 q p X ec9403_4037_1_607 Bool.false (nat_lit 31) (ec9403_4037_1_846 q p X)

private theorem ec9403_4037_1_857 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec9403_4037_1_287 q p) (ec9403_4037_1_76 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_494 ec9403_4037_1_479) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_735 q p X (ec9403_4037_1_287 q p) (ec9403_4037_1_76 q p) ec9403_4037_1_494 ec9403_4037_1_479 (ec9403_4037_1_727 q p X ec9403_4037_1_308 (ec9403_4037_1_287 q p) (ec9403_4037_1_697 q p X) (ec9403_4037_1_762 q p X)) (ec9403_4037_1_739 q p X (nat_lit 300) (ec9403_4037_1_769 q p X))

private theorem ec9403_4037_1_858 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_494 ec9403_4037_1_479) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_857 q p X (ec9403_4037_1_231 q p)

private theorem ec9403_4037_1_859 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec9403_4037_1_106 (ec9403_4037_1_86 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_139 (ec9403_4037_1_513 q p) (Nat.add ec9403_4037_1_316 ec9403_4037_1_319) ec9403_4037_1_106 (ec9403_4037_1_86 q p) ec9403_4037_1_158 (Nat.mul (nat_lit 32) ec9403_4037_1_187) (ec9403_4037_1_541 q p ec9403_4037_1_58 ec9403_4037_1_147 (nat_lit 425) (ec9403_4037_1_537 q p (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec9403_4037_1_684 q p))) (ec9403_4037_1_540 q p (ec9403_4037_1_35 q p) ec9403_4037_1_187 (nat_lit 32) (ec9403_4037_1_533 q p ec9403_4037_1_4 (ec9403_4037_1_35 q p) ec9403_4037_1_178 (ec9403_4037_1_649 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec9403_4037_1_848 q p)

private theorem ec9403_4037_1_860 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) ec9403_4037_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_349 ec9403_4037_1_20) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_726 q p X ec9403_4037_1_20 ec9403_4037_1_29 ec9403_4037_1_160 (ec9403_4037_1_851 q p X)

private theorem ec9403_4037_1_861 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9403_4037_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_349 ec9403_4037_1_20) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_727 q p X ec9403_4037_1_20 ec9403_4037_1_29 ec9403_4037_1_160 (ec9403_4037_1_851 q p X)

private theorem ec9403_4037_1_862 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) ec9403_4037_1_20 ec9403_4037_1_160 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_729 q p X ec9403_4037_1_20 ec9403_4037_1_29 ec9403_4037_1_160 (ec9403_4037_1_851 q p X)

private theorem ec9403_4037_1_863 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec9403_4037_1_31)) (Nat.mul (nat_lit 4) ec9403_4037_1_379) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_730 q p X ec9403_4037_1_31 ec9403_4037_1_379 (nat_lit 4) (ec9403_4037_1_852 q p X)

private theorem ec9403_4037_1_864 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) ec9403_4037_1_57 ec9403_4037_1_425 → @LE.le Real Real.instLE ec9403_4037_1_299 ec9403_4037_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_410 ec9403_4037_1_425) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_738 q p X ec9403_4037_1_299 ec9403_4037_1_57 ec9403_4037_1_410 ec9403_4037_1_425 (ec9403_4037_1_854 q p X)

private theorem ec9403_4037_1_865 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) ec9403_4037_1_597 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_611 ec9403_4037_1_597) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_736 q p X ec9403_4037_1_611 ec9403_4037_1_597 Bool.false Bool.false (ec9403_4037_1_856 q p X)

private theorem ec9403_4037_1_866 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.mul (Nat.succ (nat_lit 31)) ec9403_4037_1_608) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_734 q p X ec9403_4037_1_608 Bool.false (nat_lit 31) (ec9403_4037_1_858 q p X)

private theorem ec9403_4037_1_867 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_488 q p) (Nat.add ec9403_4037_1_165 ec9403_4037_1_222) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_4037_1_488 q p) ec9403_4037_1_106 (ec9403_4037_1_86 q p) ec9403_4037_1_165 ec9403_4037_1_222 (ec9403_4037_1_500 q p ec9403_4037_1_58 ec9403_4037_1_122 (nat_lit 425) (ec9403_4037_1_490 q p (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 237768)) (ec9403_4037_1_658 q p))) (ec9403_4037_1_498 q p (ec9403_4037_1_35 q p) ec9403_4037_1_155 (nat_lit 32) (ec9403_4037_1_495 q p ec9403_4037_1_13 (ec9403_4037_1_35 q p) ec9403_4037_1_177 (ec9403_4037_1_635 q p))) (ec9403_4037_1_859 q p)

private theorem ec9403_4037_1_868 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9403_4037_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_349 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_727 q p X (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22594224)) (ec9403_4037_1_862 q p X)

private theorem ec9403_4037_1_869 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) ec9403_4037_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_349 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_726 q p X (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22594224)) (ec9403_4037_1_862 q p X)

private theorem ec9403_4037_1_870 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_488 q p) (Nat.mul (Nat.succ (nat_lit 129)) ec9403_4037_1_307) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_501 q p ec9403_4037_1_307 Bool.false (nat_lit 129) (ec9403_4037_1_867 q p)

private theorem ec9403_4037_1_871 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9403_4037_1_27) ec9403_4037_1_404 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec9403_4037_1_70 ec9403_4037_1_27)) (Nat.add ec9403_4037_1_388 ec9403_4037_1_404) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_737 q p X ec9403_4037_1_70 ec9403_4037_1_27 ec9403_4037_1_388 ec9403_4037_1_404 (ec9403_4037_1_863 q p X)

private theorem ec9403_4037_1_872 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) ec9403_4037_1_373 ec9403_4037_1_509 → @Eq Real ec9403_4037_1_373 ec9403_4037_1_29 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_368 ec9403_4037_1_509) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_731 q p X ec9403_4037_1_29 ec9403_4037_1_373 ec9403_4037_1_368 ec9403_4037_1_509 (ec9403_4037_1_861 q p X)

private theorem ec9403_4037_1_873 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_488 q p) ec9403_4037_1_329 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_488 q p) (Nat.add ec9403_4037_1_320 ec9403_4037_1_329) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_4037_1_488 q p) ec9403_4037_1_320 ec9403_4037_1_329 Bool.false Bool.false (ec9403_4037_1_870 q p)

private theorem ec9403_4037_1_874 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_4037_1_471 X) ec9403_4037_1_293) (Nat.add ec9403_4037_1_428 ec9403_4037_1_378) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec9403_4037_1_707 q p X) (ec9403_4037_1_471 X) ec9403_4037_1_293 ec9403_4037_1_428 ec9403_4037_1_378 (ec9403_4037_1_708 q p X ec9403_4037_1_257 (ec9403_4037_1_471 X) (ec9403_4037_1_652 q p X) (ec9403_4037_1_763 q p X)) (ec9403_4037_1_785 q p X)

private theorem ec9403_4037_1_875 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) ec9403_4037_1_282 ec9403_4037_1_390 → @Eq Real ec9403_4037_1_282 ec9403_4037_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_356 ec9403_4037_1_390) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_731 q p X ec9403_4037_1_58 ec9403_4037_1_282 ec9403_4037_1_356 ec9403_4037_1_390 (ec9403_4037_1_868 q p X)

private theorem ec9403_4037_1_876 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) ec9403_4037_1_618 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_612 ec9403_4037_1_618) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_736 q p X ec9403_4037_1_612 ec9403_4037_1_618 Bool.false Bool.false (ec9403_4037_1_866 q p X)

private theorem ec9403_4037_1_877 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_488 q p) (Nat.add ec9403_4037_1_320 ec9403_4037_1_329) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_873 q p (ec9403_4037_1_501 q p ec9403_4037_1_312 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec9403_4037_1_488 q p) (ec9403_4037_1_77 q p) (ec9403_4037_1_288 q p) ec9403_4037_1_207 ec9403_4037_1_205 (ec9403_4037_1_500 q p (ec9403_4037_1_35 q p) ec9403_4037_1_172 (nat_lit 130) (ec9403_4037_1_490 q p ec9403_4037_1_13 (ec9403_4037_1_35 q p) ec9403_4037_1_177 (ec9403_4037_1_635 q p))) (ec9403_4037_1_495 q p ec9403_4037_1_36 (ec9403_4037_1_288 q p) (ec9403_4037_1_281 q p) (ec9403_4037_1_487 q p)) (ec9403_4037_1_230 q p)))

private theorem ec9403_4037_1_878 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_405 ec9403_4037_1_433) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ ec9403_4037_1_836 q p X (ec9403_4037_1_759 q p X h)

private theorem ec9403_4037_1_879 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_4037_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add (nat_lit 0) ec9403_4037_1_353) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec9403_4037_1_725 q p X) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_4037_1_58 (nat_lit 0) ec9403_4037_1_353 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec9403_4037_1_725 q p X)) (ec9403_4037_1_869 q p X)

private theorem ec9403_4037_1_880 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add (nat_lit 0) ec9403_4037_1_353) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_879 q p X OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec9403_4037_1_881 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec9403_4037_1_114 (ec9403_4037_1_302 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 237768) ec9403_4037_1_74 (ec9403_4037_1_440 q p) (Nat.add ec9403_4037_1_320 ec9403_4037_1_329) ec9403_4037_1_114 (ec9403_4037_1_302 q p) (Nat.mul (nat_lit 27625) ec9403_4037_1_126) (Nat.mul (nat_lit 16) ec9403_4037_1_219) (ec9403_4037_1_498 q p ec9403_4037_1_58 ec9403_4037_1_126 (nat_lit 27625) (ec9403_4037_1_495 q p (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 237768)) (ec9403_4037_1_658 q p))) (ec9403_4037_1_500 q p (ec9403_4037_1_288 q p) ec9403_4037_1_219 (nat_lit 16) (ec9403_4037_1_490 q p ec9403_4037_1_36 (ec9403_4037_1_288 q p) (ec9403_4037_1_281 q p) (ec9403_4037_1_487 q p))) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (ec9403_4037_1_877 q p)

private theorem ec9403_4037_1_882 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.mul (Nat.succ (nat_lit 7)) ec9403_4037_1_567) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ ec9403_4037_1_712 q p X ec9403_4037_1_567 Bool.false (nat_lit 7) (ec9403_4037_1_878 q p X h)

private theorem ec9403_4037_1_883 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec9403_4037_1_27 ec9403_4037_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_408 ec9403_4037_1_374) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_714 q p X ec9403_4037_1_59 ec9403_4037_1_27 ec9403_4037_1_408 ec9403_4037_1_374 (ec9403_4037_1_716 q p X ec9403_4037_1_30 ec9403_4037_1_393 (nat_lit 4) (ec9403_4037_1_709 q p X ec9403_4037_1_182 ec9403_4037_1_30 ec9403_4037_1_544 (ec9403_4037_1_768 q p X))) (ec9403_4037_1_708 q p X ec9403_4037_1_146 ec9403_4037_1_27 ec9403_4037_1_505 (ec9403_4037_1_771 q p X))

private theorem ec9403_4037_1_884 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_408 ec9403_4037_1_374) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_883 q p X ec9403_4037_1_101

private theorem ec9403_4037_1_885 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.mul (Nat.succ (nat_lit 1940517)) ec9403_4037_1_371) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_734 q p X ec9403_4037_1_371 Bool.true (nat_lit 1940517) (ec9403_4037_1_880 q p X)

private theorem ec9403_4037_1_886 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec9403_4037_1_373 ec9403_4037_1_29 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_368 ec9403_4037_1_509) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_872 q p X (ec9403_4037_1_726 q p X ec9403_4037_1_337 ec9403_4037_1_373 (ec9403_4037_1_720 q p X) (ec9403_4037_1_728 q p X))

private theorem ec9403_4037_1_887 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_368 ec9403_4037_1_509) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_886 q p X ec9403_4037_1_517

private theorem ec9403_4037_1_888 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec9403_4037_1_290 q p) (ec9403_4037_1_87 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_452 ec9403_4037_1_473) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_777 q p X (ec9403_4037_1_739 q p X (nat_lit 4) (ec9403_4037_1_769 q p X))

private theorem ec9403_4037_1_889 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_452 ec9403_4037_1_473) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_888 q p X (ec9403_4037_1_229 q p)

private theorem ec9403_4037_1_890 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) ec9403_4037_1_594 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_581 ec9403_4037_1_594) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ ec9403_4037_1_713 q p X ec9403_4037_1_581 ec9403_4037_1_594 Bool.false Bool.true (ec9403_4037_1_882 q p X h)

private theorem ec9403_4037_1_891 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.mul (Nat.succ (nat_lit 37567)) ec9403_4037_1_553) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_712 q p X ec9403_4037_1_553 Bool.false (nat_lit 37567) (ec9403_4037_1_884 q p X)

private theorem ec9403_4037_1_892 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_575 q p) (Nat.add ec9403_4037_1_213 ec9403_4037_1_263) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_577 q p ec9403_4037_1_114 (ec9403_4037_1_302 q p) ec9403_4037_1_213 ec9403_4037_1_263 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_4037_1_575 q p) ec9403_4037_1_58 ec9403_4037_1_186 (nat_lit 27625) (ec9403_4037_1_570 q p (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 114724)) (ec9403_4037_1_703 q p))) (ec9403_4037_1_580 q p (ec9403_4037_1_288 q p) ec9403_4037_1_250 (nat_lit 16) (ec9403_4037_1_572 q p ec9403_4037_1_96 (ec9403_4037_1_288 q p) ec9403_4037_1_448 (ec9403_4037_1_574 q p))) (ec9403_4037_1_881 q p)

private theorem ec9403_4037_1_893 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.mul (Nat.succ (nat_lit 146111)) ec9403_4037_1_586) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_734 q p X ec9403_4037_1_586 Bool.false (nat_lit 146111) (ec9403_4037_1_887 q p X)

private theorem ec9403_4037_1_894 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_575 q p) ec9403_4037_1_249 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_575 q p) (Nat.add ec9403_4037_1_347 ec9403_4037_1_249) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_578 q p ec9403_4037_1_347 ec9403_4037_1_249 Bool.false Bool.true (ec9403_4037_1_892 q p)

private theorem ec9403_4037_1_895 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.mul (Nat.succ (nat_lit 31)) ec9403_4037_1_599) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_734 q p X ec9403_4037_1_599 Bool.false (nat_lit 31) (ec9403_4037_1_889 q p X)

private theorem ec9403_4037_1_896 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec9403_4037_1_299 ec9403_4037_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_377 ec9403_4037_1_407) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_792 q p X (ec9403_4037_1_711 q p X ec9403_4037_1_30 ec9403_4037_1_391 (nat_lit 256) (ec9403_4037_1_708 q p X ec9403_4037_1_182 ec9403_4037_1_30 ec9403_4037_1_544 (ec9403_4037_1_768 q p X)))

private theorem ec9403_4037_1_897 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_377 ec9403_4037_1_407) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_896 q p X ec9403_4037_1_198

private theorem ec9403_4037_1_898 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec9403_4037_1_519 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_4037_1_288 q p) (ec9403_4037_1_471 X)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_504 ec9403_4037_1_606) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_738 q p X (ec9403_4037_1_519 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_4037_1_288 q p) (ec9403_4037_1_471 X)) ec9403_4037_1_504 ec9403_4037_1_606 (ec9403_4037_1_727 q p X ec9403_4037_1_311 (ec9403_4037_1_519 q p X) (ec9403_4037_1_699 q p X) (ec9403_4037_1_757 q p X)) (ec9403_4037_1_844 q p X)

private theorem ec9403_4037_1_899 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec9403_4037_1_70 ec9403_4037_1_27)) (Nat.add ec9403_4037_1_365 ec9403_4037_1_375) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_802 q p X (ec9403_4037_1_709 q p X ec9403_4037_1_146 ec9403_4037_1_27 ec9403_4037_1_505 (ec9403_4037_1_771 q p X))

private theorem ec9403_4037_1_900 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec9403_4037_1_31 ec9403_4037_1_282 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_369 ec9403_4037_1_355) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_787 q p X (ec9403_4037_1_783 q p X)

private theorem ec9403_4037_1_901 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_369 ec9403_4037_1_355) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_900 q p X (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec9403_4037_1_902 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) ec9403_4037_1_621 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_590 ec9403_4037_1_621) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_736 q p X ec9403_4037_1_590 ec9403_4037_1_621 Bool.false Bool.false (ec9403_4037_1_893 q p X)

private theorem ec9403_4037_1_903 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.mul (Nat.succ (nat_lit 586)) ec9403_4037_1_554) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_712 q p X ec9403_4037_1_554 Bool.false (nat_lit 586) (ec9403_4037_1_897 q p X)

private theorem ec9403_4037_1_904 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_575 q p) (Nat.add ec9403_4037_1_347 ec9403_4037_1_249) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_894 q p (ec9403_4037_1_576 q p ec9403_4037_1_200 Bool.true (nat_lit 26600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec9403_4037_1_575 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_4037_1_58 (nat_lit 0) ec9403_4037_1_184 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec9403_4037_1_575 q p)) (ec9403_4037_1_722 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec9403_4037_1_905 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_4037_1_519 q p X) ec9403_4037_1_293) (Nat.add ec9403_4037_1_502 ec9403_4037_1_400) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_732 q p X (ec9403_4037_1_519 q p X) ec9403_4037_1_293 ec9403_4037_1_502 ec9403_4037_1_400 (ec9403_4037_1_726 q p X ec9403_4037_1_311 (ec9403_4037_1_519 q p X) (ec9403_4037_1_699 q p X) (ec9403_4037_1_757 q p X)) (ec9403_4037_1_853 q p X)

private theorem ec9403_4037_1_906 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec9403_4037_1_286 q p) (ec9403_4037_1_88 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_481 ec9403_4037_1_434) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_731 q p X (ec9403_4037_1_88 q p) (ec9403_4037_1_286 q p) ec9403_4037_1_481 ec9403_4037_1_434 (ec9403_4037_1_730 q p X (ec9403_4037_1_35 q p) ec9403_4037_1_462 (nat_lit 5000) (ec9403_4037_1_727 q p X ec9403_4037_1_279 (ec9403_4037_1_35 q p) (ec9403_4037_1_689 q p X) (ec9403_4037_1_766 q p X))) (ec9403_4037_1_795 q p X)

private theorem ec9403_4037_1_907 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_481 ec9403_4037_1_434) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_906 q p X (ec9403_4037_1_232 q p)

private theorem ec9403_4037_1_908 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_589 ec9403_4037_1_602) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_815 q p X (ec9403_4037_1_712 q p X ec9403_4037_1_592 Bool.false (nat_lit 7) (ec9403_4037_1_714 q p X (ec9403_4037_1_297 q p) (ec9403_4037_1_306 q p) ec9403_4037_1_458 ec9403_4037_1_450 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec9403_4037_1_707 q p X) (ec9403_4037_1_287 q p) ec9403_4037_1_458 (ec9403_4037_1_708 q p X ec9403_4037_1_303 (ec9403_4037_1_287 q p) (ec9403_4037_1_696 q p X) (ec9403_4037_1_752 q p X))) (ec9403_4037_1_708 q p X ec9403_4037_1_295 (ec9403_4037_1_306 q p) (ec9403_4037_1_691 q p X) (ec9403_4037_1_756 q p X)) (ec9403_4037_1_292 q p)))

private theorem ec9403_4037_1_909 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.mul (Nat.succ (nat_lit 150271)) ec9403_4037_1_522) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_712 q p X ec9403_4037_1_522 Bool.false (nat_lit 150271) (ec9403_4037_1_901 q p X)

private theorem ec9403_4037_1_910 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_707 q p X) ec9403_4037_1_29 ec9403_4037_1_350 → @Eq Real ec9403_4037_1_29 ec9403_4037_1_169 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_546 ec9403_4037_1_350) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_714 q p X ec9403_4037_1_169 ec9403_4037_1_29 ec9403_4037_1_546 ec9403_4037_1_350 (ec9403_4037_1_899 q p X)

private theorem ec9403_4037_1_911 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) ec9403_4037_1_603 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_557 ec9403_4037_1_603) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_713 q p X ec9403_4037_1_557 ec9403_4037_1_603 Bool.false Bool.false (ec9403_4037_1_903 q p X)

private theorem ec9403_4037_1_912 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.mul (Nat.succ (nat_lit 31)) ec9403_4037_1_591) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_734 q p X ec9403_4037_1_591 Bool.false (nat_lit 31) (ec9403_4037_1_907 q p X)

private theorem ec9403_4037_1_913 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec9403_4037_1_306 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_4037_1_471 X) ec9403_4037_1_293) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_454 ec9403_4037_1_560) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_715 q p X (ec9403_4037_1_306 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_4037_1_471 X) ec9403_4037_1_293) ec9403_4037_1_454 ec9403_4037_1_560 (ec9403_4037_1_709 q p X ec9403_4037_1_295 (ec9403_4037_1_306 q p) (ec9403_4037_1_691 q p X) (ec9403_4037_1_756 q p X)) (ec9403_4037_1_874 q p X)

private theorem ec9403_4037_1_914 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec9403_4037_1_282 ec9403_4037_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_340 ec9403_4037_1_366) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_809 q p X (ec9403_4037_1_776 q p X)

private theorem ec9403_4037_1_915 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_340 ec9403_4037_1_366) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_914 q p X ec9403_4037_1_343

private theorem ec9403_4037_1_916 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) ec9403_4037_1_558 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_538 ec9403_4037_1_558) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_713 q p X ec9403_4037_1_538 ec9403_4037_1_558 Bool.false Bool.false (ec9403_4037_1_909 q p X)

private theorem ec9403_4037_1_917 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec9403_4037_1_520 q p X) (ec9403_4037_1_290 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_426 ec9403_4037_1_455) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_819 q p X (ec9403_4037_1_726 q p X ec9403_4037_1_264 (ec9403_4037_1_290 q p) (ec9403_4037_1_673 q p X) (ec9403_4037_1_770 q p X))

private theorem ec9403_4037_1_918 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) ec9403_4037_1_650 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_654 ec9403_4037_1_650) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_713 q p X ec9403_4037_1_654 ec9403_4037_1_650 Bool.false Bool.false (ec9403_4037_1_908 q p X)

private theorem ec9403_4037_1_919 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_4037_1_286 q p) (ec9403_4037_1_471 X))) (Nat.add ec9403_4037_1_437 ec9403_4037_1_445) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_808 q p X (ec9403_4037_1_779 q p X)

private theorem ec9403_4037_1_920 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.mul (Nat.succ (nat_lit 498941)) ec9403_4037_1_514) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_712 q p X ec9403_4037_1_514 Bool.false (nat_lit 498941) (ec9403_4037_1_915 q p X)

private theorem ec9403_4037_1_921 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec9403_4037_1_520 q p X) (ec9403_4037_1_550 q p X) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_564 ec9403_4037_1_406) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_849 q p X (ec9403_4037_1_708 q p X ec9403_4037_1_199 (ec9403_4037_1_520 q p X) ec9403_4037_1_565 (ec9403_4037_1_767 q p X))

private theorem ec9403_4037_1_922 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (ec9403_4037_1_520 q p X) ec9403_4037_1_431 → @Eq Real (ec9403_4037_1_520 q p X) (ec9403_4037_1_550 q p X) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_584 ec9403_4037_1_431) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_731 q p X (ec9403_4037_1_550 q p X) (ec9403_4037_1_520 q p X) ec9403_4037_1_584 ec9403_4037_1_431 (ec9403_4037_1_919 q p X)

private theorem ec9403_4037_1_923 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_575 q p) (Nat.add ec9403_4037_1_436 ec9403_4037_1_439) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_578 q p ec9403_4037_1_436 ec9403_4037_1_439 Bool.false Bool.true (ec9403_4037_1_578 q p ec9403_4037_1_259 ec9403_4037_1_333 Bool.false Bool.false (ec9403_4037_1_576 q p ec9403_4037_1_248 Bool.false (nat_lit 15) (ec9403_4037_1_577 q p ec9403_4037_1_116 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_4037_1_210 (nat_lit 0) (ec9403_4037_1_570 q p ec9403_4037_1_11 ec9403_4037_1_116 ec9403_4037_1_168 (ec9403_4037_1_695 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec9403_4037_1_575 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec9403_4037_1_116 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)))) (ec9403_4037_1_576 q p ec9403_4037_1_314 Bool.false (nat_lit 1023) (ec9403_4037_1_577 q p ec9403_4037_1_282 ec9403_4037_1_58 ec9403_4037_1_244 ec9403_4037_1_184 (ec9403_4037_1_570 q p ec9403_4037_1_53 ec9403_4037_1_282 ec9403_4037_1_301 (ec9403_4037_1_669 q p)) (ec9403_4037_1_722 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec9403_4037_1_282 ec9403_4037_1_58 ec9403_4037_1_343)))) (ec9403_4037_1_904 q p)

private theorem ec9403_4037_1_924 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_585 ec9403_4037_1_600) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_839 q p X (ec9403_4037_1_712 q p X ec9403_4037_1_596 Bool.false (nat_lit 7) (ec9403_4037_1_717 q p X (ec9403_4037_1_287 q p) (ec9403_4037_1_76 q p) ec9403_4037_1_465 ec9403_4037_1_453 (ec9403_4037_1_709 q p X ec9403_4037_1_303 (ec9403_4037_1_287 q p) (ec9403_4037_1_696 q p X) (ec9403_4037_1_752 q p X)) (ec9403_4037_1_721 q p X (nat_lit 300) (ec9403_4037_1_761 q p X)) (ec9403_4037_1_231 q p)))

private theorem ec9403_4037_1_925 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec9403_4037_1_306 q p)) (ec9403_4037_1_352 ec9403_4037_1_296) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 22594224) ec9403_4037_1_349 (Nat.add (Nat.add ec9403_4037_1_741 ec9403_4037_1_744) (Nat.mul (Nat.succ n) (Nat.add (ec9403_4037_1_352 ec9403_4037_1_296) (Nat.add ec9403_4037_1_502 ec9403_4037_1_400))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) (Nat.add ec9403_4037_1_741 ec9403_4037_1_744) Bool.true → @LT.lt Real Real.instLT (ec9403_4037_1_579 q p X) (ec9403_4037_1_306 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X) (Nat.add ec9403_4037_1_741 ec9403_4037_1_744) (ec9403_4037_1_579 q p X) (ec9403_4037_1_306 q p) (Nat.add ec9403_4037_1_502 ec9403_4037_1_400) (ec9403_4037_1_352 ec9403_4037_1_296) (ec9403_4037_1_905 q p X)

private theorem ec9403_4037_1_926 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec9403_4037_1_342 (ec9403_4037_1_288 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 114724) ec9403_4037_1_148 (ec9403_4037_1_552 q p) (Nat.add ec9403_4037_1_436 ec9403_4037_1_439) ec9403_4037_1_342 (ec9403_4037_1_288 q p) (Nat.add ec9403_4037_1_218 ec9403_4037_1_258) (ec9403_4037_1_153 ec9403_4037_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec9403_4037_1_575 q p) ec9403_4037_1_116 ec9403_4037_1_298 ec9403_4037_1_218 ec9403_4037_1_258 (ec9403_4037_1_572 q p ec9403_4037_1_11 ec9403_4037_1_116 ec9403_4037_1_168 (ec9403_4037_1_695 q p)) (ec9403_4037_1_580 q p ec9403_4037_1_282 ec9403_4037_1_241 (nat_lit 64) (ec9403_4037_1_572 q p ec9403_4037_1_53 ec9403_4037_1_282 ec9403_4037_1_301 (ec9403_4037_1_669 q p)))) (ec9403_4037_1_570 q p ec9403_4037_1_96 (ec9403_4037_1_288 q p) ec9403_4037_1_448 (ec9403_4037_1_574 q p)) (nat_lit 15) (@Eq.refl Bool Bool.true) (ec9403_4037_1_923 q p)

private theorem ec9403_4037_1_927 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_426 ec9403_4037_1_455) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ ec9403_4037_1_917 q p X (ec9403_4037_1_759 q p X h)

private theorem ec9403_4037_1_928 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec9403_4037_1_271 q p) ec9403_4037_1_113 → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec9403_4037_1_271 q p) ec9403_4037_1_113) (ec9403_4037_1_288 q p) ec9403_4037_1_342 (ec9403_4037_1_49 (nat_lit 64) (ec9403_4037_1_271 q p) ec9403_4037_1_58 ((ec9403_4037_1_227 q p).1 (ec9403_4037_1_750 q p))) (ec9403_4037_1_926 q p)

private theorem ec9403_4037_1_929 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.mul (Nat.succ (nat_lit 31)) ec9403_4037_1_583) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ ec9403_4037_1_734 q p X ec9403_4037_1_583 Bool.false (nat_lit 31) (ec9403_4037_1_927 q p X h)

private theorem ec9403_4037_1_930 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec9403_4037_1_113 (ec9403_4037_1_271 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec9403_4037_1_271 q p) ec9403_4037_1_113 (ec9403_4037_1_928 q p)

private theorem ec9403_4037_1_931 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_412 q p) (Nat.add ec9403_4037_1_136 ec9403_4037_1_117) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_414 q p ec9403_4037_1_113 (ec9403_4037_1_271 q p) ec9403_4037_1_136 ec9403_4037_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_4037_1_412 q p) ec9403_4037_1_58 ec9403_4037_1_81 (nat_lit 18446744073709551616) (ec9403_4037_1_411 q p (nat_lit 1) ec9403_4037_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206468)) (ec9403_4037_1_613 q p))) (ec9403_4037_1_401 q p ec9403_4037_1_25 (ec9403_4037_1_271 q p) ec9403_4037_1_167 (ec9403_4037_1_403 q p)) (ec9403_4037_1_930 q p)

private theorem ec9403_4037_1_932 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_412 q p) ec9403_4037_1_190 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_412 q p) (Nat.add ec9403_4037_1_260 ec9403_4037_1_190) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_4037_1_412 q p) ec9403_4037_1_260 ec9403_4037_1_190 Bool.true Bool.true (ec9403_4037_1_931 q p)

private theorem ec9403_4037_1_933 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) ec9403_4037_1_384 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_588 ec9403_4037_1_384) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ ec9403_4037_1_736 q p X ec9403_4037_1_588 ec9403_4037_1_384 Bool.false Bool.true (ec9403_4037_1_929 q p X h)

private theorem ec9403_4037_1_934 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_412 q p) (Nat.add ec9403_4037_1_260 ec9403_4037_1_190) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_932 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec9403_4037_1_412 q p) ec9403_4037_1_133 Bool.true (nat_lit 18446744073709551614) (ec9403_4037_1_414 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_4037_1_58 (nat_lit 0) ec9403_4037_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec9403_4037_1_412 q p)) (ec9403_4037_1_638 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec9403_4037_1_935 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec9403_4037_1_27 ec9403_4037_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_429 ec9403_4037_1_402) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_843 q p X (ec9403_4037_1_832 q p X)

private theorem ec9403_4037_1_936 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_429 ec9403_4037_1_402) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_935 q p X ec9403_4037_1_101

private theorem ec9403_4037_1_937 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec9403_4037_1_58 (ec9403_4037_1_271 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 73786976294838206468) ec9403_4037_1_55 (ec9403_4037_1_362 q p) (Nat.add ec9403_4037_1_260 ec9403_4037_1_190) ec9403_4037_1_58 (ec9403_4037_1_271 q p) ec9403_4037_1_95 (ec9403_4037_1_65 ec9403_4037_1_25) (ec9403_4037_1_638 q p) (ec9403_4037_1_411 q p ec9403_4037_1_25 (ec9403_4037_1_271 q p) ec9403_4037_1_167 (ec9403_4037_1_403 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec9403_4037_1_934 q p)

private theorem ec9403_4037_1_938 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_271 q p) (ec9403_4037_1_396 X))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_271 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_396 X))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules Bool.true (ec9403_4037_1_271 q p) (ec9403_4037_1_396 X)).2 (ec9403_4037_1_937 q p)

private theorem ec9403_4037_1_939 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.mul (Nat.succ (nat_lit 146111)) ec9403_4037_1_561) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_734 q p X ec9403_4037_1_561 Bool.false (nat_lit 146111) (ec9403_4037_1_936 q p X)

private theorem ec9403_4037_1_940 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec9403_4037_1_299 ec9403_4037_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_410 ec9403_4037_1_425) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_864 q p X (ec9403_4037_1_828 q p X)

private theorem ec9403_4037_1_941 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_410 ec9403_4037_1_425) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_940 q p X ec9403_4037_1_198

private theorem ec9403_4037_1_942 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec9403_4037_1_70 ec9403_4037_1_27)) (Nat.add ec9403_4037_1_388 ec9403_4037_1_404) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_871 q p X (ec9403_4037_1_833 q p X)

private theorem ec9403_4037_1_943 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec9403_4037_1_31 ec9403_4037_1_282 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_387 ec9403_4037_1_376) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_855 q p X (ec9403_4037_1_850 q p X)

private theorem ec9403_4037_1_944 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_387 ec9403_4037_1_376) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_943 q p X (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec9403_4037_1_945 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.mul (Nat.succ (nat_lit 2282)) ec9403_4037_1_562) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_734 q p X ec9403_4037_1_562 Bool.false (nat_lit 2282) (ec9403_4037_1_941 q p X)

private theorem ec9403_4037_1_946 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 22594224) ec9403_4037_1_349 (Nat.add (Nat.add ec9403_4037_1_741 ec9403_4037_1_744) (Nat.mul (Nat.succ n) (Nat.add (ec9403_4037_1_352 ec9403_4037_1_296) (Nat.add ec9403_4037_1_502 ec9403_4037_1_400))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) (Nat.add ec9403_4037_1_741 ec9403_4037_1_744) Bool.true → @LT.lt Real Real.instLT (ec9403_4037_1_579 q p X) (ec9403_4037_1_306 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_925 q p X (ec9403_4037_1_727 q p X ec9403_4037_1_296 (ec9403_4037_1_306 q p) (ec9403_4037_1_692 q p X) (ec9403_4037_1_764 q p X))

private theorem ec9403_4037_1_947 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 22594224) ec9403_4037_1_349 (Nat.add (Nat.add ec9403_4037_1_741 ec9403_4037_1_744) (Nat.mul (Nat.succ (nat_lit 31)) (Nat.add (ec9403_4037_1_352 ec9403_4037_1_296) (Nat.add ec9403_4037_1_502 ec9403_4037_1_400))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) (Nat.add ec9403_4037_1_741 ec9403_4037_1_744) Bool.true → @LT.lt Real Real.instLT (ec9403_4037_1_579 q p X) (ec9403_4037_1_306 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_946 q p X (nat_lit 31)

private theorem ec9403_4037_1_948 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22594224) ec9403_4037_1_349 (ec9403_4037_1_724 q p X)) (Nat.add ec9403_4037_1_741 ec9403_4037_1_744) Bool.true → @LT.lt Real Real.instLT (ec9403_4037_1_579 q p X) (ec9403_4037_1_306 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_947 q p X (@Eq.refl Bool Bool.true)

private theorem ec9403_4037_1_949 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_557 ec9403_4037_1_603) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_911 q p X (ec9403_4037_1_712 q p X ec9403_4037_1_595 Bool.false (nat_lit 37567) (ec9403_4037_1_715 q p X ec9403_4037_1_373 (ec9403_4037_1_35 q p) ec9403_4037_1_476 ec9403_4037_1_444 (ec9403_4037_1_709 q p X ec9403_4037_1_313 ec9403_4037_1_373 (ec9403_4037_1_700 q p X) (ec9403_4037_1_710 q p X)) (ec9403_4037_1_761 q p X) (ec9403_4037_1_751 q p)))

private theorem ec9403_4037_1_950 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.mul (Nat.succ (nat_lit 584447)) ec9403_4037_1_551) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_734 q p X ec9403_4037_1_551 Bool.false (nat_lit 584447) (ec9403_4037_1_944 q p X)

private theorem ec9403_4037_1_951 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_725 q p X) ec9403_4037_1_29 ec9403_4037_1_372 → @Eq Real ec9403_4037_1_29 ec9403_4037_1_169 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_556 ec9403_4037_1_372) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_731 q p X ec9403_4037_1_169 ec9403_4037_1_29 ec9403_4037_1_556 ec9403_4037_1_372 (ec9403_4037_1_942 q p X)

private theorem ec9403_4037_1_952 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) ec9403_4037_1_619 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_568 ec9403_4037_1_619) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_736 q p X ec9403_4037_1_568 ec9403_4037_1_619 Bool.false Bool.false (ec9403_4037_1_945 q p X)

private theorem ec9403_4037_1_953 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_612 ec9403_4037_1_618) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_876 q p X (ec9403_4037_1_837 q p X)

private theorem ec9403_4037_1_954 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) ec9403_4037_1_670 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_645 ec9403_4037_1_670) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_713 q p X ec9403_4037_1_645 ec9403_4037_1_670 Bool.false Bool.false (ec9403_4037_1_949 q p X)

private theorem ec9403_4037_1_955 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec9403_4037_1_282 ec9403_4037_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_356 ec9403_4037_1_390) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_875 q p X (ec9403_4037_1_842 q p X)

private theorem ec9403_4037_1_956 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_356 ec9403_4037_1_390) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_955 q p X ec9403_4037_1_343

private theorem ec9403_4037_1_957 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) ec9403_4037_1_569 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_555 ec9403_4037_1_569) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_736 q p X ec9403_4037_1_555 ec9403_4037_1_569 Bool.false Bool.false (ec9403_4037_1_950 q p X)

private theorem ec9403_4037_1_958 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec9403_4037_1_29 ec9403_4037_1_169 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_546 ec9403_4037_1_350) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_910 q p X (ec9403_4037_1_790 q p X)

private theorem ec9403_4037_1_959 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_546 ec9403_4037_1_350) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_958 q p X ec9403_4037_1_193

private theorem ec9403_4037_1_960 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.mul (Nat.succ (nat_lit 1940517)) ec9403_4037_1_545) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_734 q p X ec9403_4037_1_545 Bool.false (nat_lit 1940517) (ec9403_4037_1_956 q p X)

private theorem ec9403_4037_1_961 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.mul (Nat.succ (nat_lit 37567)) ec9403_4037_1_598) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_712 q p X ec9403_4037_1_598 Bool.false (nat_lit 37567) (ec9403_4037_1_959 q p X)

private theorem ec9403_4037_1_962 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) ec9403_4037_1_604 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_549 ec9403_4037_1_604) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_736 q p X ec9403_4037_1_549 ec9403_4037_1_604 Bool.false Bool.false (ec9403_4037_1_960 q p X)

private theorem ec9403_4037_1_963 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec9403_4037_1_520 q p X) (ec9403_4037_1_550 q p X) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_584 ec9403_4037_1_431) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_922 q p X (ec9403_4037_1_806 q p X)

private theorem ec9403_4037_1_964 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_364 ec9403_4037_1_521) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_834 q p X (ec9403_4037_1_920 q p X)

private theorem ec9403_4037_1_965 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_611 ec9403_4037_1_597) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_865 q p X (ec9403_4037_1_912 q p X)

private theorem ec9403_4037_1_966 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) ec9403_4037_1_659 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_655 ec9403_4037_1_659) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_736 q p X ec9403_4037_1_655 ec9403_4037_1_659 Bool.false Bool.false (ec9403_4037_1_965 q p X)

private theorem ec9403_4037_1_967 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_538 ec9403_4037_1_558) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_916 q p X (ec9403_4037_1_891 q p X)

private theorem ec9403_4037_1_968 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_568 ec9403_4037_1_619) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_952 q p X (ec9403_4037_1_827 q p X)

private theorem ec9403_4037_1_969 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_654 ec9403_4037_1_650) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_918 q p X (ec9403_4037_1_924 q p X)

private theorem ec9403_4037_1_970 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) ec9403_4037_1_687 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_653 ec9403_4037_1_687) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_736 q p X ec9403_4037_1_653 ec9403_4037_1_687 Bool.false Bool.false (ec9403_4037_1_968 q p X)

private theorem ec9403_4037_1_971 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_588 ec9403_4037_1_384) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ ec9403_4037_1_933 q p X h (ec9403_4037_1_885 q p X)

private theorem ec9403_4037_1_972 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec9403_4037_1_29 ec9403_4037_1_169 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_556 ec9403_4037_1_372) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_951 q p X (ec9403_4037_1_860 q p X)

private theorem ec9403_4037_1_973 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_556 ec9403_4037_1_372) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_972 q p X ec9403_4037_1_193

private theorem ec9403_4037_1_974 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_573 ec9403_4037_1_605) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_847 q p X (ec9403_4037_1_961 q p X)

private theorem ec9403_4037_1_975 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) ec9403_4037_1_644 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_628 ec9403_4037_1_644) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ ec9403_4037_1_736 q p X ec9403_4037_1_628 ec9403_4037_1_644 Bool.true Bool.false (ec9403_4037_1_971 q p X h)

private theorem ec9403_4037_1_976 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.mul (Nat.succ (nat_lit 146111)) ec9403_4037_1_617) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_734 q p X ec9403_4037_1_617 Bool.false (nat_lit 146111) (ec9403_4037_1_973 q p X)

private theorem ec9403_4037_1_977 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) ec9403_4037_1_633 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_647 ec9403_4037_1_633) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_713 q p X ec9403_4037_1_647 ec9403_4037_1_633 Bool.false Bool.false (ec9403_4037_1_974 q p X)

private theorem ec9403_4037_1_978 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_504 ec9403_4037_1_606) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_898 q p X (ec9403_4037_1_938 q p X)

private theorem ec9403_4037_1_979 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.mul (Nat.succ (nat_lit 31)) ec9403_4037_1_639) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_734 q p X ec9403_4037_1_639 Bool.false (nat_lit 31) (ec9403_4037_1_978 q p X)

private theorem ec9403_4037_1_980 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) ec9403_4037_1_631 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_643 ec9403_4037_1_631) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_736 q p X ec9403_4037_1_643 ec9403_4037_1_631 Bool.false Bool.false (ec9403_4037_1_979 q p X)

private theorem ec9403_4037_1_981 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_549 ec9403_4037_1_604) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_962 q p X (ec9403_4037_1_895 q p X)

private theorem ec9403_4037_1_982 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_581 ec9403_4037_1_594) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ ec9403_4037_1_890 q p X h (ec9403_4037_1_964 q p X)

private theorem ec9403_4037_1_983 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) ec9403_4037_1_698 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_646 ec9403_4037_1_698) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ ec9403_4037_1_713 q p X ec9403_4037_1_646 ec9403_4037_1_698 Bool.true Bool.false (ec9403_4037_1_982 q p X h)

private theorem ec9403_4037_1_984 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_555 ec9403_4037_1_569) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_957 q p X (ec9403_4037_1_939 q p X)

private theorem ec9403_4037_1_985 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_590 ec9403_4037_1_621) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_902 q p X (ec9403_4037_1_976 q p X)

private theorem ec9403_4037_1_986 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) ec9403_4037_1_640 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_656 ec9403_4037_1_640) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_736 q p X ec9403_4037_1_656 ec9403_4037_1_640 Bool.false Bool.false (ec9403_4037_1_985 q p X)

private theorem ec9403_4037_1_987 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_655 ec9403_4037_1_659) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_966 q p X (ec9403_4037_1_953 q p X)

private theorem ec9403_4037_1_988 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_647 ec9403_4037_1_633) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_977 q p X (ec9403_4037_1_967 q p X)

private theorem ec9403_4037_1_989 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) ec9403_4037_1_702 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_693 ec9403_4037_1_702) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_713 q p X ec9403_4037_1_693 ec9403_4037_1_702 Bool.false Bool.false (ec9403_4037_1_988 q p X)

private theorem ec9403_4037_1_990 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_628 ec9403_4037_1_644) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ ec9403_4037_1_975 q p X h (ec9403_4037_1_981 q p X)

private theorem ec9403_4037_1_991 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) ec9403_4037_1_701 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_690 ec9403_4037_1_701) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ ec9403_4037_1_736 q p X ec9403_4037_1_690 ec9403_4037_1_701 Bool.true Bool.false (ec9403_4037_1_990 q p X h)

private theorem ec9403_4037_1_992 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_646 ec9403_4037_1_698) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ ec9403_4037_1_983 q p X h (ec9403_4037_1_969 q p X)

private theorem ec9403_4037_1_993 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) ec9403_4037_1_742 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.add ec9403_4037_1_723 ec9403_4037_1_742) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ ec9403_4037_1_713 q p X ec9403_4037_1_723 ec9403_4037_1_742 Bool.true Bool.false (ec9403_4037_1_992 q p X h)

private theorem ec9403_4037_1_994 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_656 ec9403_4037_1_640) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_986 q p X (ec9403_4037_1_984 q p X)

private theorem ec9403_4037_1_995 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) ec9403_4037_1_705 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_694 ec9403_4037_1_705) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_736 q p X ec9403_4037_1_694 ec9403_4037_1_705 Bool.false Bool.false (ec9403_4037_1_994 q p X)

private theorem ec9403_4037_1_996 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_690 ec9403_4037_1_701) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ ec9403_4037_1_991 q p X h (ec9403_4037_1_987 q p X)

private theorem ec9403_4037_1_997 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) ec9403_4037_1_744 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_725 q p X) (Nat.add ec9403_4037_1_741 ec9403_4037_1_744) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) ↦ ec9403_4037_1_736 q p X ec9403_4037_1_741 ec9403_4037_1_744 Bool.true Bool.false (ec9403_4037_1_996 q p X h)

private theorem ec9403_4037_1_998 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec9403_4037_1_294 q p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec9403_4037_1_294 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec9403_4037_1_294 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_323 q p

private theorem ec9403_4037_1_999 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) n)) (@LT.lt Real Real.instLT (ec9403_4037_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) n)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_28 q p

private theorem ec9403_4037_1_1001 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec9403_4037_1_273 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_753 q p

private theorem ec9403_4037_1_1002 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_92 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_666 q p X

private theorem ec9403_4037_1_1004 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_665 q p X) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_667 q p X

private theorem ec9403_4037_1_1005 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_712 q p X

private theorem ec9403_4037_1_1008 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X) ec9403_4037_1_92 (ec9403_4037_1_661 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_663 q p X

private theorem ec9403_4037_1_1009 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_92 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_662 q p X

private theorem ec9403_4037_1_1011 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_677 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_677 q p X) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_677 q p X) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_683 q p X

private theorem ec9403_4037_1_1013 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) ec9403_4037_1_2 (ec9403_4037_1_524 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_754 q p X

private theorem ec9403_4037_1_1016 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_665 q p X) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_665 q p X) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_665 q p X) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_668 q p X

private theorem ec9403_4037_1_1018 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_676 q p X

private theorem ec9403_4037_1_1019 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_121 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_674 q p X

private theorem ec9403_4037_1_1020 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) ec9403_4037_1_37 (ec9403_4037_1_623 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_748 q p X

private theorem ec9403_4037_1_1022 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X)) (ec9403_4037_1_294 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_121 ec9403_4037_1_37) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_747 q p X

private theorem ec9403_4037_1_1023 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_121 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_675 q p X

private theorem ec9403_4037_1_1025 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_677 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_677 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_681 q p X

private theorem ec9403_4037_1_1026 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X) ec9403_4037_1_24 (ec9403_4037_1_523 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_746 q p X

private theorem ec9403_4037_1_1028 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec9403_4037_1_23 (ec9403_4037_1_528 q p X) ec9403_4037_1_23 (ec9403_4037_1_528 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_548 q p X

private theorem ec9403_4037_1_1029 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X) ec9403_4037_1_48 (ec9403_4037_1_622 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_740 q p X

private theorem ec9403_4037_1_1031 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_677 q p X) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_677 q p X) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_680 q p X

private theorem ec9403_4037_1_1032 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_677 q p X) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_677 q p X) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_677 q p X) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_679 q p X

private theorem ec9403_4037_1_1033 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec9403_4037_1_396 X) (ec9403_4037_1_516 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_4037_1_396 X) (ec9403_4037_1_516 q p X)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_601 q p X

private theorem ec9403_4037_1_1034 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec9403_4037_1_610 q p X) (ec9403_4037_1_294 q p)) → @LT.lt Real Real.instLT (ec9403_4037_1_1000 q p) (ec9403_4037_1_1007 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec9403_4037_1_610 q p X) (ec9403_4037_1_294 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec9403_4037_1_1007 q p X) (ec9403_4037_1_1000 q p) h

private theorem ec9403_4037_1_1035 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) n)) (@LT.lt Real Real.instLT (ec9403_4037_1_14 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec9403_4037_1_14 q p) n)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_999 q p

private theorem ec9403_4037_1_1036 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_92 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1009 q p X

private theorem ec9403_4037_1_1037 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_665 q p X) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1004 q p X

private theorem ec9403_4037_1_1039 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec9403_4037_1_23 (ec9403_4037_1_528 q p X) ec9403_4037_1_23 (ec9403_4037_1_528 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1028 q p X

private theorem ec9403_4037_1_1040 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X) ec9403_4037_1_48 (ec9403_4037_1_622 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1029 q p X

private theorem ec9403_4037_1_1042 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X) ec9403_4037_1_92 (ec9403_4037_1_661 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1008 q p X

private theorem ec9403_4037_1_1044 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_92 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1002 q p X

private theorem ec9403_4037_1_1045 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_665 q p X) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_665 q p X) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_665 q p X) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1016 q p X

private theorem ec9403_4037_1_1048 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X) ec9403_4037_1_24 (ec9403_4037_1_523 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1026 q p X

private theorem ec9403_4037_1_1052 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec9403_4037_1_294 q p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec9403_4037_1_294 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec9403_4037_1_294 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_998 q p

private theorem ec9403_4037_1_1053 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec9403_4037_1_273 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec9403_4037_1_1001 q p

private theorem ec9403_4037_1_1054 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_707 q p X) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1005 q p X

private theorem ec9403_4037_1_1057 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1018 q p X

private theorem ec9403_4037_1_1058 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_677 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_677 q p X) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_677 q p X) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1011 q p X

private theorem ec9403_4037_1_1061 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X)) (ec9403_4037_1_294 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_121 ec9403_4037_1_37) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1022 q p X

private theorem ec9403_4037_1_1062 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_677 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_4037_1_677 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1025 q p X

private theorem ec9403_4037_1_1064 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) ec9403_4037_1_2 (ec9403_4037_1_524 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1013 q p X

private theorem ec9403_4037_1_1065 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_677 q p X) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_677 q p X) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1031 q p X

private theorem ec9403_4037_1_1067 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) ec9403_4037_1_37 (ec9403_4037_1_623 q p X) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1020 q p X

private theorem ec9403_4037_1_1068 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_677 q p X) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_677 q p X) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_4037_1_677 q p X) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1032 q p X

private theorem ec9403_4037_1_1069 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_121 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1023 q p X

private theorem ec9403_4037_1_1070 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_121 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec9403_4037_1_1019 q p X

private theorem ec9403_4037_1_1071 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_4037_1_456 X) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec9403_4037_1_275 q p) (ec9403_4037_1_396 X))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_275 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_4037_1_396 X))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_4037_1_456 X)) ↦ (ec9403_4037_1_512 q p X).2.2.2.2.2.2.1 ((ec9403_4037_1_508 q p X).1 ((ec9403_4037_1_225 q p).1 (ec9403_4037_1_750 q p)) h)

private theorem ec9403_4037_1_1072 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → Not (@LE.le Real Real.instLE (ec9403_4037_1_610 q p X) (ec9403_4037_1_294 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (X : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W q p) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) X)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (h_1 : Not (@LE.le Real Real.instLE (ec9403_4037_1_610 q p X) (ec9403_4037_1_294 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec9403_4037_1_456 X) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (fun (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec9403_4037_1_456 X) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4) ec9403_4037_1_23 (ec9403_4037_1_1041 q p X) (Nat.add ec9403_4037_1_83 ec9403_4037_1_99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_4037_1_1050 q p X) ec9403_4037_1_83 ec9403_4037_1_99 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec9403_4037_1_1050 q p X) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_4037_1_1043 q p X) (nat_lit 0) ec9403_4037_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec9403_4037_1_1050 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4) ec9403_4037_1_23 (ec9403_4037_1_1041 q p X) (nat_lit 1) (ec9403_4037_1_1043 q p X) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec9403_4037_1_1039 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec9403_4037_1_92 (ec9403_4037_1_661 q p X) (Nat.add ec9403_4037_1_216 ec9403_4037_1_442) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_4037_1_1043 q p X) (nat_lit 0) (ec9403_4037_1_103 (nat_lit 1)) (ec9403_4037_1_1037 q p X) (ec9403_4037_1_1036 q p X (nat_lit 1) (ec9403_4037_1_1043 q p X) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec9403_4037_1_1048 q p X)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec9403_4037_1_1045 q p X ec9403_4037_1_216 ec9403_4037_1_442 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_4037_1_1046 q p X) (ec9403_4037_1_456 X) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_4037_1_159 (nat_lit 0) (ec9403_4037_1_1036 q p X ec9403_4037_1_24 (ec9403_4037_1_456 X) (ec9403_4037_1_1038 q p X) (ec9403_4037_1_1040 q p X)) (ec9403_4037_1_1037 q p X) h) (ec9403_4037_1_1045 q p X ec9403_4037_1_243 ec9403_4037_1_357 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec9403_4037_1_1046 q p X) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_4037_1_1049 q p X) (nat_lit 0) ec9403_4037_1_208 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec9403_4037_1_1046 q p X)) (ec9403_4037_1_1044 q p X ec9403_4037_1_48 (ec9403_4037_1_1049 q p X) (ec9403_4037_1_1047 q p X) (ec9403_4037_1_1042 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_4037_1_1000 q p) (ec9403_4037_1_1049 q p X) ((ec9403_4037_1_291 q p).2.2.1 (ec9403_4037_1_1035 q p ec9403_4037_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1) (ec9403_4037_1_1034 q p X h_1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec9403_4037_1_1046 q p X) (ec9403_4037_1_1049 q p X) (ec9403_4037_1_1027 q p X) ec9403_4037_1_209 ec9403_4037_1_283 (ec9403_4037_1_1036 q p X ec9403_4037_1_48 (ec9403_4037_1_1049 q p X) (ec9403_4037_1_1047 q p X) (ec9403_4037_1_1042 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec9403_4037_1_1046 q p X) (ec9403_4037_1_456 X) (ec9403_4037_1_1043 q p X) ec9403_4037_1_181 ec9403_4037_1_119 (ec9403_4037_1_1044 q p X ec9403_4037_1_24 (ec9403_4037_1_456 X) (ec9403_4037_1_1038 q p X) (ec9403_4037_1_1040 q p X)) (ec9403_4037_1_1044 q p X (nat_lit 1) (ec9403_4037_1_1043 q p X) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec9403_4037_1_1048 q p X))) (ec9403_4037_1_1033 q p X)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_4037_1_1050 q p X) (ec9403_4037_1_1043 q p X) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_4037_1_51 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4) ec9403_4037_1_23 (ec9403_4037_1_1041 q p X) (nat_lit 1) (ec9403_4037_1_1043 q p X) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec9403_4037_1_1039 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec9403_4037_1_1050 q p X)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec9403_4037_1_271 q p) (ec9403_4037_1_396 X)).2.2.2.2.2.1 (ec9403_4037_1_1035 q p ec9403_4037_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 65))).1 h))) (@Eq.refl Bool Bool.true)) fun (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_4037_1_456 X)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 5804752) ec9403_4037_1_322 (ec9403_4037_1_704 q p X) (Nat.add ec9403_4037_1_723 ec9403_4037_1_742) (ec9403_4037_1_993 q p X h (ec9403_4037_1_989 q p X (ec9403_4037_1_954 q p X (ec9403_4037_1_713 q p X ec9403_4037_1_625 ec9403_4037_1_627 Bool.false Bool.false (ec9403_4037_1_1054 q p X ec9403_4037_1_624 Bool.false (nat_lit 7) (ec9403_4037_1_921 q p X (ec9403_4037_1_1071 q p X h_2))) (ec9403_4037_1_1054 q p X ec9403_4037_1_626 Bool.false (nat_lit 7) (ec9403_4037_1_913 q p X (ec9403_4037_1_1052 q p (ec9403_4037_1_456 X) (ec9403_4037_1_1053 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 32) ec9403_4037_1_121 (ec9403_4037_1_671 q p X) (Nat.add ec9403_4037_1_363 ec9403_4037_1_539) (ec9403_4037_1_1051 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec9403_4037_1_456 X)) ec9403_4037_1_238 (Nat.mul (nat_lit 2) ec9403_4037_1_204) (ec9403_4037_1_1061 q p X) (ec9403_4037_1_1062 q p X (ec9403_4037_1_456 X) ec9403_4037_1_204 (nat_lit 2) (ec9403_4037_1_1070 q p X ec9403_4037_1_2 (ec9403_4037_1_456 X) (ec9403_4037_1_1060 q p X) (ec9403_4037_1_1067 q p X))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec9403_4037_1_1068 q p X ec9403_4037_1_363 ec9403_4037_1_539 Bool.true Bool.true (ec9403_4037_1_1065 q p X ec9403_4037_1_345 Bool.true (nat_lit 1) (ec9403_4037_1_1058 q p X (ec9403_4037_1_1051 q p) (ec9403_4037_1_1063 q p X) ec9403_4037_1_246 ec9403_4037_1_256 (ec9403_4037_1_1070 q p X ec9403_4037_1_37 (ec9403_4037_1_1051 q p) (ec9403_4037_1_623 q p X) (ec9403_4037_1_743 q p X)) (ec9403_4037_1_1069 q p X ec9403_4037_1_93 (ec9403_4037_1_1063 q p X) (ec9403_4037_1_1056 q p X) (ec9403_4037_1_1057 q p X)) (ec9403_4037_1_1034 q p X h_1))) (ec9403_4037_1_1068 q p X ec9403_4037_1_424 ec9403_4037_1_325 Bool.false Bool.true (ec9403_4037_1_1065 q p X ec9403_4037_1_409 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec9403_4037_1_1059 q p X) (ec9403_4037_1_1063 q p X) (ec9403_4037_1_1027 q p X) ec9403_4037_1_255 ec9403_4037_1_309 (ec9403_4037_1_1070 q p X ec9403_4037_1_93 (ec9403_4037_1_1063 q p X) (ec9403_4037_1_1056 q p X) (ec9403_4037_1_1057 q p X)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec9403_4037_1_1059 q p X) (ec9403_4037_1_456 X) (ec9403_4037_1_1055 q p X) ec9403_4037_1_214 ec9403_4037_1_166 (ec9403_4037_1_1069 q p X ec9403_4037_1_2 (ec9403_4037_1_456 X) (ec9403_4037_1_1060 q p X) (ec9403_4037_1_1067 q p X)) (ec9403_4037_1_1069 q p X (nat_lit 1) (ec9403_4037_1_1055 q p X) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec9403_4037_1_1064 q p X))) (ec9403_4037_1_1033 q p X))) (ec9403_4037_1_1058 q p X (ec9403_4037_1_1066 q p X) (ec9403_4037_1_1051 q p) ec9403_4037_1_211 ec9403_4037_1_238 (ec9403_4037_1_1062 q p X (ec9403_4037_1_1055 q p X) ec9403_4037_1_189 (nat_lit 2) (ec9403_4037_1_1070 q p X (nat_lit 1) (ec9403_4037_1_1055 q p X) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec9403_4037_1_1064 q p X))) (ec9403_4037_1_1061 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec9403_4037_1_1051 q p) (ec9403_4037_1_1066 q p X) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec9403_4037_1_1051 q p) (ec9403_4037_1_1066 q p X)) (ec9403_4037_1_306 q p) (ec9403_4037_1_579 q p X) (ec9403_4037_1_1052 q p (ec9403_4037_1_1055 q p X) (ec9403_4037_1_1053 q p)) (ec9403_4037_1_948 q p X (ec9403_4037_1_997 q p X h (ec9403_4037_1_995 q p X (ec9403_4037_1_970 q p X (ec9403_4037_1_980 q p X (ec9403_4037_1_734 q p X ec9403_4037_1_629 Bool.false (nat_lit 31) (ec9403_4037_1_963 q p X (ec9403_4037_1_1071 q p X h_2))))))))))))))))))))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Approximate a momentum either in the sector of a regular bin, or very
small, by a multiple of a vector in the closed sector, controlling vertical error. -/
private theorem near_sector_q846_oai (hx : x.reg)
    (hX : X ∈ x.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4) :
    ∃ a ∈ x.I, |X 1 - a * X 0| ≤ (p.B ^ 300)⁻¹ := by
  rcases hX with h | h
  · obtain ⟨hX, hs⟩ := hx.sector h
    refine ⟨_, hs, ?_⟩
    rw [slope, div_mul_cancel₀ _ hX.ne', sub_self, abs_zero]
    exact (@Classical.byContradiction (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@NegZeroClass.toZero Real (@SubNegZeroMonoid.toNegZeroClass Real (@SubtractionMonoid.toSubNegZeroMonoid Real (@AddGroup.toSubtractionMonoid Real Real.instAddGroup)))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))))) fun (h : Not (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@NegZeroClass.toZero Real (@SubNegZeroMonoid.toNegZeroClass Real (@SubtractionMonoid.toSubNegZeroMonoid Real (@AddGroup.toSubtractionMonoid Real Real.instAddGroup)))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@NegZeroClass.toZero Real (@SubNegZeroMonoid.toNegZeroClass Real (@SubtractionMonoid.toSubNegZeroMonoid Real (@AddGroup.toSubtractionMonoid Real Real.instAddGroup)))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))).2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1))) (@Eq.refl Bool Bool.true))
  · have hlo : x.lo ∈ x.I := ⟨le_rfl, hx.lo_lt_hi.le⟩
    refine ⟨_, hlo, ?_⟩
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖X 1‖ + ‖x.lo * X 0‖ := norm_sub_le _ _
      _ ≤ ‖X‖ + p.U * ‖X‖ := by
        rw [norm_mul]
        gcongr
        · exact PiLp.norm_apply_le X 1
        · exact p.U_pos.le
        · exact hx.abs_le hlo
        · exact PiLp.norm_apply_le X 0
      _ ≤ _ := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec9403_4037_1_610 q p X) (ec9403_4037_1_294 q p)) (ec9403_4037_1_1072 q p X h))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin.near_sector_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin.near_sector_q846_oai
