-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Effective.can_snd_s844
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T18:06:53.066483+00:00
-- url     : https://prove2.me/submissions/a48cc339-894d-4f27-a493-67ecee86d154

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.PartrecCode
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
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
import Definitions.hex_a4.hex_37.Def_OAIQ844VE027
import Definitions.hex_0c.hex_9c.Def_OAIQ844VE028

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Effective.repAddEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAddHom _root_.OAI.NumberTheory.Transcendence.Effective.repLinearMap _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repRingHom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic computation: logical operations, tuples; recursion tactics

Effectiveness lemmas. Typically don't have to be invoked by name: just use
the `eff` tactic. See Tactic.lean for a guide.

Also adds `eff_destruct`, `eff_rec` for case splitting, recursion;
see below for usage.
-/

section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ### Logic -/

/-! ### Bool -/

/-! ### Prod -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem can_snd_s844_oai :
    Can ((@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β))) := by
  exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.second OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.second OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β)) fun (α : Type u) (β : Type v) [h : OAI.NumberTheory.Transcendence.Effective.ERep α] [h_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] (p : Prod α β) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.second OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE (Prod α β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β h h_1) p) (@OAI.NumberTheory.Transcendence.Effective.getE β h_1 (@Prod.snd α β p)) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (h_2 : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (Prod α β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β h h_1) p)) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.second OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE β h_1 (@Prod.snd α β p)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.second OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE β h_1 (@Prod.snd α β p)) (OAI.NumberTheory.Transcendence.Effective.Tactic.secondEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE α h (@Prod.fst α β p)) (@OAI.NumberTheory.Transcendence.Effective.getE β h_1 (@Prod.snd α β p)) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (Prod α β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β h h_1) p) h_2)))))

universe z

/-! ### Sigma -/

/-! ### Subtype -/

/-! ### Trivial types -/

/-! ### Function combinators, casts -/

end OAI.NumberTheory.Transcendence.Effective

/-!
# Case splitting

`eff_destruct x with [] [y z]` splits on x in an eff goal (e.g. on a list:
nil or cons). Give one bracketed group of names per constructor in order,
one name per argument (`eff_intro` style).

Leaves goals for prerequisites (typically compute x); then the original
goal in each case, after substituting x. Use distinct names to avoid surprises
when substitution reorders the context. If you want to keep an equation
instead of substitution (or the target to split on is not a variable) use
`eff_destruct h : t with ...`.

With `eff_destruct!`, prerequisites are solved automatically (like `eff`).

This works off case split lemmas, `` lemmas delivering
`splitOnE x A` from prerequisites followed by an arrow input per
branch, wrapped with `eCase` and binding some parameters followed by a
last binder, an equation `x = ...`. See below for examples. Branches
don't *have* to correspond to constructors.
-/
end
end

theorem solution.{u, v} : type_of% @OAI.NumberTheory.Transcendence.Effective.can_snd_s844_oai.{u, v} := @OAI.NumberTheory.Transcendence.Effective.can_snd_s844_oai.{u, v}
