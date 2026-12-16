-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Effective.eff_nat_unpair_s844
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T18:07:00.783878+00:00
-- url     : https://prove2.me/submissions/c80570bf-99a8-40da-b4b1-6b93b0f6d73f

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
import Definitions.hex_77.hex_d2.Def_OAIQ844VE055

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Program
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Program synthesis kernel

A small set of rules for the eff tactics.

A judgment `Runs s e A` says program e solves task A at environment s.
Usually e is a metavariable in a smaller context (for uniformity).

Internally we use unwrapped proofs, i.e. `Solves A (e.run s)`. Unwrapped
proofs for functions can be applied by simple argument application (without
repeating the task), thanks to definitional equalities for the operational
semantics.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Nat.Partrec (Code)
open Encodable

universe u v

/-! ### Computability preliminaries -/

variable {α : Type u} [Primcodable α]

/-! ### Programs -/

/-! ### Rules -/

open EProg

/-! ### Recursion -/


/-! ### I/O -/


theorem eff_nat_iff {f : ℕ → ℕ} : Eff f ↔ Computable f :=
  can_nat_iff.trans ⟨
    fun ⟨_, hg, h⟩ => hg.of_eq h,
    fun hf => ⟨_, hf, fun _ => rfl⟩
  ⟩

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_DataOps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computation with options, sums, natural numbers and Fin

More basics for `eff` (see Tactic.lean, Basic.lean).
-/

section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

namespace Tactic


end Tactic

/-! ### Option -/

/-! ### Sum -/

universe z

/-! ### More recursors -/

/-! ### Natural numbers -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem eff_nat_unpair_s844_oai : Eff Nat.unpair := by
  exact (have a := @Iff.mpr (@OAI.NumberTheory.Transcendence.Effective.Eff (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) fun (n : Nat) ↦ @Prod.fst Nat Nat (Nat.unpair n)) (@Computable Nat Nat (@Primcodable.ofDenumerable Nat Denumerable.nat) (@Primcodable.ofDenumerable Nat Denumerable.nat) fun (n : Nat) ↦ @Prod.fst Nat Nat (Nat.unpair n)) (@OAI.NumberTheory.Transcendence.Effective.eff_nat_iff fun (n : Nat) ↦ @Prod.fst Nat Nat (Nat.unpair n)) (@Computable.comp Nat (Prod Nat Nat) Nat (@Primcodable.ofDenumerable Nat Denumerable.nat) (@Primcodable.prod Nat Nat (@Primcodable.ofDenumerable Nat Denumerable.nat) (@Primcodable.ofDenumerable Nat Denumerable.nat)) (@Primcodable.ofDenumerable Nat Denumerable.nat) (@Prod.fst Nat Nat) Nat.unpair (@Computable.fst Nat Nat (@Primcodable.ofDenumerable Nat Denumerable.nat) (@Primcodable.ofDenumerable Nat Denumerable.nat)) Computable.unpair);
have b := @Iff.mpr (@OAI.NumberTheory.Transcendence.Effective.Eff (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) fun (n : Nat) ↦ @Prod.snd Nat Nat (Nat.unpair n)) (@Computable Nat Nat (@Primcodable.ofDenumerable Nat Denumerable.nat) (@Primcodable.ofDenumerable Nat Denumerable.nat) fun (n : Nat) ↦ @Prod.snd Nat Nat (Nat.unpair n)) (@OAI.NumberTheory.Transcendence.Effective.eff_nat_iff fun (n : Nat) ↦ @Prod.snd Nat Nat (Nat.unpair n)) (@Computable.comp Nat (Prod Nat Nat) Nat (@Primcodable.ofDenumerable Nat Denumerable.nat) (@Primcodable.prod Nat Nat (@Primcodable.ofDenumerable Nat Denumerable.nat) (@Primcodable.ofDenumerable Nat Denumerable.nat)) (@Primcodable.ofDenumerable Nat Denumerable.nat) (@Prod.snd Nat Nat) Nat.unpair (@Computable.snd Nat Nat (@Primcodable.ofDenumerable Nat Denumerable.nat) (@Primcodable.ofDenumerable Nat Denumerable.nat)) Computable.unpair);
@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) fun (n : Nat) ↦ @Prod.fst Nat Nat (Nat.unpair n)) a) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) fun (n : Nat) ↦ @Prod.snd Nat Nat (Nat.unpair n)) b) OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prod Nat Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Prod Nat Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) Nat.unpair) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) fun (n : Nat) ↦ @Prod.fst Nat Nat (Nat.unpair n)) a) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) fun (n : Nat) ↦ @Prod.snd Nat Nat (Nat.unpair n)) b) OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prod Nat Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Prod Nat Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) Nat.unpair) fun (n : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) fun (n : Nat) ↦ @Prod.fst Nat Nat (Nat.unpair n)) a) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) fun (n : Nat) ↦ @Prod.snd Nat Nat (Nat.unpair n)) b) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n) (@OAI.NumberTheory.Transcendence.Effective.getE (Prod Nat Nat) (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) (Nat.unpair n)) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n)) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) fun (n : Nat) ↦ @Prod.fst Nat Nat (Nat.unpair n)) a) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) fun (n : Nat) ↦ @Prod.snd Nat Nat (Nat.unpair n)) b) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE (Prod Nat Nat) (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) (Nat.unpair n)) (@id (OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) fun (n : Nat) ↦ @Prod.fst Nat Nat (Nat.unpair n)) a) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) fun (n : Nat) ↦ @Prod.snd Nat Nat (Nat.unpair n)) b) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE (Prod Nat Nat) (@OAI.NumberTheory.Transcendence.Effective.repProd Nat Nat OAI.NumberTheory.Transcendence.Effective.repNat OAI.NumberTheory.Transcendence.Effective.repNat) (Nat.unpair n))) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.pair (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) fun (n : Nat) ↦ @Prod.fst Nat Nat (Nat.unpair n)) a) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) fun (n : Nat) ↦ @Prod.snd Nat Nat (Nat.unpair n)) b) OAI.NumberTheory.Transcendence.Effective.EProg.here)) (OAI.NumberTheory.Transcendence.Effective.eBoth (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Prod.fst Nat Nat (Nat.unpair n))) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Prod.snd Nat Nat (Nat.unpair n)))) (OAI.NumberTheory.Transcendence.Effective.solveBoth (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) fun (n : Nat) ↦ @Prod.fst Nat Nat (Nat.unpair n)) a) OAI.NumberTheory.Transcendence.Effective.EProg.here) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) fun (n : Nat) ↦ @Prod.snd Nat Nat (Nat.unpair n)) b) OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Prod.fst Nat Nat (Nat.unpair n))) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Prod.snd Nat Nat (Nat.unpair n))) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) fun (n : Nat) ↦ @Prod.fst Nat Nat (Nat.unpair n)) a) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Prod.fst Nat Nat (Nat.unpair n))) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) fun (n : Nat) ↦ @Prod.fst Nat Nat (Nat.unpair n)) a (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) n) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n) algorithm)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) fun (n : Nat) ↦ @Prod.snd Nat Nat (Nat.unpair n)) b) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat (@Prod.snd Nat Nat (Nat.unpair n))) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (n : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) fun (n : Nat) ↦ @Prod.snd Nat Nat (Nat.unpair n)) b (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) n) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat n) algorithm)))))))

/-! ### Fin -/

end OAI.NumberTheory.Transcendence.Effective
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Effective.eff_nat_unpair_s844_oai := @OAI.NumberTheory.Transcendence.Effective.eff_nat_unpair_s844_oai
