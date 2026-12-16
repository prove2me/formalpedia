-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Effective.can_semi_of_decide_s844
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T18:06:49.619862+00:00
-- url     : https://prove2.me/submissions/7a716cd0-d645-4b44-9d21-61016710b26e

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
import Definitions.hex_7e.hex_c8.Def_OAIQ844VE054
import Theorems.hex_6b.hex_02.Thm_OAI_NumberTheory_Transcendence_Effective_Tactic_viaSemi_s844

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Search
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semidecision and search

* `semi` asks to compute a semidecision (r.e. predicate).
* `enumerate`: task of effectively enumerating a type.
* `can_semi_exists`: existential quantification over an enumerated type.
* `can_search`: find a witness for such an existential.
* `can_or_cases`, `can_decide_semi`: branching or deciding by parallel semidecision.

Manual tactics here (`eff_search`, `eff_search_eq`, `eff_or`,
`eff_true_semi`, `eff_false_semi`, `eff_semi_via`) supplement
those in Tactic.lean and Basic.lean.
-/

section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ### Semidecidable = existential over a decidable predicate -/

open Nat.Partrec (Code)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem can_semi_of_test : Can ((@OAI.NumberTheory.Transcendence.Effective.eInput (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (p : Nat → Prop) ↦ OAI.NumberTheory.Transcendence.Effective.semi (@Exists Nat fun (k : Nat) ↦ p k))) := by
  let test (i k : ℕ) := (feedNat (ueval i 0) k).map (fun n => decide (n = 1))
  have ht : Partrec₂ test :=
    ((partrec_feedNat (partrec_ueval.comp .fst (.const 0)) .snd).map
      (Primrec.eq.decide.to_comp.comp .snd (.const 1)).to₂).to₂
  obtain ⟨c,hc⟩ := exists_ueval (Partrec.rfind ht)
  refine ⟨Part.some (Encodable.encode c), ?_⟩
  intro p arg ha
  rw [callE_some, ueval_encode, show c.eval arg.num = _ from hc arg.num]
  classical
  have e (k : ℕ) : test arg.num k = Part.some (decide (p k)) := by
    dsimp only [test]
    rw [arg.spec]
    have h : Solves (getE (p k)) (feedNat arg.out k) := solves_feedNat (ha k)
    by_cases hp : p k
    · rw [getE_true hp] at h
      rw [show feedNat arg.out k = Part.some 1 from h]
      simp [hp]
    · rw [getE_false hp] at h
      rw [show feedNat arg.out k = Part.some 0 from h]
      simp [hp]
  change (Nat.rfind _).Dom ↔ _
  simp [Nat.rfind_dom, e]


set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem can_semi_of_decide_s844_oai :
    Can ((@OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (OAI.NumberTheory.Transcendence.Effective.semi p))) := by
  exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eInput (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (p : Nat → Prop) ↦ OAI.NumberTheory.Transcendence.Effective.semi (@Exists Nat fun (k : Nat) ↦ p k)) OAI.NumberTheory.Transcendence.Effective.can_semi_of_test) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (@OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (OAI.NumberTheory.Transcendence.Effective.semi p)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eInput (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (p : Nat → Prop) ↦ OAI.NumberTheory.Transcendence.Effective.semi (@Exists Nat fun (k : Nat) ↦ p k)) OAI.NumberTheory.Transcendence.Effective.can_semi_of_test) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (@OAI.NumberTheory.Transcendence.Effective.eAll Prop fun (p : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (OAI.NumberTheory.Transcendence.Effective.semi p)) fun (p : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eInput (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (p : Nat → Prop) ↦ OAI.NumberTheory.Transcendence.Effective.semi (@Exists Nat fun (k : Nat) ↦ p k)) OAI.NumberTheory.Transcendence.Effective.can_semi_of_test) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (OAI.NumberTheory.Transcendence.Effective.semi p) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (h : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p)) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eInput (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (p : Nat → Prop) ↦ OAI.NumberTheory.Transcendence.Effective.semi (@Exists Nat fun (k : Nat) ↦ p k)) OAI.NumberTheory.Transcendence.Effective.can_semi_of_test) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here))) (OAI.NumberTheory.Transcendence.Effective.semi p) (OAI.NumberTheory.Transcendence.Effective.Tactic.viaSemi_s844 (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eInput (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (p : Nat → Prop) ↦ OAI.NumberTheory.Transcendence.Effective.semi (@Exists Nat fun (k : Nat) ↦ p k)) OAI.NumberTheory.Transcendence.Effective.can_semi_of_test) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here))) p (@Exists Nat fun (x : Nat) ↦ p) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.app (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eInput (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (p : Nat → Prop) ↦ OAI.NumberTheory.Transcendence.Effective.semi (@Exists Nat fun (k : Nat) ↦ p k)) OAI.NumberTheory.Transcendence.Effective.can_semi_of_test) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here))) (OAI.NumberTheory.Transcendence.Effective.semi (@Exists Nat fun (x : Nat) ↦ p)) (OAI.NumberTheory.Transcendence.Effective.Tactic.applyEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (@OAI.NumberTheory.Transcendence.Effective.Can.prog (@OAI.NumberTheory.Transcendence.Effective.eInput (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (p : Nat → Prop) ↦ OAI.NumberTheory.Transcendence.Effective.semi (@Exists Nat fun (k : Nat) ↦ p k)) OAI.NumberTheory.Transcendence.Effective.can_semi_of_test) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (k : Nat) ↦ p) (OAI.NumberTheory.Transcendence.Effective.semi (@Exists Nat fun (k : Nat) ↦ p)) (@OAI.NumberTheory.Transcendence.Effective.Can.solves (@OAI.NumberTheory.Transcendence.Effective.eInput (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (p : Nat → Prop) ↦ OAI.NumberTheory.Transcendence.Effective.semi (@Exists Nat fun (k : Nat) ↦ p k)) OAI.NumberTheory.Transcendence.Effective.can_semi_of_test (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) fun (k : Nat) ↦ p) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (k : Nat) ↦ p) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE (Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun Nat (fun (a : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (k : Nat) ↦ p) fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x) (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) fun (token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Nat OAI.NumberTheory.Transcendence.Effective.repNat x)) ↦ OAI.NumberTheory.Transcendence.Effective.Tactic.liftEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1 OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE Prop OAI.NumberTheory.Transcendence.Effective.repProp p) h))))) (@of_eq_true (Iff (@Exists Nat fun (x : Nat) ↦ p) p) (@Eq.trans Prop (Iff (@Exists Nat fun (x : Nat) ↦ p) p) (Iff p p) True (@congrFun' Prop Prop (Iff (@Exists Nat fun (x : Nat) ↦ p)) (Iff p) (@congrArg Prop (Prop → Prop) (@Exists Nat fun (x : Nat) ↦ p) p Iff (@exists_const._simp_1 p Nat (@instNonemptyOfInhabited Nat instInhabitedNat))) p) (iff_self p))))))


/-! ### Logic -/

/-! ### Dovetailing for natural numbers -/


/-! ### Parallel cases -/

/-! ### Effective enumeration -/


/-! ### Composing enumerations -/

end OAI.NumberTheory.Transcendence.Effective
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Effective.can_semi_of_decide_s844_oai := @OAI.NumberTheory.Transcendence.Effective.can_semi_of_decide_s844_oai
