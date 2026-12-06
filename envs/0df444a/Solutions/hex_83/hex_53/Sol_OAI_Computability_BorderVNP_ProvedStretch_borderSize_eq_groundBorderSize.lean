-- Prove2me | solution 1 for OAI.Computability.BorderVNP.ProvedStretch.borderSize_eq_groundBorderSize
-- status  : ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-05T19:38:55.956098+00:00
-- url     : https://prove2.me/submissions/6aadfbfb-e298-4905-a728-139766c03833

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Polynomial.AlgebraMap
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
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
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
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000
section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

private def refScalarLabels {R σ : Type*} {n : ℕ} : Ref R σ n → List R
  | .const c => [c]
  | .var _ | .gate _ => []

private def programScalarLabels {R σ : Type*} : {n : ℕ} → Program R σ n → List R
  | _, .nil => []
  | _, .snoc p _ a b => programScalarLabels p ++ refScalarLabels a ++ refScalarLabels b

def circuitScalarLabels {R σ : Type*} {n : ℕ} (c : Circuit R σ n) : List R :=
  programScalarLabels c.program ++ refScalarLabels c.output

private theorem ref_subst_inl_comp {R S T σ : Type*} {n : ℕ} (r : Ref R σ n) (f : R → S) (g : S → T) :
    (r.subst Sum.inl f).subst Sum.inl g = r.subst Sum.inl (g ∘ f) := by cases r <;> rfl

private theorem program_subst_inl_comp {R S T σ : Type*} {n : ℕ} (p : Program R σ n) (f : R → S) (g : S → T) :
    (p.subst Sum.inl f).subst Sum.inl g = p.subst Sum.inl (g ∘ f) := by
  induction p with
  | nil => rfl
  | snoc p op a b ih => simp only [Program.subst, ih, ref_subst_inl_comp]

theorem Circuit.mapConstants_comp' {R S T σ : Type*} {n : ℕ} (c : Circuit R σ n) (f : R → S) (g : S → T) :
    (c.mapConstants f).mapConstants g = c.mapConstants (g ∘ f) := by
  simp only [Circuit.mapConstants, Circuit.subst, ref_subst_inl_comp, program_subst_inl_comp]

private theorem ref_subst_inl_self {R σ : Type*} {n : ℕ} (r : Ref R σ n) (f : R → R)
    (hf : ∀ x ∈ refScalarLabels r, f x = x) : r.subst Sum.inl f = r := by
  cases r with
  | const x => simp [Ref.subst, hf x (by simp [refScalarLabels])]
  | var | gate => rfl

private theorem program_subst_inl_self {R σ : Type*} {n : ℕ} (p : Program R σ n) (f : R → R)
    (hf : ∀ x ∈ programScalarLabels p, f x = x) : p.subst Sum.inl f = p := by
  induction p with
  | nil => rfl
  | snoc p op a b ih =>
    rw [Program.subst, ih (fun x hx => hf x (by simp [programScalarLabels, hx])),
      ref_subst_inl_self a f (fun x hx => hf x (by simp [programScalarLabels, hx])),
      ref_subst_inl_self b f (fun x hx => hf x (by simp [programScalarLabels, hx]))]

theorem Circuit.mapConstants_self' {R σ : Type*} {n : ℕ} (c : Circuit R σ n) (f : R → R)
    (hf : ∀ x ∈ circuitScalarLabels c, f x = x) : c.mapConstants f = c := by
  simp only [Circuit.mapConstants, Circuit.subst,
    program_subst_inl_self c.program f (fun x hx => hf x (by simp [circuitScalarLabels, hx])),
    ref_subst_inl_self c.output f (fun x hx => hf x (by simp [circuitScalarLabels, hx]))]

end VPVNP
end Computability
end OAI

namespace OAI
namespace Computability
namespace BorderVNP

namespace ProvedStretch

open MvPolynomial

theorem coeffVector_map' {σ K E : Type*} [CommSemiring K] [CommSemiring E] (d : ℕ)
    (h : K →+* E) (p : MvPolynomial σ K) :
    coeffVector d (map h p) = h ∘ coeffVector d p := by
  funext i
  exact coeff_map h _ _

private theorem eval_coefficientFunctional' {ι K E : Type*} [Field K] [Field E] [Algebra K E]
    (f : E →ₗ[K] K) (p : MvPolynomial ι E) (y : ι → K) :
    eval y (∑ d ∈ p.support, monomial d (f (p.coeff d))) =
      f (eval (algebraMap K E ∘ y) p) := by
  classical
  rw [eval_eq (algebraMap K E ∘ y) p]
  simp only [map_sum, eval_monomial, Finsupp.prod, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro d _
  let a := ∏ i ∈ d.support, y i ^ d i
  have ha : algebraMap K E a = ∏ i ∈ d.support, (algebraMap K E (y i)) ^ d i := by
    simp [a]
  rw [← ha, mul_comm (p.coeff d), ← Algebra.smul_def, f.map_smul, smul_eq_mul, mul_comm]

theorem map_mem_imageClosure' {ι K E : Type*} [Field K] [Field E] [Algebra K E]
    {S : Set (ι → K)} {T : Set (ι → E)} {x : ι → K}
    (hST : ∀ y ∈ S, algebraMap K E ∘ y ∈ T) (hx : x ∈ imageClosure S) :
    algebraMap K E ∘ x ∈ imageClosure T := by
  intro p hp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  rw [← eval_coefficientFunctional']
  apply hx
  intro y hy
  rw [eval_coefficientFunctional', hp _ (hST y hy), map_zero]

private theorem specialization' {k e a σ : Type*} [Field k] [Field a] {d m : ℕ}
    (g : VPVNP.Circuit (MvPolynomial e k) σ m) (t : MvPolynomial (DegreeMonomial σ d) k)
    (f : MvPolynomial e k →+* a) :
    eval₂ (f.comp C) (coeffVector d (g.mapConstants f).polynomial) t =
      f (eval₂ C (fun j : DegreeMonomial σ d => g.polynomial.coeff j.val) t) := by
  rw [hom_eval₂, VPVNP.Circuit.map_polynomial]
  congr 1

theorem circuitImage_equation_baseChange' {K E σ : Type*} [Field K] [Field E] [Algebra K E]
    [Infinite K] {d s : ℕ}
    (t : MvPolynomial (DegreeMonomial σ d) K)
    (ht : ∀ x ∈ circuitImage K σ d s, eval x t = 0) :
    ∀ x ∈ circuitImage E σ d s, eval x (map (algebraMap K E) t) = 0 := by
  rintro _ ⟨m, hm, c, rfl⟩
  let g := c.mapConstants (X : E → MvPolynomial E K)
  let u := eval₂ C (fun j : DegreeMonomial σ d => g.polynomial.coeff j.val) t
  have hu : u = 0 := by
    apply MvPolynomial.funext
    intro a
    rw [map_zero, ← specialization' g t (eval a)]
    have ha : (eval a).comp C = RingHom.id K := by ext x; simp
    simpa only [ha, eval₂_id] using ht _ ⟨m, hm, g.mapConstants (eval a), rfl⟩
  let f := (aeval (id : E → E) : MvPolynomial E K →ₐ[K] E).toRingHom
  have hc : g.mapConstants f = c := by
    rw [VPVNP.Circuit.mapConstants_comp']
    apply VPVNP.Circuit.mapConstants_self'
    intro x _
    simp [f]
  have hf : f.comp C = algebraMap K E := by ext a; simp [f]
  rw [eval_map, ← hf, ← hc, specialization']
  change f u = 0
  rw [hu, map_zero]

theorem geometricApprox_of_baseChange' {K E σ : Type*} [Field K] [Field E] [Algebra K E]
    [Infinite K] {d s : ℕ} {p : MvPolynomial σ K}
    (h : geometricApprox d s (map (algebraMap K E) p)) : geometricApprox d s p := by
  intro t ht
  have he := h (map (algebraMap K E) t) (circuitImage_equation_baseChange' t ht)
  rw [coeffVector_map', ← map_eval] at he
  exact (algebraMap K E).injective (he.trans (map_zero _).symm)

theorem geometricApprox_map_iff' {K E σ : Type*} [Field K] [Field E] [Algebra K E]
    [Infinite K] (d s : ℕ) (p : MvPolynomial σ K) :
    geometricApprox d s (map (algebraMap K E) p) ↔ geometricApprox d s p := by
  refine ⟨geometricApprox_of_baseChange', fun h => ?_⟩
  unfold geometricApprox
  rw [coeffVector_map']
  apply map_mem_imageClosure' _ h
  rintro _ ⟨m, hm, c, rfl⟩
  exact ⟨m, hm, c.mapConstants (algebraMap K E), by rw [c.map_polynomial, coeffVector_map']⟩

theorem borderSize_le_iff' {σ F : Type*} [Field F] {d s : ℕ} {p : MvPolynomial σ F} :
    borderSize d p ≤ s ↔ BorderApprox d s p := by
  classical
  rw [borderSize, Nat.find_le_iff]
  exact ⟨fun ⟨_, hm, h⟩ => geometricApprox_mono h hm, fun h => ⟨s, le_rfl, h⟩⟩

end ProvedStretch

end BorderVNP
end Computability
end OAI

open OAI.Computability.BorderVNP OAI.Computability.BorderVNP.ProvedStretch MvPolynomial

theorem solution (K : Type) [Field K] (n : ℕ) :
    borderSize n (map (Int.castRingHom (AlgebraicClosure K)) (Pstar n)) =
      groundBorderSize n (map (Int.castRingHom (AlgebraicClosure K)) (Pstar n)) := by
  classical
  let F := AlgebraicClosure K
  let p : MvPolynomial (Fin n × Bool) F := map (Int.castRingHom F) (Pstar n)
  have hiff : ∀ s, BorderApprox n s p ↔ geometricApprox n s p := by
    intro s
    unfold BorderApprox
    exact geometricApprox_map_iff' (K := F) (E := AlgebraicClosure F) n s p
  have hb : BorderApprox n (groundBorderSize n p) p := by
    rw [hiff]
    exact Nat.find_spec (show ∃ s, geometricApprox n s p from ⟨_, geometricApprox_circuitSize n p⟩)
  have hg : geometricApprox n (borderSize n p) p := by
    rw [← hiff]
    exact Nat.find_spec (show ∃ s, BorderApprox n s p from ⟨_, borderApprox_circuitSize n p⟩)
  exact le_antisymm (borderSize_le_iff'.mpr hb)
    (Nat.find_min' (show ∃ s, geometricApprox n s p from ⟨_, geometricApprox_circuitSize n p⟩) hg)
