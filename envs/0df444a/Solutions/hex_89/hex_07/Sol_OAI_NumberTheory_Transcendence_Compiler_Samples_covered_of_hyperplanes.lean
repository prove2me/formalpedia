-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Compiler.Samples.covered_of_hyperplanes
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:36:57.713471+00:00
-- url     : https://prove2.me/submissions/262d64f4-69e0-4bf0-9ec9-20af293635df

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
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
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Sym.Card
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_6d.hex_b3.Def_OAIQ840LP000

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Samples
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resolving samples and plane covers

Interpolation criteria and stability rules. Also estimates for the
multivariate Lagrange basis, and affine-plane covering criteria.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open MvPolynomial
open Fintype (card)
open Real (exp)
open scoped Matrix

namespace Compiler.Samples
open Grid

variable {A B S T : Type}

/-! ## Covers -/

private theorem submodule_param [Fintype B] (V : Submodule ℂ (B → ℂ)) (d : ℕ)
    (h : Module.finrank ℂ V ≤ d) :
    ∃ M : Matrix B (Fin d) ℂ, ∀ x ∈ V, ∃ y, M *ᵥ y = x := by
  let e := (Module.finBasis ℂ V).equivFun
  let p : (Fin d → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
    LinearMap.pi fun i => LinearMap.proj (Fin.castLE h i)
  refine ⟨LinearMap.toMatrix' (V.subtype.comp (e.symm.toLinearMap.comp p)), ?_⟩
  intro x hx
  let y := Function.extend (Fin.castLE h) (e ⟨x,hx⟩) (fun _ => 0)
  refine ⟨y, ?_⟩
  have py : p y = e ⟨x,hx⟩ := funext fun i =>
    (Fin.castLE_injective h).extend_apply (e ⟨x,hx⟩) (fun _ => 0) i
  rw [LinearMap.toMatrix'_mulVec]
  change (e.symm (p y) : B → ℂ) = x
  rw [py, e.symm_apply_apply]

variable {G : Type} {W : S → B → ℂ} {d : ℕ} {g : ℝ}

/-- Cover by translates of low-dimensional submodules. -/
theorem covered_of_submodules [Fintype B] [Fintype G]
    (V : G → Submodule ℂ (B → ℂ)) (c : G → B → ℂ)
    (h : ∀ j, Module.finrank ℂ (V j) ≤ d) (count : (card G : ℝ) ≤ g)
    (cover : ∀ i, ∃ j, W i - c j ∈ V j) :
    Covered d g W := by
  choose M hM using (fun j => submodule_param (V j) d (h j))
  refine ⟨G, inferInstance, count, M, c, fun i => ?_⟩
  obtain ⟨j, hj⟩ := cover i
  obtain ⟨y, hy⟩ := hM j _ hj
  exact ⟨j, y, (sub_eq_iff_eq_add.mp hy.symm)⟩

theorem covered_of_hyperplanes_oai [Fintype B]
    (f : B → ℂ) (hf : f ≠ 0) (vals : Finset ℂ) (count : (vals.card : ℝ) ≤ g)
    (cover : ∀ i, f ⬝ᵥ W i ∈ vals) :
    Covered (card B - 1) g W := by
  classical
  let L := dotProductBilin ℂ ℂ f
  have surj : Function.Surjective L := by
    intro x
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
    refine ⟨Pi.single i (x / f i), ?_⟩
    change f ⬝ᵥ _ = x
    rw [dotProduct_single, mul_div_cancel₀]
    exact hi
  choose c hc using surj
  refine covered_of_submodules (fun _ : vals => L.ker) (fun x => c x) (fun _ => ?_)
    (by simpa using count) (fun i => ⟨⟨L (W i), cover i⟩, ?_⟩)
  · have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective L from fun x => ⟨c x, hc x⟩), finrank_top, Module.finrank_self,
      Module.finrank_pi] at h
    omega
  · change L (W i - c (L (W i))) = 0
    rw [map_sub, hc, sub_self]

end Compiler.Samples
end OAI.NumberTheory.Transcendence
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Compiler.Samples.covered_of_hyperplanes_oai := @OAI.NumberTheory.Transcendence.Compiler.Samples.covered_of_hyperplanes_oai
