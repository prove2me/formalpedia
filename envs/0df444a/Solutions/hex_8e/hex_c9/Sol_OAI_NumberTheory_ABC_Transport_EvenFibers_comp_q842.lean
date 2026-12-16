-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Transport.EvenFibers.comp_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:24:01.934352+00:00
-- url     : https://prove2.me/submissions/52bda311-fd2f-4025-a232-06312bc4e2c4

import Mathlib.Algebra.Field.ZMod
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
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
import Definitions.hex_7b.hex_fd.Def_OAIQ842AE000

section
-- module Solutions.OAIQ842AE.ABC_Transport_EvenFibers
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Maps with equal-sized fibers

Utilities for repeating finite lists and changing their indexing. In particular, two
maps from one finite set to another, both having equal-sized fibers, agree after a
permutation.
-/

section

namespace OAI.NumberTheory.ABC.Transport

open Fintype

namespace EvenFibers

variable {ι κ τ : Type}

/-- A domain identified with a product, compatibility on the first coordinate. -/
theorem of_prod {f : κ → ι} (e : κ ≃ ι × τ) (hef : ∀ j, (e j).1 = f j) :
    EvenFibers f := by
  have h (i : ι) : Nat.card {j // f j = i} = Nat.card τ := by
    let e' : {j // f j = i} ≃ {x : ι × τ // x.1 = i} :=
      e.subtypeEquiv (by intro j; simp only [hef])
    exact Nat.card_congr <| e'.trans <|
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun a => a = i)).trans <|
        Equiv.uniqueProd _ _
  exact fun a b => (h a).trans (h b).symm

variable [Fintype ι] [Fintype κ] {f : κ → ι}

theorem card_mul (hf : EvenFibers f) (i : ι) :
    card ι * Nat.card {j // f j = i} = card κ := by
  classical
  rw [← card_congr (Equiv.sigmaFiberEquiv f), card_sigma]
  have h (a : ι) : card {j // f j = a} = Nat.card {j // f j = i} := by
    rw [← Nat.card_eq_fintype_card]
    exact hf a i
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem card_fiber (hf : EvenFibers f) (i : ι) :
    Nat.card {j // f j = i} = card κ / card ι := by
  have : Nonempty ι := ⟨i⟩
  exact Nat.eq_div_of_mul_eq_right card_ne_zero (hf.card_mul i)

/-- Assign coordinates in each fiber. -/
theorem exists_prod (hf : EvenFibers f) :
    ∃ e : κ ≃ ι × Fin (card κ / card ι), ∀ j, (e j).1 = f j := by
  classical
  let e (i : ι) : {j // f j = i} ≃ Fin (card κ / card ι) :=
    equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hf.card_fiber])
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans (.sigmaEquivProdOfEquiv e), fun _ => rfl⟩

theorem comp_q842_oai [Fintype τ] {g : τ → κ} (hf : EvenFibers f) (hg : EvenFibers g) :
    EvenFibers (f ∘ g) := by
  obtain ⟨e, he⟩ := hf.exists_prod
  obtain ⟨d, hd⟩ := hg.exists_prod
  apply of_prod (d.trans ((e.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))
  intro t
  change (e (d t).1).1 = f (g t)
  rw [he, hd]

end EvenFibers

end OAI.NumberTheory.ABC.Transport
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Transport.EvenFibers.comp_q842_oai := @OAI.NumberTheory.ABC.Transport.EvenFibers.comp_q842_oai
