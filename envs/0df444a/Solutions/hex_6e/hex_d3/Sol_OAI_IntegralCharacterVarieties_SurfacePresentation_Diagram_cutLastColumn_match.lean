-- Prove2me | solution 1 for OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastColumn_match
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T18:29:42.544587+00:00
-- url     : https://prove2.me/submissions/1aeddf7a-152a-40b0-aa24-9a9beeea39f2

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
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.List
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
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
import Mathlib.Order.ModularLattice
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_09.hex_a4.Def_OAICharVarSeams000
import Definitions.hex_e0.hex_5d.Def_OAIQ529CVS019
import Definitions.hex_a6.hex_94.Def_OAIQ529CVS016
import Theorems.hex_08.hex_0b.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_lastChildMatch
import Theorems.hex_78.hex_30.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_sigmaFinCongr_symm_val
import Theorems.hex_e3.hex_93.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_sigmaFinRefl_symm_val

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_ShortCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades
lemma sigmaFin_ext_val {I : Type} {n : I → ℕ}
    (a b : (i : I) × Fin (n i)) (h : a.1=b.1) (hv : a.2.val=b.2.val) : a=b := by
  apply Sigma.ext h
  exact (Fin.heq_ext_iff (congrArg n h)).mpr hv
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades
variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h)
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
local notation "oo" => D.ports.attach.symm (q,true)
local notation "h0" => congrArg Prod.fst (D.ports.attach.apply_symm_apply (q,true))
local notation "pp" => Kind.output (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length))

lemma cutLastColumn_match_oai : D.LastCutColumnsCompatible q w := by
  change (D.cutLastOldActualColumns q w).trans
    ((C).portColumnMatch ⟨.inl (oo).1,(oo).2⟩
      ⟨.inr (.inl (Fin.last w.shape.atomicBand.length)),(pp)⟩
      (D.lastAdjacentSame q w))=D.cutLastNewActualColumns q w
  apply Equiv.ext
  intro i
  have hc : (((D.cutLastOldActualColumns q w).trans
      ((C).portColumnMatch ⟨.inl (oo).1,(oo).2⟩ ⟨.inr (.inl (Fin.last w.shape.atomicBand.length)),(pp)⟩
        (D.lastAdjacentSame q w))) i).1=(D.cutLastNewActualColumns q w i).1 := by
    change (C).portChildMatch _ _ (D.lastAdjacentSame q w) _=_
    have hm := Equiv.congr_fun (D.lastChildMatch q w)
      ((D.cutLastOldActualColumns q w i).1)
    apply hm.trans
    change w.lastChild.symm ((finCongr (congrArg arity (h0)))
      ((D.ports.childEquiv (oo)) ((D.ports.childEquiv (oo)).symm
        ((finCongr (congrArg arity (h0))).symm i.1))))=w.lastChild.symm i.1
    exact congrArg w.lastChild.symm
      ((congrArg (finCongr (congrArg arity (h0)))
        ((D.ports.childEquiv (oo)).apply_symm_apply
          ((finCongr (congrArg arity (h0))).symm i.1))).trans
        ((finCongr (congrArg arity (h0))).apply_symm_apply i.1))
  apply sigmaFin_ext_val _ _ hc
  change ((D.cutLastOldColumns q) i).2.val=(w.lastColumns.symm i).2.val
  have h1 : ((D.namedColumnsMatch (h0)).symm i).2.val=i.2.val := by
    exact sigmaFinCongr_symm_val (m := D.childDim q)
      (finCongr (congrArg arity (h0)))
      (fun j=>congrArg (fun a=>D.rank (D.ports.facet a)) (side_child_congr (h0) j)) i
  have h2 : (D.portNamedColumns (oo) ((D.namedColumnsMatch (h0)).symm i)).2.val=
      ((D.namedColumnsMatch (h0)).symm i).2.val := by
    exact sigmaFinRefl_symm_val (m := D.childDim (D.ports.attach (oo)).1)
      (D.ports.childEquiv (oo)) _
  have h3 : (w.lastColumns.symm i).2.val=i.2.val := by
    exact sigmaFinCongr_symm_val (m := D.childDim q) w.lastChild w.lastChild_rank i
  exact h2.trans (h1.trans h3.symm)
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

theorem solution : type_of% @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastColumn_match_oai := @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastColumn_match_oai
