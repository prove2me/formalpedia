-- Prove2me | solution 1 for OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirst_localFrameFlag
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T18:53:07.484377+00:00
-- url     : https://prove2.me/submissions/d21e2191-7739-4dca-b7a4-7db947013c46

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
import Definitions.hex_b5.hex_e7.Def_OAICharVarSeams007
import Definitions.hex_0b.hex_89.Def_OAIQ529CVS013
import Theorems.hex_c5.hex_68.Thm_OAI_IntegralCharacterVarieties_MatrixIso_sameFramedFlag_of_matching_coordinates
import Theorems.hex_35.hex_81.Thm_OAI_IntegralCharacterVarieties_NamedBandGrades_IdentifiedBand_firstFrame_holds
import Theorems.hex_87.hex_1c.Thm_OAI_IntegralCharacterVarieties_SameFramedFlag_symm
import Theorems.hex_d2.hex_f9.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_cutFirstColumn_match
import Theorems.hex_4b.hex_b6.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_cutFirstRow_match
import Theorems.hex_1c.hex_1d.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_cutFirst_grade
import Theorems.hex_59.hex_bb.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_cutFirst_new_frameCoordinates
import Theorems.hex_07.hex_9a.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_cutFirst_old_frameCoordinates

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Seams_FirstShortSeam
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# The first short seam

Port coordinates transport the old negative framed flag to the first short
seam of a marked cut.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades

variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) K)ˣ)
    {h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) (D.namedSeamFrame q (g (.frame q false))) h)
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))))
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
local notation "FF" => D.namedCutPortFrames q w (D.portFrame g) T
local notation "oo" => D.ports.attach.symm (q,false)
local notation "pp" => Kind.input (w.shape.atomicBand.kind 0)
lemma cutFirst_localFrameFlag_oai : D.FirstLocalFrameFlag q g w T := by
  change
    SameFramedFlag (fun i => (C).seamGrade ((C).ports.attach ⟨.inl (oo).1,(oo).2⟩).1
      ((C).portColumnIndex ⟨.inl (oo).1,(oo).2⟩ i))
      ((FF) ⟨.inl (oo).1,(oo).2⟩).linearEquiv
      (((FF) ⟨.inr (.inl 0),(pp)⟩).reindex
        ((C).portColumnMatch ⟨.inl (oo).1,(oo).2⟩ ⟨.inr (.inl 0),(pp)⟩ (D.firstAdjacentSame q w))
        ((C).portParentMatch ⟨.inl (oo).1,(oo).2⟩ ⟨.inr (.inl 0),(pp)⟩ (D.firstAdjacentSame q w))).linearEquiv
  exact MatrixIso.sameFramedFlag_of_matching_coordinates _
    ((FF) ⟨.inl (oo).1,(oo).2⟩) ((FF) ⟨.inr (.inl 0),(pp)⟩)
    ((C).portColumnMatch ⟨.inl (oo).1,(oo).2⟩ ⟨.inr (.inl 0),(pp)⟩ (D.firstAdjacentSame q w))
    ((C).portParentMatch ⟨.inl (oo).1,(oo).2⟩ ⟨.inr (.inl 0),(pp)⟩ (D.firstAdjacentSame q w))
    (D.cutFirstOldActualColumns q w) (D.cutFirstOldActualRows q w)
    (D.cutFirstNewActualColumns q w) (D.cutFirstNewActualRows q w)
    (D.cutFirstColumn_match q w) (D.cutFirstRow_match q w)
    (fun i : (i : Fin (arity q)) × Fin (D.childDim q i) => i.1.val)
    (D.namedSeamFrame q (g (.frame q false))) w.firstFrame
    (D.cutFirst_grade q g w) (D.cutFirst_old_frameCoordinates q g w T)
    (D.cutFirst_new_frameCoordinates q g w T) w.firstFrame_holds.symm
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

theorem solution : type_of% @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirst_localFrameFlag_oai := @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirst_localFrameFlag_oai
