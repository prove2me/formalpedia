-- Prove2me | solution 1 for OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_allSeams
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T18:34:18.860472+00:00
-- url     : https://prove2.me/submissions/353b90de-dfb6-401c-af5a-fae9b846eea0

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
import Definitions.hex_6e.hex_05.Def_OAICharVarSeams008
import Definitions.hex_7b.hex_f1.Def_OAIQ529CVS012
import Definitions.hex_d2.hex_6e.Def_OAIQ529CVS017
import Definitions.hex_2c.hex_a4.Def_OAIQ529CVS018
import Theorems.hex_69.hex_18.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_lastShortChild_coordinates
import Theorems.hex_27.hex_62.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_lastShortNew_frameCoordinates
import Theorems.hex_bb.hex_12.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_lastShortOld_frameCoordinates
import Theorems.hex_ea.hex_f9.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_lastShortParent_coordinates
import Theorems.hex_c7.hex_94.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_lastShort_grade
import Theorems.hex_79.hex_d2.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_lastShort_leftWordCoordinates
import Theorems.hex_50.hex_1c.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_lastShort_rightWordCoordinates
import Theorems.hex_6e.hex_c4.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_markedCut_firstSeam
import Theorems.hex_b5.hex_b8.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_markedCut_inheritedSeams
import Theorems.hex_0e.hex_30.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_markedCut_lastMirrorSeam
import Theorems.hex_86.hex_ec.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_markedCut_mirrorInternalSeams
import Theorems.hex_df.hex_c7.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_markedCut_negativeSeams
import Theorems.hex_60.hex_f1.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_markedCut_originalInternalSeams
import Theorems.hex_e7.hex_57.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_markedCut_positiveSeams
import Theorems.hex_37.hex_a1.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_markedLastShortFlag_of_word_coordinates

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_PositiveCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades HomTransport

variable {F S V K R : Type} {arity : S → ℕ} [Field K] [CommRing R]
    (D : Diagram F S V arity) (q : S) [Finite V]
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) K)ˣ)
    (J : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))) K)ˣ)
    (w : IdentifiedBand (D.childDim q) (D.namedSeamFrame q (g (.frame q false)))
      (((D.namedSeamFrame q (g (.frame q false))).trans (D.namedParentLinear q g)).trans
        (MatrixIso.unit J).linearEquiv.symm))
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))))
    (hproper : D.Proper) (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩))
    (φ : R →+* K)
    (Y : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))) K)ˣ)
    (handle : (D.refinedMarkedDiagram q w.shape rfl w.rowRanks w.colRanks hproper hmax).HandleValues (R:=K))

lemma markedLastShort_seamHolds :
    D.MarkedLastShortFlag q g J w T hproper hmax φ Y := by
  have hl := D.lastShort_leftWordCoordinates q g J w T hproper hmax φ Y
    (D.lastShortNew_frameCoordinates q g J w T hproper hmax Y)
    (D.lastShortParent_coordinates q g J w T hproper hmax φ Y)
  have hr := D.lastShort_rightWordCoordinates q g J w T hproper hmax φ Y
    (D.lastShortOld_frameCoordinates q g J w T hproper hmax Y)
    (D.lastShortChild_coordinates q g J w T hproper hmax φ Y)
  exact D.markedLastShortFlag_of_word_coordinates q g J w T hproper hmax φ Y
    (D.lastShort_grade q g J w hproper hmax) hl hr

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Seams_AllSeams
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Framed flags at every seam of a marked cut

The first, last, reflected, internal, and inherited seams satisfy their
framed flag equations.
-/

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
open scoped Classical
open VertexTable
variable {F S V : Type} {arity : S → ℕ} (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))

lemma allSeams_of_families (P : (wiring A q B).Seam → Prop)
    (hold : ∀ t,P (oldPort A q B t true))
    (horig : ∀ j,P (originalPort A q B j true))
    (hmirror : ∀ j,P (mirrorOutput A q B j))
    (hbranch : ∀ a,P (branchPlus A q B a))
    (hbranchNeg : ∀ a,P (branchNegPlus A q B a)) :
    ∀ s,P s := by
  intro s
  obtain ⟨z,rfl⟩ := (graftPlus A B.doublePatch).surjective s
  rcases z with t | (((j | j) | (a | a)) | b)
  · exact hold t
  · exact horig j.succ
  · exact hmirror j.castSucc
  · exact hbranch a
  · exact hbranchNeg a
  · cases b with
    | false => exact horig 0
    | true => exact hmirror (Fin.last B.length)


/-- The eight seam families exhaust the marked band graft. -/
lemma allSeams_of_eightFamilies (P : (wiring A q B).Seam → Prop)
    (hselected : P (oldPort A q B q true))
    (hinherited : ∀ s,s≠q → P (oldPort A q B s true))
    (hfirst : P (originalPort A q B 0 true))
    (horiginal : ∀ j : Fin B.length,P (originalPort A q B j.succ true))
    (hlastMirror : P (mirrorOutput A q B (Fin.last B.length)))
    (hmirror : ∀ j : Fin B.length,P (mirrorOutput A q B j.castSucc))
    (hpositive : ∀ a,P (branchPlus A q B a))
    (hnegative : ∀ a,P (branchNegPlus A q B a)) : ∀ s,P s := by
  have hold : ∀ s,P (oldPort A q B s true) := by
    intro s
    by_cases hs : s=q
    · subst s
      exact hselected
    · exact hinherited s hs
  have horig : ∀ j,P (originalPort A q B j true) :=
    fun j => Fin.cases hfirst horiginal j
  have hreflected : ∀ j,P (mirrorOutput A q B j) :=
    fun j => Fin.lastCases hlastMirror hmirror j
  exact allSeams_of_families A q B P hold horig hreflected hpositive hnegative


/-- A parameterized family of flags satisfies every seam equation if it satisfies each seam family. -/
lemma allSeams_of_eightFamilies_forall {H : Type} {Q : Prop}
    (P : H → (wiring A q B).Seam → Prop)
    (hselected : ∀ h,Q → P h (oldPort A q B q true))
    (hinherited : ∀ h,Q → ∀ s,s≠q → P h (oldPort A q B s true))
    (hfirst : ∀ h,P h (originalPort A q B 0 true))
    (horiginal : ∀ h (j : Fin B.length),P h (originalPort A q B j.succ true))
    (hlastMirror : ∀ h,P h (mirrorOutput A q B (Fin.last B.length)))
    (hmirror : ∀ h (j : Fin B.length),P h (mirrorOutput A q B j.castSucc))
    (hpositive : ∀ h a,P h (branchPlus A q B a))
    (hnegative : ∀ h a,P h (branchNegPlus A q B a)) : ∀ h,Q → ∀ s,P h s := by
  intro h hQ
  exact allSeams_of_eightFamilies A q B (P h) (hselected h hQ) (hinherited h hQ)
    (hfirst h) (horiginal h) (hlastMirror h) (hmirror h) (hpositive h) (hnegative h)

end IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades HomTransport
variable {F S V K R : Type} {arity : S → ℕ} [Field K] [CommRing R]
    (D : Diagram F S V arity) (q : S) [Finite V]
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) K)ˣ)
    (J : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))) K)ˣ)
    (w : IdentifiedBand (D.childDim q) (D.namedSeamFrame q (g (.frame q false)))
      (((D.namedSeamFrame q (g (.frame q false))).trans (D.namedParentLinear q g)).trans
        (MatrixIso.unit J).linearEquiv.symm))
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))))
    (hproper : D.Proper) (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩))
    (φ : R →+* K)
local notation "B" => D.ports.refinedBandForSeam q w.shape
local notation "A" => D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)
local notation "Y" => markedCutInnerTransport (D := D) (q := q) (g := g) (J := J) (T := T)

lemma markedCut_selectedSeam : D.MarkedCutSelectedSeam q g J w T hproper hmax φ := by
  intro handle hold
  have out := D.markedLastShort_seamHolds q g J w T hproper hmax φ (Y) handle (hold q)
  exact out

lemma markedCut_allSeams_oai : D.MarkedCutSeamEquations q g J w T hproper hmax φ := by
  have out := BandGraft.allSeams_of_eightFamilies_forall (A) q (B)
    (D.MarkedCutSeamFlag q g J w T hproper hmax φ)
    (D.markedCut_selectedSeam q g J w T hproper hmax φ)
    (D.markedCut_inheritedSeams q g J w T hproper hmax φ)
    (D.markedCut_firstSeam q g J w T hproper hmax φ)
    (D.markedCut_originalInternalSeams q g J w T hproper hmax φ)
    (D.markedCut_lastMirrorSeam q g J w T hproper hmax φ)
    (D.markedCut_mirrorInternalSeams q g J w T hproper hmax φ)
    (D.markedCut_positiveSeams q g J w T hproper hmax φ)
    (D.markedCut_negativeSeams q g J w T hproper hmax φ)
  exact out
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

theorem solution : type_of% @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_allSeams_oai := @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_allSeams_oai
