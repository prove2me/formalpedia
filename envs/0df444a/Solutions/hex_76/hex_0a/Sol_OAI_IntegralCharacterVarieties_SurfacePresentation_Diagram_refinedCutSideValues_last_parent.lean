-- Prove2me | solution 1 for OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.refinedCutSideValues_last_parent
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T18:53:03.213424+00:00
-- url     : https://prove2.me/submissions/c7271b04-cc34-4ece-83dd-e073465a4b46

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
import Definitions.hex_73.hex_b1.Def_OAICharVarSeams002
import Definitions.hex_9a.hex_9b.Def_OAIQ529CVS009

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Cutting_GraftValues
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Transport values on the old and inserted sides of an inverse-band graft.

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical Matrix
open VertexTable
variable {F S V W I R : Type} {arity : S → ℕ} [CommRing R]
    (A : PortAssembly F S V arity) {kind : W → Kind}
    (P : PortPatch kind I Bool Bool) (d : (w : W) → Decoration (kind w) F)
    (q : S) (hi : P.SignatureMatch d)
    (hp : ∀ b,portSignature d (P.plus (.inr b)).val=A.seamSignature q)
    (hm : ∀ b,portSignature d (P.minus (.inr b)).val=A.seamSignature q)
local notation "C" => graftAssembly A P d q hi hp hm
local notation "E" => graftSideEquiv A P d q hi hp hm
local notation "a" => graftLabelArity A P d q hi hp hm
variable (rank : F → ℕ)

lemma graftSideValues_coord (old : (s : Side S arity) → FacetUnit (R:=R) rank (A.facet s))
    (short : Bool → (i : Option (Fin (arity q))) → FacetUnit (R:=R) rank (A.facet ⟨q,i⟩))
    (z : S ⊕ (I ⊕ Bool)) (i : Option (Fin (a z))) :
    graftSideValues A P d q hi hp hm rank old short (E ⟨z,i⟩)=
      graftLabelValues A P d q hi hp hm rank old short z i := by
  exact Equiv.piCongrLeft_apply_apply (fun s => FacetUnit (R:=R) rank ((C).facet s))
    (E) (fun v => graftLabelValues A P d q hi hp hm rank old short v.1 v.2) ⟨z,i⟩

end IntegralCharacterVarieties.OccurrenceIncidence
end

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical Matrix
open VertexTable SurfacePresentation.Diagram
variable {F S V W I R : Type} {arity : S → ℕ} [CommRing R]
    (A : PortAssembly F S V arity) {kind : W → Kind}
    (P : PortPatch kind I Bool Bool) (d : (w : W) → Decoration (kind w) F)
    (q : S) (hi : P.SignatureMatch d)
    (hp : ∀ b,portSignature d (P.plus (.inr b)).val=A.seamSignature q)
    (hm : ∀ b,portSignature d (P.minus (.inr b)).val=A.seamSignature q)
local notation "E" => graftSideEquiv A P d q hi hp hm
variable (rank : F → ℕ)
    (old : (s : Side S arity) → FacetUnit (R:=R) rank (A.facet s))
    (short : Bool → (i : Option (Fin (arity q))) → FacetUnit (R:=R) rank (A.facet ⟨q,i⟩))

lemma rebaseUnit_cast_facet {f g : F} (h : f=g) (u : FacetUnit (R:=R) rank g)
    (ht : FacetUnit (R:=R) rank g=FacetUnit (R:=R) rank f) :
    rebaseUnit (congrArg rank h) (cast ht u)=u := by
  subst g
  rfl

lemma graftSideValues_old (s : S) (i : Option (Fin (arity s))) :
    rebaseUnit (congrArg rank (graft_old_color A P d q hi hp hm s i))
      (graftSideValues A P d q hi hp hm rank old short
        (E ⟨.inl s,i.map (finCongr (graftLabelArity_old A P d q hi hp hm s).symm)⟩))=old ⟨s,i⟩ := by
  rw [graftSideValues_coord]
  unfold graftLabelValues
  dsimp only
  have hj : (i.map (finCongr (graftLabelArity_old A P d q hi hp hm s).symm)).map
      (finCongr (graftLabelArity_old A P d q hi hp hm s))=i := by
    cases i with
    | none => rfl
    | some _ => rfl
  generalize_proofs h₁ h₂
  have aux {c e : Option (Fin (arity s))} (hce : c=e)
      {u : F} (hu : u=A.facet ⟨s,e⟩)
      (ht : FacetUnit (R:=R) rank (A.facet ⟨s,c⟩)=FacetUnit (R:=R) rank u) :
      rebaseUnit (congrArg rank hu) (cast ht (old ⟨s,c⟩))=old ⟨s,e⟩ := by
    subst e
    exact rebaseUnit_cast_facet rank hu _ ht
  exact aux hj (graft_old_color A P d q hi hp hm s i) _

end IntegralCharacterVarieties.OccurrenceIncidence
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_Mirror
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable TwoFlagBand NamedBandGrades
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity) (q : S)
    {r : ℕ} (d : RankShape (arity q) (arity q) r)
    (hp : D.rank (D.ports.facet ⟨q,none⟩)=r)
    (hc : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.row i))
    (hc' : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.col i))

lemma cutOldSideValues_selected (old : D.SideValues (R:=R)) (J : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩))) (Fin (D.rank (D.ports.facet ⟨q,none⟩))) R)ˣ) :
    D.cutOldSideValues q old J ⟨q,none⟩=J := by simp only [cutOldSideValues,dite_true]
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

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
open OccurrenceIncidence VertexTable TwoFlagBand NamedBandGrades MatrixExpression
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {r : ℕ} (d : RankShape (arity q) (arity q) r)
    (hp : D.rank (D.ports.facet ⟨q,none⟩)=r)
    (hc : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.row i))
    (hc' : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.col i))
local notation "B" => D.ports.refinedBandForSeam q d
local notation "A" => D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q d)

local notation "hi" => oldSignatureMatch D q d
local notation "hp'" => oldPlusSignature D q d
local notation "hm'" => oldMinusSignature D q d

variable (old : D.SideValues (R:=R))
    (J Y : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))) R)ˣ)

lemma refinedCutSideValues_old (s : S) (i : Option (Fin (arity s))) :
    D.refinedCutOldSideValues q d hp hc hc' old J Y ⟨s,i⟩=
      D.cutOldSideValues q old J ⟨s,i⟩ := by
  exact graftSideValues_old (A) (B).doublePatch (doubleDecoration (B).decoration) q
    (hi) (hp') (hm') (D.ports.refinedRank q d D.rank)
    (D.cutOldSideValues q old J) (D.cutShortSideValues q Y) s i

lemma refinedCutSideValues_last_parent_oai :
    D.refinedCutOldSideValues q d hp hc hc' old J Y ⟨q,none⟩=J := by
  exact (D.refinedCutSideValues_old q d hp hc hc' old J Y q none).trans
    (D.cutOldSideValues_selected q old J)

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

theorem solution : type_of% @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.refinedCutSideValues_last_parent_oai := @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.refinedCutSideValues_last_parent_oai
