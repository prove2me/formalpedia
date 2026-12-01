-- Prove2me | solution 1 for OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_originalInternalSeams
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T18:28:59.117215+00:00
-- url     : https://prove2.me/submissions/a7c7d88e-e6d0-47e6-a09b-f3202a5d7858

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
import Definitions.hex_0a.hex_32.Def_OAICharVarSeams005
import Definitions.hex_b5.hex_e7.Def_OAICharVarSeams007
import Definitions.hex_6e.hex_05.Def_OAICharVarSeams008
import Definitions.hex_28.hex_e9.Def_OAICharVarSeams009
import Definitions.hex_a6.hex_94.Def_OAIQ529CVS016
import Theorems.hex_43.hex_60.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_marked_frameValues

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_VertexFrames
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R : Type*} [CommRing R]
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma reindex_trans {α' β' γ' : Type*} [Fintype α'] [Fintype β'] [Fintype γ']
    (x : MatrixIso R α β) (y : MatrixIso R β γ)
    (a : α' ≃ α) (b : β' ≃ β) (c : γ' ≃ γ) :
    (x.trans y).reindex a c=(x.reindex a b).trans (y.reindex b c) := by
  apply ext <;> simp only [trans,reindex,Matrix.submatrix_mul_equiv]

end IntegralCharacterVarieties.MatrixIso

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Cutting_AtomicFrames
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Frames from labeled atoms

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
namespace AtomicData
variable {k : Kind} {A : Type*} (D : AtomicData k A)

variable [Fintype A]

lemma atom_injective (z : (p : k.table.Port) × Option (k.table.Child p)) :
    Function.Injective (D.atom z) := Subtype.val_injective.comp (D.enum z).symm.injective

lemma atom_port (p : k.table.Port) (i : D.localRanks.Columns p) :
    D.atom ⟨p,none⟩ (D.portEquiv p i)=D.atom ⟨p,some i.1⟩ i.2 := by
  change ((D.enum ⟨p,none⟩).symm ((D.enum ⟨p,none⟩)
    (D.flatten p ⟨i.1,(D.enum ⟨p,some i.1⟩).symm i.2⟩))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

end AtomicData
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_BoundaryFrames
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R : Type*} [CommRing R]
variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

lemma bases_reindex (x : MatrixIso R α β) (C : MatrixIso R α α)
    (P : MatrixIso R β β) (e : γ ≃ α) (f : δ ≃ β) :
    ((C.symm.trans x).trans P).reindex e f=
      ((C.reindex e e).symm.trans (x.reindex e f)).trans (P.reindex f f) := by
  rw [reindex_trans _ P e f f,reindex_trans _ x e e f]
  rfl

end IntegralCharacterVarieties.MatrixIso

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_VertexGauge
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.MatrixIso.block_symm _root_.OAI.IntegralCharacterVarieties.MatrixIso.symm_symm_eq _root_.OAI.IntegralCharacterVarieties.MatrixIso.trans_symm_eq _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_block _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_inv _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_mul _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_toUnit _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.bandCut_fin_transport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R : Type*} [CommRing R]

lemma finite_basis_transport {I : Type*} (r : I → ℕ)
    (G : (i : I) → MatrixIso R (Fin (r i)) (Fin (r i)))
    (i j : I) (a b : ℕ) (ha : a=r i) (hb : b=r j) (hij : i=j) (hab : a=b) :
    ((G j).reindex (finCongr hb) (finCongr hb)).reindex (finCongr hab) (finCongr hab)=
      (G i).reindex (finCongr ha) (finCongr ha) := by
  subst j
  subst b
  simp only [finCongr_refl,reindex_refl_eq]

end IntegralCharacterVarieties.MatrixIso

namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R : Type*} [CommRing R]

lemma block_reindex_sigma {I J : Type*} [Fintype I] [Fintype J]
    {a : I → Type*} {b : J → Type*} [∀ i,Fintype (a i)] [∀ j,Fintype (b j)]
    (e : J ≃ I) (f : ∀ j,b j ≃ a (e j)) (w : ∀ i,MatrixIso R (a i) (a i)) :
    (block w).reindex (Equiv.sigmaCongr e f) (Equiv.sigmaCongr e f)=
      block (fun j => (w (e j)).reindex (f j) (f j)) := by
  apply ext <;> ext ⟨i,x⟩ ⟨j,y⟩
  all_goals
    by_cases h : i=j
    · subst j
      simp [block,reindex,Matrix.blockDiagonal',Equiv.sigmaCongr]
    · have he : e i≠e j := fun hij => h (e.injective hij)
      simp [block,reindex,Matrix.blockDiagonal',Equiv.sigmaCongr,h,he]

end IntegralCharacterVarieties.MatrixIso

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Cutting_RefinedDiagram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Boundary orbits of the refined inverse-band diagram.

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity)

lemma frameValues_attach (f : D.PortFrames (R:=R)) (p : LocalPort V D.ports.kind) :
    D.frameValues f (D.ports.attach p).1 (D.ports.attach p).2=D.localFrameUnit f p := by
  unfold frameValues
  generalize_proofs h
  have aux {I : Type} (T : I → Type) (w : (i : I) → T i)
      {i j : I} (he : i=j) (ht : T i=T j) : cast ht (w i)=w j := by
    subst j
    rfl
  exact aux _ (D.localFrameUnit f) (D.ports.attach.symm_apply_apply p) h

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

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
local notation "a" => graftLabelArity A P d q hi hp hm
variable (rank : F → ℕ)
    (old : (s : Side S arity) → FacetUnit (R:=R) rank (A.facet s))
    (short : Bool → (i : Option (Fin (arity q))) → FacetUnit (R:=R) rank (A.facet ⟨q,i⟩))

lemma graftSideValues_internal (j : I) (i : Option (Fin (a (.inr (.inl j))))) :
    graftSideValues A P d q hi hp hm rank old short (E ⟨.inr (.inl j),i⟩)=1 := by
  rw [graftSideValues_coord]
  rfl

end IntegralCharacterVarieties.OccurrenceIncidence
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_BandCut
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Generator coordinates for a nonseparating cut

The cut sides and endpoint frames determine the new generator coordinates.
Their seam and vertex equations follow from the full-block refinement identities.
-/

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
variable {A : Type} [CommRing A]

lemma rebaseUnit_iso {m n : ℕ} (h : m=n) (x : (Matrix (Fin m) (Fin m) A)ˣ) :
    MatrixIso.unit (rebaseUnit h x)=
      (MatrixIso.unit x).reindex (finCongr h.symm) (finCongr h.symm) := by subst n; rfl

end IntegralCharacterVarieties.SurfacePresentation.Diagram
namespace IntegralCharacterVarieties.MatrixExpression
open scoped Classical Matrix
open SurfacePresentation.Diagram
variable {R A E : Type} [CommRing R] [CommRing A] {rank : E → ℕ}

lemma Term.eval_cast_unit (φ : R →+* A)
    (g : (e : E) → (Matrix (Fin (rank e)) (Fin (rank e)) A)ˣ)
    {n m : ℕ} (h : n=m) (t : Term R E rank n) :
    (cast (congrArg (Term R E rank) h) t).eval φ g = rebaseUnit h (t.eval φ g) := by
  subst m; rfl

lemma blockUnit_one {k : ℕ} (d : Fin k → ℕ) :
    blockUnit (R:=A) d (fun _ => 1)=1 := by
  apply Units.ext
  change (Matrix.blockDiagonal' (1 : (j : Fin k) → Matrix (Fin (d j)) (Fin (d j)) A)).submatrix
    (blockIndex d) (blockIndex d)=1
  rw [Matrix.blockDiagonal'_one]
  exact Matrix.submatrix_one_equiv _

end IntegralCharacterVarieties.MatrixExpression

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_BandGauges
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData
open scoped Classical
variable {A : Type} [Fintype A] {k l : Kind} (D : AtomicData k A) (E : AtomicData l A)

lemma atom_cast_other {z w} (h : D.atoms z=E.atoms w) (hr : D.rank z=E.rank w)
    (i : Fin (D.rank z)) : E.atom w (finCongr hr i)=D.atom z i := by
  have aux (s t : Set A) (h : s=t)
      (hr : Fintype.card {a // a∈s}=Fintype.card {a // a∈t})
      (i : Fin (Fintype.card {a // a∈s})) :
      ((Fintype.equivFin {a // a∈t}).symm (finCongr hr i)).val=
        ((Fintype.equivFin {a // a∈s}).symm i).val := by
    subst t
    rfl
  exact aux _ _ h hr i

lemma portEquiv_seam (p : k.table.Port) (q : l.table.Port)
    (c : k.table.Child p ≃ l.table.Child q)
    (hp : D.atoms ⟨p,none⟩=E.atoms ⟨q,none⟩)
    (hc : ∀ a,D.atoms ⟨p,some a⟩=E.atoms ⟨q,some (c a)⟩) :
    (D.portEquiv p).trans (finCongr (D.rank_of_atoms E hp))=
      (D.seamColumns E p q c hc).trans (E.portEquiv q) := by
  ext i : 1
  apply E.atom_injective ⟨q,none⟩
  exact (D.atom_cast_other E hp (D.rank_of_atoms E hp) (D.portEquiv p i)).trans
    ((D.atom_port p i).trans
      ((D.atom_cast_other E (hc i.1) _ i.2).symm.trans
        (E.atom_port q (D.seamColumns E p q c hc i)).symm))

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData
end

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData
open scoped Classical
variable {A R : Type} [Fintype A] [CommRing R] {k l : Kind}
  (D : AtomicData k A) (E : AtomicData l A)
lemma frame_reindex (p : k.table.Port) (q : l.table.Port)
    (c : k.table.Child p ≃ l.table.Child q)
    (hp : D.atoms ⟨p,none⟩=E.atoms ⟨q,none⟩)
    (hc : ∀ a,D.atoms ⟨p,some a⟩=E.atoms ⟨q,some (c a)⟩) :
    (E.frame q (R:=R)).reindex (D.seamColumns E p q c hc)
      (finCongr (D.rank_of_atoms E hp))=D.frame p := by
  change (MatrixIso.congr _).reindex _ _=MatrixIso.congr _
  rw [MatrixIso.congr_reindex]
  apply congrArg (fun e => MatrixIso.congr (R:=R) e)
  ext i : 1
  apply (finCongr (D.rank_of_atoms E hp)).injective
  exact ((finCongr (D.rank_of_atoms E hp)).apply_symm_apply
    ((E.portEquiv q) ((D.seamColumns E p q c hc) i))).trans
      (congrArg (fun e => e i) (D.portEquiv_seam E p q c hp hc)).symm

/-- Gauge-compatible named atomic seams give frame equalities under the parent and child
identifications. -/
lemma reframe_seam (G : D.localRanks.CoherentBases (R:=R))
    (H : E.localRanks.CoherentBases (R:=R))
    (p : k.table.Port) (q : l.table.Port)
    (c : k.table.Child p ≃ l.table.Child q)
    (hp : D.atoms ⟨p,none⟩=E.atoms ⟨q,none⟩)
    (hc : ∀ a,D.atoms ⟨p,some a⟩=E.atoms ⟨q,some (c a)⟩)
    (hg : (H.basis q none).reindex (finCongr (D.rank_of_atoms E hp))
      (finCongr (D.rank_of_atoms E hp))=G.basis p none)
    (hh : ∀ a,(H.basis q (some (c a))).reindex (finCongr (D.rank_of_atoms E (hc a)))
      (finCongr (D.rank_of_atoms E (hc a)))=G.basis p (some a)) :
    (H.reframe E.frame q).reindex (D.seamColumns E p q c hc)
      (finCongr (D.rank_of_atoms E hp))=G.reframe D.frame p := by
  have hb : (H.columns q).reindex (D.seamColumns E p q c hc)
      (D.seamColumns E p q c hc)=G.columns p := by
    change (MatrixIso.block _).reindex (Equiv.sigmaCongr _ _) (Equiv.sigmaCongr _ _)=_
    rw [MatrixIso.block_reindex_sigma]
    exact congrArg MatrixIso.block (funext hh)
  change ((H.columns q).symm.trans (E.frame q) |>.trans (H.basis q none)).reindex _ _=_
  rw [MatrixIso.bases_reindex,hb,D.frame_reindex E p q c hp hc,hg]
  rfl
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData
end

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
open scoped Classical
open TwoFlagBand OccurrenceIncidence VertexTable
variable {K : Type} [Field K] {n r : ℕ} {s : Fin n → ℕ}
    {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)

lemma vertex_frame_seam (v u : Fin (w.shape.atomicBand.length+1))
    (p : (w.shape.atomicBand.kind v).table.Port) (q : (w.shape.atomicBand.kind u).table.Port)
    (c : (w.shape.atomicBand.kind v).table.Child p ≃ (w.shape.atomicBand.kind u).table.Child q)
    (hp : (w.shape.atomicBand.decoration v).color ⟨p,none⟩=
      (w.shape.atomicBand.decoration u).color ⟨q,none⟩)
    (hc : ∀ a,(w.shape.atomicBand.decoration v).color ⟨p,some a⟩=
      (w.shape.atomicBand.decoration u).color ⟨q,some (c a)⟩) :
    (w.vertexFrames u q).reindex
      ((w.shape.vertexAtoms v).seamColumns (w.shape.vertexAtoms u) p q c
        (fun a => congrArg w.shape.facetAtoms (hc a)))
      (finCongr ((w.shape.vertexAtoms v).rank_of_atoms (w.shape.vertexAtoms u)
        (congrArg w.shape.facetAtoms hp)))=w.vertexFrames v p := by
  apply (w.shape.vertexAtoms v).reframe_seam (w.shape.vertexAtoms u)
    (w.vertexBases v) (w.vertexBases u) p q c
    (congrArg w.shape.facetAtoms hp) (fun a => congrArg w.shape.facetAtoms (hc a))
  · exact MatrixIso.finite_basis_transport _ w.colorGauge _ _ _ _ _ _ hp _
  · intro a
    exact MatrixIso.finite_basis_transport _ w.colorGauge _ _ _ _ _ _ (hc a) _

/-- Internal original-gallery seams are satisfied by the named root bases with identity side
transports. -/
lemma interior_frame_seam (j : Fin w.shape.atomicBand.length) :
    (w.vertexFrames j.succ (w.shape.atomicBand.kind j.succ).input).reindex
      ((w.shape.vertexAtoms j.castSucc).seamColumns (w.shape.vertexAtoms j.succ)
        _ _ (w.interiorChild j)
        (fun a => congrArg w.shape.facetAtoms (w.interior_child j a)))
      (finCongr ((w.shape.vertexAtoms j.castSucc).rank_of_atoms (w.shape.vertexAtoms j.succ)
        (congrArg w.shape.facetAtoms (w.interior_parent j))))=
      w.vertexFrames j.castSucc (w.shape.atomicBand.kind j.castSucc).output :=
  w.vertex_frame_seam _ _ _ _ _ (w.interior_parent j) (w.interior_child j)
end IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_FramedFlags
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity)
lemma namedColumnsMatch_refl (s : S) : D.namedColumnsMatch (s:=s) rfl=Equiv.refl _ := by
  apply Equiv.ext
  intro i
  apply Sigma.ext (by rfl)
  apply (Fin.heq_ext_iff rfl).mpr
  rfl
lemma portColumnMatch_named_forward (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) :
    (D.portColumnMatch p u h).trans (D.portNamedColumns u).symm=
      (D.portNamedColumns p).symm.trans (D.namedColumnsMatch h) := by
  apply Equiv.ext
  intro i
  have hh : (((D.portColumnMatch p u h).trans (D.portNamedColumns u).symm) i).1=
      (((D.portNamedColumns p).symm.trans (D.namedColumnsMatch h)) i).1 := by
    change (D.ports.childEquiv u) ((D.ports.childEquiv u).symm
      (finCongr (congrArg arity h) ((D.ports.childEquiv p) i.1)))=_
    exact Equiv.apply_symm_apply _ _
  apply Sigma.ext hh
  apply (Fin.heq_ext_iff (congrArg (D.childDim (D.ports.attach u).1) hh)).mpr
  rfl
lemma portColumnMatch_named (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) :
    ((D.portNamedColumns p).symm.trans (D.namedColumnsMatch h)).trans (D.portNamedColumns u)=
      D.portColumnMatch p u h := by
  rw [←D.portColumnMatch_named_forward p u h, Equiv.trans_assoc,
    Equiv.symm_trans_self,Equiv.trans_refl]
lemma namedColumnsMatch_index {s t : S} (h : s=t) :
    (D.namedColumnsMatch h).trans (blockIndex (D.childDim t)).symm=
      ((blockIndex (D.childDim s)).symm).trans (finCongr (congrArg D.seamDim h)) := by
  subst t
  erw [D.namedColumnsMatch_refl]
  have he : finCongr (congrArg D.seamDim (rfl : s=s))=Equiv.refl _ := by ext i; rfl
  erw [he]
  rfl
lemma portColumnMatch_index (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) :
    (D.portColumnMatch p u h).trans (D.portColumnIndex u)=
      (D.portColumnIndex p).trans (finCongr (congrArg D.seamDim h)) := by
  rw [←D.portColumnMatch_named p u h]
  change ((((D.portNamedColumns p).symm.trans (D.namedColumnsMatch h)).trans
    (D.portNamedColumns u)).trans ((D.portNamedColumns u).symm.trans (blockIndex (D.childDim _)).symm))=
    (((D.portNamedColumns p).symm.trans (blockIndex (D.childDim _)).symm).trans _)
  erw [Equiv.trans_assoc,Equiv.trans_assoc,←Equiv.trans_assoc (D.portNamedColumns u),
    Equiv.self_trans_symm,Equiv.refl_trans, D.namedColumnsMatch_index h]
  exact (Equiv.trans_assoc _ _ _).symm
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity)
lemma portColumnMatch_from_index (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) :
    (D.portColumnIndex p).symm.trans (D.portColumnMatch p u h)=
      (finCongr (congrArg D.seamDim h)).trans (D.portColumnIndex u).symm := by
  apply Equiv.ext
  intro i
  apply (D.portColumnIndex u).injective
  have hh := Equiv.congr_fun (D.portColumnMatch_index p u h) ((D.portColumnIndex p).symm i)
  simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using hh
lemma portParentMatch_from_index (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) :
    (D.portRowIndex p).symm.trans (D.portParentMatch p u h)=
      (finCongr (congrArg D.seamDim h)).trans (D.portRowIndex u).symm := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  rfl
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_FrameTransport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Transport of local frames along seams

The column and parent coordinate identifications transport local frame matrices
between the two ends of a surface seam.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity)
lemma localFrameUnit_match (f : D.PortFrames (R:=R)) (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1)
    (hs : (f u).reindex (D.portColumnMatch p u h) (D.portParentMatch p u h)=f p) :
    (MatrixIso.unit (D.localFrameUnit f u)).reindex
      (finCongr (congrArg D.seamDim h)) (finCongr (congrArg D.seamDim h))=
      MatrixIso.unit (D.localFrameUnit f p) := by
  have hh := congrArg (fun z => z.reindex (D.portColumnIndex p).symm (D.portRowIndex p).symm) hs
  simp only [MatrixIso.reindex_reindex_eq,D.portColumnMatch_from_index,D.portParentMatch_from_index] at hh
  simpa only [localFrameUnit,MatrixIso.unit_toUnit,MatrixIso.reindex_reindex_eq] using hh
lemma localFrameUnit_rebase_match (f : D.PortFrames (R:=R)) (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1)
    (hs : (f u).reindex (D.portColumnMatch p u h) (D.portParentMatch p u h)=f p) :
    rebaseUnit (congrArg D.seamDim h).symm (D.localFrameUnit f u)=D.localFrameUnit f p := by
  have hh := D.localFrameUnit_match f p u h hs
  have he : finCongr (congrArg D.seamDim h)=finCongr (congrArg D.seamDim h).symm.symm := rfl
  rw [he,←rebaseUnit_iso] at hh
  exact congrArg MatrixIso.toUnit hh
lemma frameValues_match (f : D.PortFrames (R:=R)) (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1)
    (hs : (f u).reindex (D.portColumnMatch p u h) (D.portParentMatch p u h)=f p) :
    rebaseUnit (congrArg D.seamDim h).symm
      (D.frameValues f (D.ports.attach u).1 (D.ports.attach u).2)=
      D.frameValues f (D.ports.attach p).1 (D.ports.attach p).2 := by
  rw [D.frameValues_attach,D.frameValues_attach]
  exact D.localFrameUnit_rebase_match f p u h hs
lemma frameValues_seam_of_ports (f : D.PortFrames (R:=R))
    (p u : LocalPort V D.ports.kind) (s : S)
    (hp : D.ports.attach p=(s,false)) (hu : D.ports.attach u=(s,true))
    (h : (D.ports.attach p).1=(D.ports.attach u).1)
    (hs : (f u).reindex (D.portColumnMatch p u h) (D.portParentMatch p u h)=f p) :
    D.frameValues f s false=D.frameValues f s true := by
  have hh := D.frameValues_match f p u h hs
  have aux {a b : S × Bool} (ha : a=(s,false)) (hb : b=(s,true))
      (he : a.1=b.1)
      (ht : rebaseUnit (congrArg D.seamDim he).symm
        (D.frameValues f b.1 b.2)=D.frameValues f a.1 a.2) :
      D.frameValues f s false=D.frameValues f s true := by
    subst a
    subst b
    simpa only [rebaseUnit_refl] using ht.symm
  exact aux hp hu h hh
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_PortCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks
open scoped Classical Matrix
variable {R : Type} [CommRing R] {k l : Kind} {d d' : LocalRanks k} {e e' : LocalRanks l}
lemma transportFrames_seam (hd : d=d') (he : e=e')
    (f : (p : k.table.Port) → MatrixIso R (d.Columns p) (d.Parent p))
    (g : (p : l.table.Port) → MatrixIso R (e.Columns p) (e.Parent p))
    (p : k.table.Port) (q : l.table.Port)
    (c : d.Columns p ≃ e.Columns q) (r : d.Parent p ≃ e.Parent q)
    (hs : (g q).reindex c r=f p) :
    (transportFrames he g q).reindex
      (((columnCongr hd p).symm.trans c).trans (columnCongr he q))
      (((parentCongr hd p).symm.trans r).trans (parentCongr he q))=
      transportFrames hd f p := by
  subst d'
  subst e'
  have hc (a : LocalRanks k) (p : k.table.Port) : columnCongr (d:=a) rfl p=Equiv.refl _ := Equiv.ext (fun _ => rfl)
  have hr (a : LocalRanks k) (p : k.table.Port) : parentCongr (d:=a) rfl p=Equiv.refl _ := by ext i; rfl
  have hc' (a : LocalRanks l) (p : l.table.Port) : columnCongr (d:=a) rfl p=Equiv.refl _ := Equiv.ext (fun _ => rfl)
  have hr' (a : LocalRanks l) (p : l.table.Port) : parentCongr (d:=a) rfl p=Equiv.refl _ := by ext i; rfl
  rw [hc,hr,hc',hr']
  change (g q).reindex (((Equiv.refl _).trans c).trans (Equiv.refl _))
    (((Equiv.refl _).trans r).trans (Equiv.refl _))=f p
  simpa only [Equiv.refl_trans,Equiv.trans_refl] using hs
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks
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
omit [Finite V] in
lemma portChildMatch_enumeration (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) (c) :
    (((D.ports.kind u.1).childEnumeration u.2) (D.portChildMatch p u h c)).val=
      (((D.ports.kind p.1).childEnumeration p.2) c).val := by
  unfold portChildMatch PortAssembly.childEquiv
  simp only [Equiv.trans_apply,Equiv.symm_trans_apply,Equiv.apply_symm_apply]
  rfl
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades
variable {F S V : Type} {arity : S → ℕ}
    (D : Diagram F S V arity)
lemma portChildMatch_eq_of_enumeration (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1)
    (e : (D.ports.kind p.1).table.Child p.2 ≃ (D.ports.kind u.1).table.Child u.2)
    (he : ∀ c, (((D.ports.kind u.1).childEnumeration u.2) (e c)).val=
      (((D.ports.kind p.1).childEnumeration p.2) c).val) :
    D.portChildMatch p u h=e := by
  apply Equiv.ext
  intro c
  apply ((D.ports.kind u.1).childEnumeration u.2).injective
  apply Fin.ext
  exact (D.portChildMatch_enumeration p u h c).trans (he c).symm
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks
open scoped Classical Matrix
variable {k l : Kind} {d d' : LocalRanks k} {e e' : LocalRanks l}
lemma columnCongr_sandwich (hd : d=d') (he : e=e')
    (p : k.table.Port) (q : l.table.Port)
    (c c' : k.table.Child p ≃ l.table.Child q) (hcc : c=c')
    (hc : ∀ a,d.rank p (some a)=e.rank q (some (c a)))
    (hc' : ∀ a,d'.rank p (some a)=e'.rank q (some (c' a))) :
    (((columnCongr hd p).symm.trans (Equiv.sigmaCongr c (fun a=>finCongr (hc a)))).trans
      (columnCongr he q))=Equiv.sigmaCongr c' (fun a=>finCongr (hc' a)) := by
  subst d'
  subst e'
  subst c'
  apply Equiv.ext
  intro i
  apply Sigma.ext
  · rfl
  · rfl
lemma parentCongr_sandwich (hd : d=d') (he : e=e')
    (p : k.table.Port) (q : l.table.Port)
    (h : d.rank p none=e.rank q none) (h' : d'.rank p none=e'.rank q none) :
    (((parentCongr hd p).symm.trans (finCongr h)).trans
      (parentCongr he q))=finCongr h' := by
  ext i
  rfl
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity)
lemma transported_portFrame_match (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1)
    {d : LocalRanks (D.ports.kind p.1)} {e : LocalRanks (D.ports.kind u.1)}
    (hd : d=D.vertexRanks p.1) (he : e=D.vertexRanks u.1)
    (f : (v : (D.ports.kind p.1).table.Port) → MatrixIso R (d.Columns v) (d.Parent v))
    (g : (v : (D.ports.kind u.1).table.Port) → MatrixIso R (e.Columns v) (e.Parent v))
    (c : (D.ports.kind p.1).table.Child p.2 ≃ (D.ports.kind u.1).table.Child u.2)
    (hcc : c=D.portChildMatch p u h)
    (hc : ∀ a,d.rank p.2 (some a)=e.rank u.2 (some (c a)))
    (hr : d.rank p.2 none=e.rank u.2 none)
    (hs : (g u.2).reindex (Equiv.sigmaCongr c (fun a=>finCongr (hc a))) (finCongr hr)=f p.2) :
    (LocalRanks.transportFrames he g u.2).reindex
      (D.portColumnMatch p u h) (D.portParentMatch p u h)=
      LocalRanks.transportFrames hd f p.2 := by
  have hh := LocalRanks.transportFrames_seam hd he f g p.2 u.2
    (Equiv.sigmaCongr c (fun a=>finCongr (hc a))) (finCongr hr) hs
  rw [LocalRanks.columnCongr_sandwich hd he p.2 u.2 c (D.portChildMatch p u h)
    hcc hc (D.portChildRank_match p u h),
    LocalRanks.parentCongr_sandwich hd he p.2 u.2 hr (D.portParentRank_match p u h)] at hh
  exact hh
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Seams_InternalSeams
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Internal seam equations

Compatibility of the frames on adjacent original, reflected, and transverse
branches of an identified band.
-/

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
lemma origChildMatch : D.OriginalChildrenMatch q w := by
  intro j
  change
    (C).portChildMatch ⟨.inr (.inl j.castSucc),(w.shape.atomicBand.kind j.castSucc).output⟩
      ⟨.inr (.inl j.succ),(w.shape.atomicBand.kind j.succ).input⟩
      (D.origAdjacentSame q w j)=w.interiorChild j
  apply (C).portChildMatch_eq_of_enumeration
  intro c
  change (w.shape.atomicBand.kind j.castSucc).table.Child (w.shape.atomicBand.kind j.castSucc).output at c
  change (((w.shape.atomicBand.kind j.succ).childEnumeration (w.shape.atomicBand.kind j.succ).input) (w.interiorChild j c)).val=
    (((w.shape.atomicBand.kind j.castSucc).childEnumeration (w.shape.atomicBand.kind j.castSucc).output) c).val
  unfold IdentifiedBand.interiorChild
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl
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
    (old : D.PortFrames (R:=K))
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))))
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
local notation "FF" => D.namedCutPortFrames q w old T
lemma origFrameMatch (j : Fin w.shape.atomicBand.length) : D.OriginalFrameMatch q w old T j := by
  change
    ((FF) ⟨.inr (.inl j.succ),(w.shape.atomicBand.kind j.succ).input⟩).reindex
      ((C).portColumnMatch ⟨.inr (.inl j.castSucc),(w.shape.atomicBand.kind j.castSucc).output⟩
        ⟨.inr (.inl j.succ),(w.shape.atomicBand.kind j.succ).input⟩ (D.origAdjacentSame q w j))
      ((C).portParentMatch ⟨.inr (.inl j.castSucc),(w.shape.atomicBand.kind j.castSucc).output⟩
        ⟨.inr (.inl j.succ),(w.shape.atomicBand.kind j.succ).input⟩ (D.origAdjacentSame q w j))=
      (FF) ⟨.inr (.inl j.castSucc),(w.shape.atomicBand.kind j.castSucc).output⟩
  exact (C).transported_portFrame_match _ _ (D.origAdjacentSame q w j)
    (D.namedCut_orig_localRanks q w j.castSucc) (D.namedCut_orig_localRanks q w j.succ)
    (w.vertexFrames j.castSucc) (w.vertexFrames j.succ) (w.interiorChild j)
    (D.origChildMatch q w j).symm
    (fun a => (w.shape.vertexAtoms j.castSucc).rank_of_atoms (w.shape.vertexAtoms j.succ)
      (congrArg w.shape.facetAtoms (w.interior_child j a)))
    ((w.shape.vertexAtoms j.castSucc).rank_of_atoms (w.shape.vertexAtoms j.succ)
      (congrArg w.shape.facetAtoms (w.interior_parent j)))
    (w.interior_frame_seam j)
lemma origFrameValues_eq (j : Fin w.shape.atomicBand.length) : D.OriginalFrameValuesAgree q w old T j := by
  change
    (C).frameValues (FF)
      (BandGraft.originalPort
        (D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)) q
        (D.ports.refinedBandForSeam q w.shape) j.succ true) false=
    (C).frameValues (FF)
      (BandGraft.originalPort
        (D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)) q
        (D.ports.refinedBandForSeam q w.shape) j.succ true) true
  exact (C).frameValues_seam_of_ports (FF) _ _ _
    (D.origOutput_attach q w j) (D.origInput_attach q w j.succ)
    (D.origAdjacentSame q w j) (D.origFrameMatch q w old T j)
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
open scoped Classical Matrix
open VertexTable SurfacePresentation.Diagram
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (A : PortAssembly F S V arity) (q : S)
    (B : RealizedBand (A.facet ⟨q,none⟩) (A.seamChildren q) (A.seamChildren q))
variable (rank : F → ℕ)
    (old : (s : Side S arity) → FacetUnit (R:=R) rank (A.facet s))
    (short : Bool → (i : Option (Fin (arity q))) → FacetUnit (R:=R) rank (A.facet ⟨q,i⟩))
lemma bandValues_original_succ (j : Fin B.length)
    (i : Option (Fin ((wiring A q B).seamArity (originalPort A q B j.succ true)))) :
    bandValues A q B rank old short ⟨originalPort A q B j.succ true,i⟩=1 := by
  exact graftSideValues_internal A B.doublePatch (doubleDecoration B.decoration) q
    (B.patch.double_signatureMatch B.decoration B.patch_signatureMatch B.shortFirst B.shortLast)
    (fun i => by rw [B.double_signature_plus]; cases i <;> rfl)
    (fun i => by rw [B.double_signature_minus]; cases i <;> rfl) rank old short
    (.inl (.inl j)) i
end IntegralCharacterVarieties.OccurrenceIncidence.BandGraft
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable TwoFlagBand NamedBandGrades
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {r : ℕ} (d : RankShape (arity q) (arity q) r)
    (hp : D.rank (D.ports.facet ⟨q,none⟩)=r)
    (hc : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.row i))
    (hc' : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.col i))
local notation "B" => D.ports.refinedBandForSeam q d
local notation "A" => D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q d)
variable (old : D.SideValues (R:=R))
    (J Y : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩))) (Fin (D.rank (D.ports.facet ⟨q,none⟩))) R)ˣ)
lemma refinedCutSideValues_original_succ : D.OriginalInternalSideValuesTrivial q d hp hc hc' old J Y := by
  intro j i
  change
    D.refinedCutSideValues q d hp hc hc' old J Y
      ⟨BandGraft.originalPort (A) q (B) j.succ true,i⟩=1
  exact BandGraft.bandValues_original_succ (A) q (B)
    (D.ports.refinedRank q d D.rank) (D.cutOldSideValues q old J) (D.cutShortSideValues q Y) j i
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression HomTransport
variable {F S V R A : Type} {arity : S → ℕ} [CommRing R] [CommRing A]
    (D : Diagram F S V arity) (φ : R →+* A)
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) A)ˣ)
lemma trivialSides_seam_eq (s : S)
    (hp : g (.side ⟨s,none⟩)=1)
    (hc : ∀ i,g (.side ⟨s,some i⟩)=1)
    (hf : g (.frame s false)=g (.frame s true)) :
    (D.seamLeft s).eval φ g=(D.seamRight s).eval φ g := by
  have ha : (D.parentWord s).eval φ g=rebaseUnit (D.seamRank s) (g (.side ⟨s,none⟩)) :=
    Term.eval_cast_unit φ g (D.seamRank s) (D.sideWord ⟨s,none⟩)
  have ha' : (D.parentWord s).eval φ g=1 := by
    rw [ha]
    erw [hp,map_one]
    rfl
  have hc' (j : Fin (arity s)) : ((D.childWord s j).eval φ g)⁻¹=1 := by
    change (g (.side ⟨s,some j⟩))⁻¹=1
    rw [hc j,inv_one]
  have hb : blockUnit (D.childDim s) (fun j => ((D.childWord s j).eval φ g)⁻¹)=1 := by
    simp only [hc',blockUnit_one]
  simp only [seamLeft,seamRight,Term.eval,ha',hb,frameWord,Term.eval,hf]
  erw [one_mul,mul_one]
lemma trivialSides_seamHolds (s : S)
    (hp : g (.side ⟨s,none⟩)=1)
    (hc : ∀ i,g (.side ⟨s,some i⟩)=1)
    (hf : g (.frame s false)=g (.frame s true)) :
    SameFramedFlag (D.seamGrade s)
      (matrixUnitEquiv ((D.seamLeft s).eval φ g))
      (matrixUnitEquiv ((D.seamRight s).eval φ g)) := by
  rw [D.trivialSides_seam_eq φ g s hp hc hf]
  exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Seams_PortEquations
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Seam equations from port values

Identity side transports and equal port frames imply the framed seam equation.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression HomTransport

/-- Port values with trivial side transports and equal frames satisfy the seam equation. -/
lemma valuesFromPorts_trivialSides_seamHolds
    {F S V R K : Type} {arity : S → ℕ} [CommRing R] [CommRing K]
    (D : Diagram F S V arity) (φ : R →+* K)
    (frames : D.PortFrames (R:=K)) (side : D.SideValues (R:=K))
    (handle : D.HandleValues (R:=K)) (s : S)
    (hs : ∀ i : Option (Fin (arity s)), side ⟨s,i⟩=1)
    (hf : D.frameValues frames s false=D.frameValues frames s true) :
    SameFramedFlag (D.seamGrade s)
      (matrixUnitEquiv ((D.seamLeft s).eval φ (D.valuesFromPorts frames side handle)))
      (matrixUnitEquiv ((D.seamRight s).eval φ (D.valuesFromPorts frames side handle))) := by
  exact D.trivialSides_seamHolds φ (D.valuesFromPorts frames side handle) s
    (hs none) (fun i => hs (some i)) hf

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Seams_MarkedSeams
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Internal seams of a marked cut

Original, reflected, and transverse branches retain their framed seam equations
when the boundary enumeration is marked.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades HomTransport
variable {F S V K R : Type} {arity : S → ℕ} [Field K] [CommRing R]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h) (old : D.PortFrames (R:=K))
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))))
    (hproper : D.Proper) (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩))
    (φ : R →+* K) (side : D.SideValues (R:=K))
    (J Y : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))) K)ˣ)
local notation "C" => D.refinedMarkedDiagram q w.shape rfl w.rowRanks w.colRanks hproper hmax
local notation "FF" => D.markedCutFrames q w hproper hmax old T
local notation "B" => D.ports.refinedBandForSeam q w.shape
local notation "A" => D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)

lemma markedOriginal_seamHolds : D.MarkedOriginalSeams q w old T hproper hmax φ side J Y := by
  intro handle k
  have hs := D.refinedCutSideValues_original_succ q w.shape rfl w.rowRanks w.colRanks side J Y
  unfold OriginalInternalSideValuesTrivial at hs
  have hi := D.origFrameValues_eq q w old T k
  unfold OriginalFrameValuesAgree at hi
  have hf := (D.marked_frameValues q w.shape rfl w.rowRanks w.colRanks hproper hmax
      (D.namedCutPortFrames q w old T) (BandGraft.originalPort (A) q (B) k.succ true) false).trans
    (hi.trans (D.marked_frameValues q w.shape rfl w.rowRanks w.colRanks hproper hmax
      (D.namedCutPortFrames q w old T) (BandGraft.originalPort (A) q (B) k.succ true) true).symm)
  have result := (C).valuesFromPorts_trivialSides_seamHolds φ (FF)
    (D.refinedCutSideValues q w.shape rfl w.rowRanks w.colRanks side J Y) handle
    (BandGraft.originalPort (A) q (B) k.succ true) (hs k) hf
  exact result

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
local notation "oldSides" => markedCutOriginalSideValues (D := D) (g := g)

local notation "Y" => markedCutInnerTransport (D := D) (q := q) (g := g) (J := J) (T := T)

lemma markedCut_originalInternalSeams_oai :
    D.MarkedCutOriginalInternalSeams q g J w T hproper hmax φ := by
  intro handle k
  have out := D.markedOriginal_seamHolds q w (D.portFrame g) T hproper hmax φ
    (oldSides) J (Y) handle k
  exact out

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

theorem solution : type_of% @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_originalInternalSeams_oai := @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_originalInternalSeams_oai
