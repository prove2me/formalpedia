-- Prove2me | solution 1 for OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.transverse_frame_seam
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T18:24:47.489307+00:00
-- url     : https://prove2.me/submissions/a7c9a3b0-4858-40c1-b6f1-31d1ef787f24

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
import Definitions.hex_c1.hex_28.Def_OAIQ529CVS000

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_RoutedFamilies
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.attach_portAt _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.bandCut_fin_transport _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.portAt_arity _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.portAt_signature _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_minus_mirror _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_minus_original _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_minus_short _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_plus_mirror _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_plus_original _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_plus_short _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortWiring.sum_wire_left _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortWiring.sum_wire_right _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData.mirror_atoms _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.map_children _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.map_portColor _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.mirror_color _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.mirror_signature _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.mirror_arity _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.mirror_endpoint _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.mirror_mirror _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.afterGrade_middle _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.afterGrade_prefix _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.afterGrade_suffix _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.beforeGrade_middle _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.beforeGrade_prefix _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.beforeGrade_suffix _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.doubleAssembly_color _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.doubleSignature_left _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.doubleSignature_right _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.graftPerm_apply _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.mirrorPortAt_arity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F : Type}

/-- No lower facet, even a repeated one, can be mistaken for the fresh parent in any permitted passage, split, or merge table. -/
lemma Kind.fresh_color_none (k : Kind) (d : k.SecondaryNames F)
    (z : (p : k.table.Port) × Option (k.table.Child p)) :
    (k.freshDecoration d).color z=none ↔ z=⟨k.input,none⟩ ∨ z=⟨k.output,none⟩ := by
  cases k with
  | passage m t =>
    rcases z with ⟨p,c⟩
    cases p <;> cases c with
    | none => simp [Kind.freshDecoration,passageDecoration,Kind.input,Kind.output]
    | some j => exact ⟨fun h => (by cases h), fun h => by rcases h with h|h <;> cases h⟩
  | splitting a b c r =>
    cases r <;> rcases z with ⟨p,z⟩ <;> cases p <;> cases z with
    | none => first
      | exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
      | exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
      | exact ⟨fun h => (by cases h), fun h => by rcases h with h|h <;> cases h⟩
    | some j =>
      first
      | exact ⟨fun h => (by cases h), fun h => by rcases h with h|h <;> cases h⟩
      | (rcases j with j|j|j <;>
          exact ⟨fun h => (by cases h), fun h => by rcases h with h|h <;> cases h⟩)
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Cutting_FreshGallery
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.bandCut_fin_transport _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.portAt_arity _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_minus_mirror _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_minus_original _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_minus_short _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_plus_mirror _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_plus_original _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_plus_short _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortWiring.sum_wire_left _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortWiring.sum_wire_right _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData.mirror_atoms _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.map_children _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.map_portColor _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.mirror_color _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.mirror_signature _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.mirror_arity _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.mirror_endpoint _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.mirror_mirror _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.afterGrade_middle _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.afterGrade_prefix _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.afterGrade_suffix _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.beforeGrade_middle _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.beforeGrade_prefix _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.beforeGrade_suffix _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.doubleAssembly_color _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.doubleSignature_left _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.doubleSignature_right _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.graftPerm_apply _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.mirrorPortAt_arity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Ranked galleries with fresh parents

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical

variable {F : Type} {N : ℕ} {r : F → ℕ}

namespace OrderedWalk
variable {a b c : List (Option F)}

lemma fresh_cons (s : OrderedStep none a b) (w : OrderedWalk none b c)
    (hs : ∃ d : s.kind.SecondaryNames F, s.decoration = s.kind.freshDecoration d)
    (hw : w.Fresh) : (w.cons s).Fresh := by
  rcases w with ⟨l,state,vertex,first,last⟩
  subst b
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact hs
  · exact hw i

lemma fresh_headIdentity (a : List F) (w : OrderedWalk none (a.map some) b)
    (hw : w.Fresh) : w.headIdentity.Fresh := by
  apply fresh_cons _ _ ?_ hw
  refine ⟨(fun j => a.get (Fin.cast (List.length_map ..) j)), ?_⟩
  change passageDecoration .continuation none (a.map some).get = _
  simp only [Kind.freshDecoration]
  congr 1
  funext j
  simp [List.get_eq_getElem]

lemma realize_fresh (a : List F) (w : OrderedWalk none (a.map some) b)
    (hw : w.Fresh) :
    ∀ v, ∃ d : (w.realize.kind v).SecondaryNames F,
      w.realize.decoration v = (w.realize.kind v).freshDecoration d :=
  w.fresh_headIdentity a hw
end OrderedWalk

namespace RankedChain
lemma walk_fresh {a b : List (Option F)}
    (p : RankedChain (freshRank N r) none a b) (hp : p.Fresh) :
    p.forget.walk.Fresh := by
  induction p with
  | refl a => intro j; exact Fin.elim0 j
  | step s hs p ih => exact OrderedWalk.fresh_cons s p.forget.walk hp.1 (ih hp.2)
end RankedChain

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

end OAI
end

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
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Cutting_AtomicGallery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Atom-conserving galleries associated with a common refinement of two flags.

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

noncomputable section
namespace IntegralCharacterVarieties.TwoFlagBand
open scoped Classical
open OccurrenceIncidence.VertexTable
namespace RankShape
variable {n m r : ℕ} (d : RankShape n m r)

lemma atomicBand_fresh (v) : ∃ s : (d.atomicBand.kind v).SecondaryNames (Secondary n m),
    d.atomicBand.decoration v=(d.atomicBand.kind v).freshDecoration s :=
  d.atomicChain.forget.walk.realize_fresh (List.ofFn Secondary.row)
    (d.atomicChain.walk_fresh d.weighted_band.choose_spec.1) v

end RankShape
end IntegralCharacterVarieties.TwoFlagBand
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
namespace IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
open scoped Classical
open TwoFlagBand OccurrenceIncidence VertexTable
variable {K : Type} [Field K] {n r : ℕ} {s : Fin n → ℕ}
    {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)

lemma mirrorColor_eq (T : MatrixIso K (Fin r) (Fin r))
    (c : Option (Secondary n n)) (hc : c≠none) : w.mirrorColorGauge T c=w.colorGauge c := by
  cases c with
  | none => exact (hc rfl).elim
  | some c => rfl

lemma child_color_ne (v : Fin (w.shape.atomicBand.length+1))
    (p : (w.shape.atomicBand.kind v).table.Port) (a : (w.shape.atomicBand.kind v).table.Child p) :
    (w.shape.atomicBand.decoration v).color ⟨p,some a⟩≠none := by
  obtain ⟨d,hd⟩ := w.shape.atomicBand_fresh v
  intro hh
  have he : ((w.shape.atomicBand.kind v).freshDecoration d).color ⟨p,some a⟩=none := hd ▸ hh
  rcases ((w.shape.atomicBand.kind v).fresh_color_none d _).mp he with hh|hh <;> cases hh

lemma mirror_basis (T : MatrixIso K (Fin r) (Fin r))
    (v : Fin (w.shape.atomicBand.length+1)) (z)
    (hz : (w.shape.atomicBand.decoration v).color z≠none) :
    ((w.mirrorVertexBases T v).basis ((w.shape.atomicBand.kind v).mirrorEnd z).1
      ((w.shape.atomicBand.kind v).mirrorEnd z).2).reindex
        (finCongr ((w.shape.vertexAtoms v).mirror.rank_of_atoms (w.shape.vertexAtoms v)
          ((w.shape.vertexAtoms v).mirror_atoms z))).symm
        (finCongr ((w.shape.vertexAtoms v).mirror.rank_of_atoms (w.shape.vertexAtoms v)
          ((w.shape.vertexAtoms v).mirror_atoms z))).symm =
      (w.vertexBases v).basis z.1 z.2 := by
  let e := (w.shape.atomicBand.kind v).mirrorEnd
  let c := (w.shape.atomicBand.decoration v).color z
  let c' := (w.shape.atomicBand.decoration v).color (e.symm (e z))
  have he : c'=c := congrArg (w.shape.atomicBand.decoration v).color (e.symm_apply_apply z)
  have hn : c'≠none := fun h => hz (he.symm.trans h)
  have hm := w.mirrorColor_eq T c' hn
  have hr := (w.shape.vertexAtoms v).mirror.rank_of_atoms (w.shape.vertexAtoms v)
    ((w.shape.vertexAtoms v).mirror_atoms z)
  have hh := MatrixIso.finite_basis_transport (freshRank r w.shape.secondaryRank) w.colorGauge
    c c' ((w.shape.vertexAtoms v).rank z) ((w.shape.vertexAtoms v).mirror.rank (e z))
    (w.shape.vertexAtoms_rank v z) (w.shape.vertexAtoms_rank v (e.symm (e z))) he.symm hr.symm
  exact (congrArg (fun g => (g.reindex
    (finCongr (w.shape.vertexAtoms_rank v (e.symm (e z))))
    (finCongr (w.shape.vertexAtoms_rank v (e.symm (e z))))).reindex
    (finCongr hr.symm) (finCongr hr.symm)) hm).trans hh

lemma transverse_parent_color (v : Fin (w.shape.atomicBand.length+1))
    (p : (w.shape.atomicBand.kind v).table.Port)
    (hin : p≠(w.shape.atomicBand.kind v).input) (hout : p≠(w.shape.atomicBand.kind v).output) :
    (w.shape.atomicBand.decoration v).color ⟨p,none⟩≠none := by
  obtain ⟨d,hd⟩ := w.shape.atomicBand_fresh v
  intro hh
  have he : ((w.shape.atomicBand.kind v).freshDecoration d).color ⟨p,none⟩=none := hd ▸ hh
  rcases ((w.shape.atomicBand.kind v).fresh_color_none d _).mp he with hh|hh
  · exact hin (congrArg Sigma.fst hh)
  · exact hout (congrArg Sigma.fst hh)

/-- The transverse branch has smaller parent rank, so its parent and child transports are identities
under the mirror principal gauge. -/
lemma transverse_frame_seam_oai (T : MatrixIso K (Fin r) (Fin r))
    (v : Fin (w.shape.atomicBand.length+1)) (p : (w.shape.atomicBand.kind v).table.Port)
    (hin : p≠(w.shape.atomicBand.kind v).input) (hout : p≠(w.shape.atomicBand.kind v).output) :
    (w.mirrorVertexFrames T v ((w.shape.atomicBand.kind v).mirrorPort p)).reindex
      ((w.shape.vertexAtoms v).seamColumns (w.shape.vertexAtoms v).mirror
        p ((w.shape.atomicBand.kind v).mirrorPort p) ((w.shape.atomicBand.kind v).mirrorChild p)
        (fun a => ((w.shape.vertexAtoms v).mirror_atoms ⟨p,some a⟩).symm))
      (finCongr ((w.shape.vertexAtoms v).rank_of_atoms (w.shape.vertexAtoms v).mirror
        ((w.shape.vertexAtoms v).mirror_atoms ⟨p,none⟩).symm))=w.vertexFrames v p := by
  apply (w.shape.vertexAtoms v).reframe_seam (w.shape.vertexAtoms v).mirror
    (w.vertexBases v) (w.mirrorVertexBases T v) p ((w.shape.atomicBand.kind v).mirrorPort p)
    ((w.shape.atomicBand.kind v).mirrorChild p)
    ((w.shape.vertexAtoms v).mirror_atoms ⟨p,none⟩).symm
    (fun a => ((w.shape.vertexAtoms v).mirror_atoms ⟨p,some a⟩).symm)
  · exact w.mirror_basis T v ⟨p,none⟩ (w.transverse_parent_color v p hin hout)
  · intro a
    exact w.mirror_basis T v ⟨p,some a⟩ (w.child_color_ne v p a)

end IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
end

end OAI
end

theorem solution : type_of% @OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.transverse_frame_seam_oai := @OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.transverse_frame_seam_oai
