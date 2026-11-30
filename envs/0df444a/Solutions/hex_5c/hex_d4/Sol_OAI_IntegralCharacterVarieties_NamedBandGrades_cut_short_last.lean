-- Prove2me | solution 1 for OAI.IntegralCharacterVarieties.NamedBandGrades.cut_short_last
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T18:22:44.202552+00:00
-- url     : https://prove2.me/submissions/3e10b954-c0b2-485a-9db8-395a47457241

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
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_VertexGauge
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

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_GradeMaps
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades
open scoped Classical
variable {R V α β : Type*} [CommRing R] [AddCommGroup V] [Module R V]

lemma grade_sumGrades (a : α → ℕ) (b : β → ℕ)
    (q : (k : ℕ) → ({i // a i=k} → R) ≃ₗ[R] ({i // b i=k} → R)) (k : ℕ) (v : α → R) :
    coordinateGrade R b k (sumGrades a b q v)=q k (coordinateGrade R a k v) := by
  ext i
  rcases i with ⟨i,hi⟩
  subst k
  rfl

lemma prefix_sumGrades (a : α → ℕ) (b : β → ℕ)
    (q : (k : ℕ) → ({i // a i=k} → R) ≃ₗ[R] ({i // b i=k} → R)) (k : ℕ) :
    (coordinatePrefix R a k).map (sumGrades a b q).toLinearMap=coordinatePrefix R b k := by
  have hh (a : α → ℕ) (b : β → ℕ)
      (q : (k : ℕ) → ({i // a i=k} → R) ≃ₗ[R] ({i // b i=k} → R))
      (v : α → R) (hv : v∈coordinatePrefix R a k) :
      sumGrades a b q v∈coordinatePrefix R b k := by
    intro i hi
    have hz : coordinateGrade R a (b i) v=0 := by
      ext j
      exact hv j.val (j.property.symm ▸ hi)
    have he := congrFun (grade_sumGrades a b q (b i) v) ⟨i,rfl⟩
    rw [hz,map_zero] at he
    exact he
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact hh a b q v hv
  · intro v hv
    let w := sumGrades b a (fun k => (q k).symm) v
    have hw : w∈coordinatePrefix R a k := by
      intro i hi
      have hz : coordinateGrade R b (a i) v=0 := by
        ext j
        exact hv j.val (j.property.symm ▸ hi)
      have he := congrFun (grade_sumGrades b a (fun k => (q k).symm) (a i) v) ⟨i,rfl⟩
      rw [hz,map_zero] at he
      exact he
    refine ⟨w,hw,?_⟩
    ext i
    have he := congrFun (grade_sumGrades a b q (b i) w) ⟨i,rfl⟩
    rw [show coordinateGrade R a (b i) w=(q (b i)).symm (coordinateGrade R b (b i) v) from
      grade_sumGrades b a (fun k => (q k).symm) (b i) v,
      LinearEquiv.apply_symm_apply] at he
    exact he

lemma sumGrades_symm (a : α → ℕ) (b : β → ℕ)
    (q : (k : ℕ) → ({i // a i=k} → R) ≃ₗ[R] ({i // b i=k} → R)) :
    (sumGrades a b q).symm=sumGrades b a (fun k => (q k).symm) := by
  ext v i
  rfl

/-- Convert named grade maps to full seam frames by a block-diagonal correction over the coefficient
ring. -/
theorem namedFrame_holds (a : α → ℕ) (b : β → ℕ)
    (e : (α → R) ≃ₗ[R] V) (f : (β → R) ≃ₗ[R] V)
    (q : (k : ℕ) → ({i // a i=k} → R) ≃ₗ[R] ({i // b i=k} → R))
    (hp : ∀ k,framedPrefix a e k=framedPrefix b f k)
    (hg : ∀ k v,v∈framedPrefix a e (k+1) → q k (framedGrade a e k v)=framedGrade b f k v) :
    SameFramedFlag b ((sumGrades a b q).symm.trans e) f := by
  have hp' (k : ℕ) : framedPrefix b ((sumGrades a b q).symm.trans e) k=framedPrefix a e k := by
    change (coordinatePrefix R b k).map (e.toLinearMap.comp (sumGrades a b q).symm.toLinearMap)=_
    rw [Submodule.map_comp,sumGrades_symm,prefix_sumGrades]
    rfl
  refine ⟨fun k => (hp' k).trans (hp k),?_⟩
  intro k v hv
  rw [hp'] at hv
  change coordinateGrade R b k (sumGrades a b q (e.symm v))=framedGrade b f k v
  rw [grade_sumGrades]
  exact hg k v hv
end IntegralCharacterVarieties.NamedBandGrades
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_Endpoints
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.MatrixIso.block_symm _root_.OAI.IntegralCharacterVarieties.MatrixIso.symm_symm_eq _root_.OAI.IntegralCharacterVarieties.MatrixIso.trans_symm_eq _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_block _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_inv _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_mul _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_toUnit _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.bandCut_fin_transport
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

lemma basis_at_color (v : Fin (w.shape.atomicBand.length+1))
    (p : (w.shape.atomicBand.kind v).table.Port)
    (a : Option ((w.shape.atomicBand.kind v).table.Child p))
    (c : Option (Secondary n n)) (hc : (w.shape.atomicBand.decoration v).color ⟨p,a⟩=c)
    (hr : (w.shape.vertexAtoms v).rank ⟨p,a⟩=freshRank r w.shape.secondaryRank c) :
    ((w.vertexBases v).basis p a).reindex (finCongr hr).symm (finCongr hr).symm=w.colorGauge c := by
  have hh := MatrixIso.finite_basis_transport (freshRank r w.shape.secondaryRank) w.colorGauge
    c ((w.shape.atomicBand.decoration v).color ⟨p,a⟩)
    (freshRank r w.shape.secondaryRank c) ((w.shape.vertexAtoms v).rank ⟨p,a⟩)
    rfl (w.shape.vertexAtoms_rank v ⟨p,a⟩) hc.symm hr.symm
  change (((w.colorGauge ((w.shape.atomicBand.decoration v).color ⟨p,a⟩)).reindex
    (finCongr (w.shape.vertexAtoms_rank v ⟨p,a⟩))
    (finCongr (w.shape.vertexAtoms_rank v ⟨p,a⟩))).reindex
    (finCongr hr.symm) (finCongr hr.symm))=w.colorGauge c
  simpa only [finCongr_refl,MatrixIso.reindex_refl_eq] using hh

end IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
end

noncomputable section
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R : Type*} [CommRing R]
lemma linearEquiv_block {ι : Type*} [Fintype ι] {a b : ι → Type*}
    [∀ i,Fintype (a i)] [∀ i,Fintype (b i)]
    (f : ∀ i,MatrixIso R (a i) (b i)) (x : ((i : ι) × a i) → R) (i : ι) (j : b i) :
    (block f).linearEquiv x ⟨i,j⟩=(f i).linearEquiv (fun t => x ⟨i,t⟩) j := by
  change ∑ t,Matrix.blockDiagonal' (fun i => (f i).val) ⟨i,j⟩ t*x t=_
  rw [Fintype.sum_sigma]
  simp [Matrix.blockDiagonal',MatrixIso.linearEquiv,Matrix.toLin'_apply,Matrix.mulVec,dotProduct]
end IntegralCharacterVarieties.MatrixIso
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData
open scoped Classical
variable {R A : Type} [CommRing R] [Fintype A] {k : Kind}
    (D : AtomicData k A) (G : D.localRanks.CoherentBases (R:=R))
lemma reframe_inverse (p : k.table.Port) (v : D.localRanks.Parent p → R)
    (c : k.table.Child p) (i : Fin (D.rank ⟨p,some c⟩)) :
    (G.reframe D.frame p).linearEquiv.symm v ⟨c,i⟩=
      (G.basis p (some c)).linearEquiv
        (fun j => (G.basis p none).linearEquiv.symm v (D.portEquiv p ⟨c,j⟩)) i := by
  rw [LocalRanks.CoherentBases.reframe,MatrixIso.linearEquiv_trans_symm_apply,
    MatrixIso.linearEquiv_trans_symm_apply]
  change (MatrixIso.block (fun a => G.basis p (some a))).linearEquiv _ ⟨c,i⟩=_
  refine (MatrixIso.linearEquiv_block (fun a => G.basis p (some a))
    ((D.frame p).linearEquiv.symm ((G.basis p none).linearEquiv.symm v)) c i).trans ?_
  apply congrArg (fun x => (G.basis p (some c)).linearEquiv x i)
  funext j
  exact MatrixIso.linearEquiv_congr_symm_apply _ _ _
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData
end

noncomputable section
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical
variable {R : Type} [CommRing R] {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
lemma linearEquiv_reindex_symm (f : MatrixIso R α β) (a : γ ≃ α) (b : δ ≃ β)
    (x : δ → R) (j : γ) :
    (f.reindex a b).linearEquiv.symm x j=f.linearEquiv.symm (fun i => x (b.symm i)) (a j) :=
  linearEquiv_reindex f.symm b a x j
end IntegralCharacterVarieties.MatrixIso
namespace IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
open scoped Classical
open TwoFlagBand OccurrenceIncidence VertexTable
variable {K : Type} [Field K] {n r : ℕ} {s : Fin n → ℕ}
    {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)

lemma fiberEnum_atom (v : Fin (w.shape.atomicBand.length+1)) (z)
    (c : Option (Secondary n n)) (hc : (w.shape.atomicBand.decoration v).color z=c)
    (hr : (w.shape.vertexAtoms v).rank z=freshRank r w.shape.secondaryRank c)
    (i : Fin ((w.shape.vertexAtoms v).rank z)) :
    ((w.fiberEnum c).symm (finCongr hr i)).val=(w.shape.vertexAtoms v).atom z i := by
  subst c
  change ((Fintype.equivFin _).symm
    ((finCongr (w.shape.card_facetAtoms _)).symm (finCongr hr i))).val=_
  rfl

lemma parentGauge_inverse (v : Fin r → K) (i : Fin r) :
    w.parentGauge.symm v i=w.frame.symm v ((w.fiberEnum none).symm i).val := rfl

end IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
end

noncomputable section
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical
variable {R : Type} [CommRing R] {α β : Type} [Fintype α] [Fintype β]
lemma apply_of_reindex (u : MatrixIso R α α) (v : MatrixIso R β β) (e : α ≃ β)
    (h : u.reindex e.symm e.symm=v) (x : α → R) (i : α) :
    u.linearEquiv x i=v.linearEquiv (fun j => x (e.symm j)) (e i) := by
  have hh := congrArg (fun M : MatrixIso R β β =>
    M.linearEquiv (fun j => x (e.symm j)) (e i)) h
  simpa only [linearEquiv_reindex,Equiv.symm_symm,Equiv.symm_apply_apply] using hh
lemma symm_apply_of_reindex (u : MatrixIso R α α) (v : MatrixIso R β β) (e : α ≃ β)
    (h : u.reindex e.symm e.symm=v) (x : α → R) (i : α) :
    u.linearEquiv.symm x i=v.linearEquiv.symm (fun j => x (e.symm j)) (e i) := by
  have hh := congrArg (fun M : MatrixIso R β β =>
    M.linearEquiv.symm (fun j => x (e.symm j)) (e i)) h
  simpa only [linearEquiv_reindex_symm,Equiv.symm_symm,Equiv.symm_apply_apply] using hh
end IntegralCharacterVarieties.MatrixIso
end

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
open scoped Classical
open TwoFlagBand OccurrenceIncidence VertexTable
variable {K : Type} [Field K] {n r : ℕ} {s : Fin n → ℕ}
    {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)

lemma colGauge_apply (i : Fin n) (v : Fin (w.shape.secondaryRank (.col i)) → K) (j : Fin (s i)) :
    w.colGauge i v (finCongr (w.colRanks i) j)=
      w.col i.val (fun a => v (w.fiberEnum (some (.col i)) ((w.colFiberEquiv i).symm a)))
        ⟨⟨i,j⟩,rfl⟩ := by
  change w.col i.val (fun a => v (w.fiberEnum (some (.col i)) ((w.colFiberEquiv i).symm a)))
    ((sigmaGradeEquiv s i).symm ((finCongr (w.colRanks i)).symm (finCongr (w.colRanks i) j)))=_
  rw [Equiv.symm_apply_apply]
  rfl
end IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
end

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
open scoped Classical
open TwoFlagBand OccurrenceIncidence VertexTable
variable {K : Type} [Field K] {n r : ℕ} {s : Fin n → ℕ}
    {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)
lemma last_parent_inverse (v : Fin r → K)
    (j : Fin ((w.shape.vertexAtoms (Fin.last w.shape.atomicBand.length)).rank ⟨(w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output,none⟩)) :
    ((w.vertexBases (Fin.last w.shape.atomicBand.length)).basis (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output none).linearEquiv.symm
      (fun j => v (finCongr w.lastParent_rank j)) j=
      w.frame.symm v ((w.shape.vertexAtoms (Fin.last w.shape.atomicBand.length)).atom ⟨(w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output,none⟩ j) := by
  erw [MatrixIso.symm_apply_of_reindex _ _ (finCongr w.lastParent_rank)
    (w.basis_at_color (Fin.last w.shape.atomicBand.length) _ none none w.shape.atomicBand.output_parent w.lastParent_rank)]
  simp only [Equiv.apply_symm_apply,colorGauge]
  erw [MatrixIso.linearEquiv_ofLinearEquiv]
  change w.parentGauge.symm v (finCongr w.lastParent_rank j)=_
  rw [w.parentGauge_inverse]
  exact congrArg (w.frame.symm v)
    (w.fiberEnum_atom (Fin.last w.shape.atomicBand.length) _ none w.shape.atomicBand.output_parent w.lastParent_rank j)

lemma last_frame_inverse (v : Fin r → K)
    (c : (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).table.Child (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output)
    (i : Fin ((w.shape.vertexAtoms (Fin.last w.shape.atomicBand.length)).rank ⟨(w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output,some c⟩)) :
    w.lastFrame.symm v (w.lastColumns ⟨c,i⟩)=
      w.col (w.lastChild c).val
        (fun a => w.frame.symm v a.val)
        ⟨w.lastColumns ⟨c,i⟩,rfl⟩ := by
  change ((w.vertexFrames (Fin.last w.shape.atomicBand.length) _).reindex _ _).linearEquiv.symm v _=_
  erw [MatrixIso.linearEquiv_reindex_symm,Equiv.symm_apply_apply]
  change ((w.vertexBases (Fin.last w.shape.atomicBand.length)).reframe (w.shape.vertexAtoms (Fin.last w.shape.atomicBand.length)).frame _).linearEquiv.symm _ ⟨c,i⟩=_
  erw [AtomicData.reframe_inverse]
  have hin (j) := w.last_parent_inverse v ((w.shape.vertexAtoms (Fin.last w.shape.atomicBand.length)).portEquiv _ ⟨c,j⟩)
  have hf : (fun j => ((w.vertexBases (Fin.last w.shape.atomicBand.length)).basis (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output none).linearEquiv.symm
    (fun j => v (finCongr w.lastParent_rank j)) ((w.shape.vertexAtoms (Fin.last w.shape.atomicBand.length)).portEquiv _ ⟨c,j⟩))=
    (fun j => w.frame.symm v ((w.shape.vertexAtoms (Fin.last w.shape.atomicBand.length)).atom ⟨(w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output,some c⟩ j)) := by
    funext j
    exact (hin j).trans (congrArg (w.frame.symm v) ((w.shape.vertexAtoms (Fin.last w.shape.atomicBand.length)).atom_port _ ⟨c,j⟩))
  erw [hf]
  erw [MatrixIso.apply_of_reindex _ _ (finCongr
    ((w.shape.vertexAtoms_rank (Fin.last w.shape.atomicBand.length) _).trans (congrArg (freshRank r w.shape.secondaryRank)
      (w.lastChild_color c))))
    (w.basis_at_color (Fin.last w.shape.atomicBand.length) _ (some c) (some (.col (w.lastChild c))) (w.lastChild_color c) _)]
  change (MatrixIso.ofLinearEquiv (w.colGauge (w.lastChild c))).linearEquiv _ _=_
  erw [MatrixIso.linearEquiv_ofLinearEquiv]
  rw [show (finCongr ((w.shape.vertexAtoms_rank (Fin.last w.shape.atomicBand.length) _).trans
      (congrArg (freshRank r w.shape.secondaryRank) (w.lastChild_color c))) i)=
    finCongr (w.colRanks (w.lastChild c)) (finCongr (w.lastChild_rank c) i) from rfl]
  erw [w.colGauge_apply]
  apply congrArg (fun z => w.col (w.lastChild c).val z ⟨w.lastColumns ⟨c,i⟩,rfl⟩)
  funext a
  apply congrArg (w.frame.symm v)
  have hh := w.fiberEnum_atom (Fin.last w.shape.atomicBand.length) ⟨(w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output,some c⟩
    (some (.col (w.lastChild c))) (w.lastChild_color c)
    ((w.shape.vertexAtoms_rank (Fin.last w.shape.atomicBand.length) _).trans (congrArg (freshRank r w.shape.secondaryRank)
      (w.lastChild_color c)))
    ((finCongr ((w.shape.vertexAtoms_rank (Fin.last w.shape.atomicBand.length) _).trans (congrArg (freshRank r w.shape.secondaryRank)
      (w.lastChild_color c)))).symm
        (w.fiberEnum (some (.col (w.lastChild c))) ((w.colFiberEquiv (w.lastChild c)).symm a)))
  simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply] at hh
  exact hh.symm

lemma lastFrame_eq : w.lastFrame=
    (sumGrades (colGrade w.shape) (fun i : (i : Fin n) × Fin (s i) => i.1.val) w.col).symm.trans w.frame := by
  have he : w.lastFrame.symm=
      ((sumGrades (colGrade w.shape) (fun i : (i : Fin n) × Fin (s i) => i.1.val) w.col).symm.trans w.frame).symm := by
    ext v j
    obtain ⟨⟨c,i⟩,rfl⟩ := w.lastColumns.surjective j
    exact w.last_frame_inverse v c i
  exact congrArg LinearEquiv.symm he

/-- The last gallery frame preserves the named quotient maps of the original frame. -/
theorem lastFrame_holds : SameFramedFlag (fun i : (i : Fin n) × Fin (s i) => i.1.val)
    w.lastFrame h := by
  rw [w.lastFrame_eq]
  exact namedFrame_holds _ _ w.frame h w.col w.colPrefix w.colNamed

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
namespace IntegralCharacterVarieties
variable {R V W α : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] {a : α → ℕ}
namespace SameFramedFlag
variable {f g h : (α → R) ≃ₗ[R] V}
lemma trans (hf : SameFramedFlag a f g) (hg : SameFramedFlag a g h) : SameFramedFlag a f h := by
  refine ⟨fun k => (hf.1 k).trans (hg.1 k),?_⟩
  intro k v hv
  exact (hf.2 k v hv).trans (hg.2 k v ((hf.1 (k+1)) ▸ hv))
/-- Parent transport preserves the named grade maps. -/
lemma postcompose (hf : SameFramedFlag a f g) (e : V ≃ₗ[R] W) :
    SameFramedFlag a (f.trans e) (g.trans e) := by
  constructor
  · intro k
    change (coordinatePrefix R a k).map (e.toLinearMap.comp f.toLinearMap)=
      (coordinatePrefix R a k).map (e.toLinearMap.comp g.toLinearMap)
    rw [Submodule.map_comp,Submodule.map_comp]
    exact congrArg (fun U : Submodule R V => U.map e.toLinearMap) (hf.1 k)
  · intro k v hv
    change v∈(coordinatePrefix R a (k+1)).map (e.toLinearMap.comp f.toLinearMap) at hv
    rw [Submodule.map_comp] at hv
    rcases hv with ⟨u,hu,rfl⟩
    change coordinateGrade R a k (f.symm (e.symm (e u)))=
      coordinateGrade R a k (g.symm (e.symm (e u)))
    rw [LinearEquiv.symm_apply_apply]
    exact hf.2 k u hu
end SameFramedFlag
end IntegralCharacterVarieties
end

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades
open scoped Classical
variable {K : Type} [Field K] {n r : ℕ} (s : Fin n → ℕ)
variable (f g : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K))
    (P J : (Fin r → K) ≃ₗ[K] (Fin r → K))
    (T : MatrixIso K (Fin r) (Fin r))
    (U : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (((i : Fin n) × Fin (s i)) → K))
variable (w : IdentifiedBand s f ((f.trans P).trans J.symm))

/-- The original child transports remain on the positive port, while the last frame is transported
by the cut handle coordinate J. -/
lemma cut_short_last_oai (hold : SameFramedFlag (fun i : ((i : Fin n) × Fin (s i)) => i.1.val) (f.trans P) (U.trans g)) :
    SameFramedFlag (fun i : ((i : Fin n) × Fin (s i)) => i.1.val) (w.lastFrame.trans J) (U.trans g) := by
  have hh := w.lastFrame_holds.postcompose J
  have he : ((f.trans P).trans J.symm).trans J=f.trans P := by ext v i; simp
  rw [he] at hh
  exact hh.trans hold

end IntegralCharacterVarieties.NamedBandGrades
end

end OAI
end

theorem solution : type_of% @OAI.IntegralCharacterVarieties.NamedBandGrades.cut_short_last_oai := @OAI.IntegralCharacterVarieties.NamedBandGrades.cut_short_last_oai
