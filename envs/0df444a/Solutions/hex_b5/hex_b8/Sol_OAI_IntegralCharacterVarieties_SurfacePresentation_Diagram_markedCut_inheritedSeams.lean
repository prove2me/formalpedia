-- Prove2me | solution 1 for OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_inheritedSeams
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T18:25:57.463135+00:00
-- url     : https://prove2.me/submissions/b1b98b29-b333-43ef-88ef-dda28c633c4c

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
import Definitions.hex_0d.hex_ec.Def_OAICharVarSeams006
import Definitions.hex_b5.hex_e7.Def_OAICharVarSeams007
import Definitions.hex_6e.hex_05.Def_OAICharVarSeams008
import Definitions.hex_28.hex_e9.Def_OAICharVarSeams009
import Definitions.hex_10.hex_5d.Def_OAIQ529CVS003
import Definitions.hex_fd.hex_a6.Def_OAIQ529CVS005
import Definitions.hex_1a.hex_23.Def_OAIQ529CVS006
import Definitions.hex_9a.hex_9b.Def_OAIQ529CVS009
import Theorems.hex_ce.hex_37.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_cutInheritedSeamColumns_coordinates
import Theorems.hex_3d.hex_d7.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_cutInheritedSeamColumns_grade
import Theorems.hex_8c.hex_60.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_frameValues_coordinates

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_Flags
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.NamedBandGrades.grade_section _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.bandCut_fin_transport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Split flags and their matrix equations, following *Integral points on character varieties of curves*. -/

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties
open scoped Classical Matrix

lemma filteredMatrixStabilizer_iff {R : Type*} [CommRing R] {α β : Type*}
    [Fintype β] (a : α → ℕ) (b : β → ℕ) (M : Matrix α β R) :
    M ∈ filteredMatrixStabilizer a b ↔
      ∀ k q, q ∈ coordinatePrefix R b (k+1) →
        M *ᵥ q ∈ coordinatePrefix R a k := by
  constructor
  · intro hM k q hq i hi
    apply Finset.sum_eq_zero
    intro j _
    change M i j * q j = 0
    by_cases h : b j ≤ a i
    · rw [hM i j h,zero_mul]
    · rw [hq j (by omega),mul_zero]
  · intro hM i j hij
    have hq : Pi.single j (1:R) ∈ coordinatePrefix R b (b j+1) := by
      intro t ht
      have hne : t ≠ j := by intro H; subst t; omega
      exact Pi.single_eq_of_ne hne _
    have H := hM (b j) (Pi.single j 1) hq i hij
    simpa [Matrix.mulVec_single,Matrix.col] using H


end IntegralCharacterVarieties
namespace IntegralCharacterVarieties
open scoped Classical
variable {R : Type*} [CommRing R] {α : Type*} (a : α → ℕ)

/-- The strict-upper criterion is valid over every full coefficient ring. -/
theorem sameCoordinateFlag_iff_lowering (e : (α → R) ≃ₗ[R] (α → R)) :
    SameCoordinateFlag a e ↔ ∀ k v, v ∈ coordinatePrefix R a (k+1) →
      e v-v ∈ coordinatePrefix R a k := by
  constructor
  · rintro ⟨hF,hG⟩ k v hv i hi
    have hev : e v ∈ coordinatePrefix R a (k+1) := by
      rw [← hF (k+1)]
      exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩
    change e v i-v i=0
    by_cases he : a i=k
    · have hg := congrFun (hG k v hv) ⟨i,he⟩
      exact sub_eq_zero.mpr hg
    · have hki : k+1 ≤ a i := by omega
      rw [hev i hki,hv i hki,sub_self]
  · intro h
    have hforward : ∀ k v, v ∈ coordinatePrefix R a k → e v ∈ coordinatePrefix R a k := by
      intro k v hv
      cases k with
      | zero =>
        rw [prefix_zero_eq_bot] at hv ⊢
        have hv0 : v=0 := hv
        simp only [hv0,map_zero,Submodule.mem_bot]
      | succ k =>
        have hh := h k v hv
        have hh' := prefix_mono a (Nat.le_succ k) hh
        simpa only [sub_add_cancel] using (coordinatePrefix R a (k+1)).add_mem hh' hv
    constructor
    · intro k
      induction k with
      | zero => simp [prefix_zero_eq_bot]
      | succ k ih =>
        apply le_antisymm
        · rintro _ ⟨v,hv,rfl⟩
          exact hforward (k+1) v hv
        · intro v hv
          have hd := h k v hv
          rw [← ih] at hd
          rcases Submodule.mem_map.mp hd with ⟨u,hu,heu⟩
          apply Submodule.mem_map.mpr
          refine ⟨v-u,(coordinatePrefix R a (k+1)).sub_mem hv (prefix_mono a (Nat.le_succ k) hu),?_⟩
          simp only [map_sub]
          change e v-e u=v
          change e u=e v-v at heu
          rw [heu]
          abel
    · intro k v hv
      ext i
      have hh := h k v hv i.val (le_of_eq i.property.symm)
      exact sub_eq_zero.mp hh

variable {V : Type*} [AddCommGroup V] [Module R V]

lemma sameFramedFlag_iff (e f : (α → R) ≃ₗ[R] V) :
    SameFramedFlag a e f ↔ SameCoordinateFlag a (e.trans f.symm) := by
  constructor
  · rintro ⟨hF,hG⟩
    constructor
    · intro k
      apply le_antisymm
      · rintro _ ⟨v,hv,rfl⟩
        have he : e v ∈ framedPrefix a e k := Submodule.mem_map.mpr ⟨v,hv,rfl⟩
        rw [hF k] at he
        rcases Submodule.mem_map.mp he with ⟨w,hw,hew⟩
        change f.symm (e v) ∈ coordinatePrefix R a k
        change f w=e v at hew
        rw [← hew,LinearEquiv.symm_apply_apply]
        exact hw
      · intro v hv
        have hf : f v ∈ framedPrefix a f k := Submodule.mem_map.mpr ⟨v,hv,rfl⟩
        rw [← hF k] at hf
        rcases Submodule.mem_map.mp hf with ⟨w,hw,hew⟩
        apply Submodule.mem_map.mpr
        refine ⟨w,hw,?_⟩
        change f.symm (e w)=v
        change e w=f v at hew
        rw [hew,LinearEquiv.symm_apply_apply]
    · intro k v hv
      have hg := hG k (e v) (Submodule.mem_map.mpr ⟨v,hv,rfl⟩)
      simpa only [framedGrade,LinearMap.comp_apply,LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply] using hg.symm
  · rintro ⟨hF,hG⟩
    constructor
    · intro k
      apply le_antisymm
      · rintro _ ⟨v,hv,rfl⟩
        have hh : (e.trans f.symm) v ∈ coordinatePrefix R a k := by
          rw [← hF k]
          exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩
        exact Submodule.mem_map.mpr ⟨(e.trans f.symm) v,hh,by simp⟩
      · rintro _ ⟨v,hv,rfl⟩
        rw [← hF k] at hv
        rcases Submodule.mem_map.mp hv with ⟨w,hw,hew⟩
        exact Submodule.mem_map.mpr ⟨w,hw,by simpa only [LinearEquiv.coe_coe,
          LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply] using congrArg f hew⟩
    · rintro k _ ⟨v,hv,rfl⟩
      simpa only [framedGrade,LinearMap.comp_apply,LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply] using (hG k v hv).symm

end IntegralCharacterVarieties
open scoped Classical Matrix

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_SurfacePresentation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties
open scoped Classical Matrix

namespace MatrixIso
variable {R : Type*} [CommRing R]
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Identified-flag equality, in matrix coordinates without equating or forgetting any of its named fibers. -/
theorem sameFramedFlag_iff (a : α → ℕ) (x y : MatrixIso R α β) :
    SameFramedFlag a x.linearEquiv y.linearEquiv ↔
      ∀ i j, a j ≤ a i → (y.inv*x.val) i j=(1 : Matrix α α R) i j := by
  rw [IntegralCharacterVarieties.sameFramedFlag_iff,sameCoordinateFlag_iff_lowering]
  have hM := filteredMatrixStabilizer_iff a a (y.inv*x.val-1)
  have hact : ∀ v : α → R,
      (y.inv*x.val-1) *ᵥ v=(x.linearEquiv.trans y.linearEquiv.symm) v-v := by
    intro v
    rw [Matrix.sub_mulVec,Matrix.one_mulVec]
    congr 1
    exact (Matrix.mulVec_mulVec _ _ _).symm
  simp only [hact] at hM
  rw [← hM]
  change (∀ i j, a j ≤ a i → (y.inv*x.val) i j-(1 : Matrix α α R) i j=0) ↔ _
  simp only [sub_eq_zero]

end MatrixIso
end IntegralCharacterVarieties

namespace IntegralCharacterVarieties
open scoped Classical Matrix

attribute [instance] FlagComparison.sourceFinite FlagComparison.targetFinite

end IntegralCharacterVarieties

end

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

end IntegralCharacterVarieties.MatrixExpression

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_NamedSeams
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R α β α' β' : Type*} [CommRing R] [Fintype α] [Fintype β]
  [Fintype α'] [Fintype β']
lemma sameFramedFlag_reindex (a : α → ℕ) (x y : MatrixIso R α β)
    (e : α' ≃ α) (f : β' ≃ β)
    (h : SameFramedFlag a x.linearEquiv y.linearEquiv) :
    SameFramedFlag (fun i => a (e i)) (x.reindex e f).linearEquiv (y.reindex e f).linearEquiv := by
  rw [sameFramedFlag_iff] at h ⊢
  intro i j hij
  change (y.inv.submatrix e f * x.val.submatrix f e) i j = _
  rw [Matrix.submatrix_mul_equiv]
  change (y.inv*x.val) (e i) (e j)=_
  rw [h (e i) (e j) hij]
  exact congrFun (congrFun (Matrix.submatrix_one_equiv e) i) j
end IntegralCharacterVarieties.MatrixIso
end

noncomputable section
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R α β α' β' : Type*} [CommRing R] [Fintype α] [Fintype β]
  [Fintype α'] [Fintype β']
lemma sameFramedFlag_reindex_iff (a : α → ℕ) (x y : MatrixIso R α β)
    (e : α' ≃ α) (f : β' ≃ β) :
    SameFramedFlag (fun i => a (e i)) (x.reindex e f).linearEquiv
      (y.reindex e f).linearEquiv ↔ SameFramedFlag a x.linearEquiv y.linearEquiv := by
  constructor
  · intro h
    rw [sameFramedFlag_iff] at h ⊢
    intro i j hij
    have hh := h (e.symm i) (e.symm j) (by simpa only [Equiv.apply_symm_apply] using hij)
    change (y.inv.submatrix e f * x.val.submatrix f e) (e.symm i) (e.symm j)=_ at hh
    rw [Matrix.submatrix_mul_equiv] at hh
    simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply,
      Matrix.one_apply,Equiv.symm_apply_eq,Equiv.apply_symm_apply] using hh
  · exact sameFramedFlag_reindex a x y e f
end IntegralCharacterVarieties.MatrixIso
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
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R α β α' β' : Type*} [CommRing R] [Fintype α] [Fintype β]
    [Fintype α'] [Fintype β']
lemma sameFramedFlag_of_coordinates (a : α → ℕ) (x y : MatrixIso R α β)
    (e : α' ≃ α) (f : β' ≃ β) (a' : α' → ℕ)
    (x' y' : (α' → R) ≃ₗ[R] (β' → R))
    (ha : ∀ i,a (e i)=a' i)
    (hx : (x.reindex e f).linearEquiv=x')
    (hy : (y.reindex e f).linearEquiv=y')
    (hh : SameFramedFlag a' x' y') :
    SameFramedFlag a x.linearEquiv y.linearEquiv := by
  apply (sameFramedFlag_reindex_iff a x y e f).mp
  rw [hx,hy,show (fun i=>a (e i))=a' from funext ha]
  exact hh
end IntegralCharacterVarieties.MatrixIso
end

noncomputable section
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R α β γ : Type*} [CommRing R]
    [Fintype α] [Fintype β] [Fintype γ]
lemma linearEquiv_trans_eq (x : MatrixIso R α β) (y : MatrixIso R β γ) :
    (x.trans y).linearEquiv=x.linearEquiv.trans y.linearEquiv := by
  ext v i
  exact congrFun (linearEquiv_trans_apply x y v) i
end IntegralCharacterVarieties.MatrixIso
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression HomTransport
variable {F S V R K : Type} {arity : S → ℕ} [CommRing R] [Field K]
    (D : Diagram F S V arity) (s : S) (φ : R →+* K)
    (g : (e : D.Generator) →
      (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) K)ˣ)
    {α β : Type*} [Fintype α] [Fintype β]
/-- Reindex all four factors of a seam into common coordinates, including the parent and child
transports. -/
lemma seamHolds_of_coordinates
    (e : α ≃ Fin (D.seamDim s)) (f : β ≃ Fin (D.seamDim s))
    (a : α → ℕ) (x y : (α → K) ≃ₗ[K] (β → K))
    (p : (β → K) ≃ₗ[K] (β → K)) (u : (α → K) ≃ₗ[K] (α → K))
    (ha : ∀ i,D.seamGrade s (e i)=a i)
    (hx : ((MatrixIso.unit (g (.frame s false))).reindex e f).linearEquiv=x)
    (hy : ((MatrixIso.unit (g (.frame s true))).reindex e f).linearEquiv=y)
    (hp : ((MatrixIso.unit ((D.parentWord s).eval φ g)).reindex f f).linearEquiv=p)
    (hu : ((MatrixIso.unit ((Term.block (D.childDim s)
      (fun j => Term.inv (D.childWord s j))).eval φ g)).reindex e e).linearEquiv=u)
    (hh : SameFramedFlag a (x.trans p) (u.trans y)) :
    SameFramedFlag (D.seamGrade s)
      (matrixUnitEquiv ((D.seamLeft s).eval φ g))
      (matrixUnitEquiv ((D.seamRight s).eval φ g)) := by
  apply MatrixIso.sameFramedFlag_of_coordinates (D.seamGrade s)
    (MatrixIso.unit ((D.seamLeft s).eval φ g))
    (MatrixIso.unit ((D.seamRight s).eval φ g)) e f a (x.trans p) (u.trans y) ha
  · simp only [seamLeft, Term.eval, frameWord]
    erw [MatrixIso.unit_mul, MatrixIso.reindex_trans _ _ e f f,
      MatrixIso.linearEquiv_trans_eq, hx, hp]
  · simp only [seamRight, Term.eval, frameWord]
    erw [MatrixIso.unit_mul, MatrixIso.reindex_trans _ _ e e f,
      MatrixIso.linearEquiv_trans_eq, hy]
    exact congrArg (fun z => z.trans y) hu
  · exact hh

/-- Transport of the parent word over its coefficient ring. -/
lemma parentWord_coordinates {n : ℕ}
    (h : D.rank (D.ports.facet ⟨s,none⟩)=n)
    (p : (Matrix (Fin n) (Fin n) K)ˣ)
    (hp : rebaseUnit h (g (.side ⟨s,none⟩))=p)
    (f : Fin n ≃ Fin (D.seamDim s))
    (hf : f=finCongr (h.symm.trans (D.seamRank s))) :
    ((MatrixIso.unit ((D.parentWord s).eval φ g)).reindex f f).linearEquiv=
      (MatrixIso.unit p).linearEquiv := by
  rw [hf]
  unfold parentWord
  erw [Term.eval_cast_unit φ g (D.seamRank s)]
  simp only [sideWord,Term.eval]
  erw [rebaseUnit_iso,MatrixIso.reindex_reindex_eq]
  have he : (finCongr (h.symm.trans (D.seamRank s))).trans
      (finCongr (D.seamRank s).symm)=finCongr h.symm := by
    ext i
    rfl
  erw [he,←rebaseUnit_iso h, hp]

/-- A block child inverse preserves named fibers under a child-index identification over the
coefficient ring. -/
lemma childWord_coordinates {m : ℕ} (d : Fin m → ℕ)
    (c : Fin m ≃ Fin (arity s))
    (hc : ∀ i,d i=D.childDim s (c i))
    (old : (i : Fin m) → (Matrix (Fin (d i)) (Fin (d i)) K)ˣ)
    (ho : ∀ i,rebaseUnit (hc i).symm (g (.side ⟨s,some (c i)⟩))=old i)
    (e : ((i : Fin m) × Fin (d i)) ≃ Fin (D.seamDim s))
    (he : e=(Equiv.sigmaCongr c (fun i=>finCongr (hc i))).trans
      (blockIndex (D.childDim s)).symm) :
    ((MatrixIso.unit ((Term.block (D.childDim s)
      (fun j => Term.inv (D.childWord s j))).eval φ g)).reindex e e).linearEquiv=
      (MatrixIso.block (fun i=>MatrixIso.unit (old i)⁻¹)).linearEquiv := by
  simp only [Term.eval,childWord,sideWord]
  erw [MatrixIso.unit_block,MatrixIso.reindex_reindex_eq,he]
  have he' : ((Equiv.sigmaCongr c (fun i=>finCongr (hc i))).trans
      (blockIndex (D.childDim s)).symm).trans (blockIndex (D.childDim s))=
      Equiv.sigmaCongr c (fun i=>finCongr (hc i)) := by
    rw [Equiv.trans_assoc,Equiv.symm_trans_self,Equiv.trans_refl]
  erw [he',MatrixIso.block_reindex_sigma]
  have hb (i : Fin m) : (MatrixIso.unit (g (.side ⟨s,some (c i)⟩))⁻¹).reindex
      (finCongr (hc i)) (finCongr (hc i))=MatrixIso.unit (old i)⁻¹ := by
    have hh := congrArg (fun z => MatrixIso.unit z⁻¹) (ho i)
    erw [←map_inv,rebaseUnit_iso] at hh
    convert! hh using 1
    all_goals try with_reducible_and_instances rfl
  convert! congrArg (fun B : (i : Fin m) → MatrixIso K (Fin (d i)) (Fin (d i)) =>
    (MatrixIso.block B).linearEquiv) (funext hb) using 1
  all_goals try with_reducible_and_instances rfl

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_LocalFrames
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks
open scoped Classical Matrix
variable {R : Type} [CommRing R] {k : Kind} {d e : LocalRanks k}
lemma transportFrames_reindex (h : d=e)
    (f : (p : k.table.Port) → MatrixIso R (d.Columns p) (d.Parent p)) (p : k.table.Port) :
    (transportFrames h f p).reindex (columnCongr h p) (parentCongr h p)=f p := by
  subst e
  have hc : columnCongr (d:=d) rfl p=Equiv.refl _ := Equiv.ext (fun _ => rfl)
  have hp : parentCongr (d:=d) rfl p=Equiv.refl _ := by ext i; rfl
  rw [hc,hp]
  exact MatrixIso.reindex_refl_eq _
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks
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
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression
variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity)
lemma portFrame_namedCoordinates
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) K)ˣ)
    (p : LocalPort V D.ports.kind) (s : S) (b : Bool)
    (ha : D.ports.attach p=(s,b)) :
    ((D.portFrame g p).reindex
      ((D.namedColumnsMatch (congrArg Prod.fst ha)).symm.trans (D.portNamedColumns p))
      (finCongr (congrArg (fun z=>D.rank (D.ports.facet ⟨z,none⟩))
        (congrArg Prod.fst ha)).symm)).linearEquiv=
      D.namedSeamFrame s (g (.frame s b)) := by
  have h1 : (D.ports.attach p).1=s := congrArg Prod.fst ha
  have h2 : (D.ports.attach p).2=b := congrArg Prod.snd ha
  subst s
  subst b
  rw [D.namedColumnsMatch_refl]
  simp only [Equiv.refl_symm,Equiv.refl_trans]
  unfold portFrame namedSeamFrame
  erw [MatrixIso.reindex_reindex_eq]
  have hc : (D.portNamedColumns p).trans (D.portColumnIndex p)=
      (blockIndex (D.childDim (D.ports.attach p).1)).symm := by
    unfold portNamedColumns portColumnIndex
    erw [←Equiv.trans_assoc,Equiv.symm_trans_self,Equiv.refl_trans]
  erw [hc,Equiv.refl_trans]
  rfl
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

lemma refinedCutSideValues_old_child (s : S) (i : Fin (arity s)) :
    D.refinedCutOldSideValues q d hp hc hc' old J Y ⟨s,some i⟩=
      old ⟨s,some i⟩ :=
  D.refinedCutSideValues_old q d hp hc hc' old J Y s (some i)

lemma refinedCutSideValues_unchanged_parent (s : S) (hs : s≠q) :
    D.refinedCutOldSideValues q d hp hc hc' old J Y ⟨s,none⟩=
      old ⟨s,none⟩ := by
  refine (D.refinedCutSideValues_old q d hp hc hc' old J Y s none).trans ?_
  simp only [cutOldSideValues,dite_eq_right hs]

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_InheritedFrames
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades
private lemma transportInheritedFrames_coordinates
    {K I J : Type} [CommRing K] [Fintype I] [Fintype J]
    {k : Kind} {d d' : LocalRanks k} (hd : d=d')
    (f : (p : k.table.Port) → MatrixIso K (d.Columns p) (d.Parent p))
    (p : k.table.Port) (e : I ≃ d.Columns p) (r : J ≃ d.Parent p) :
    ((LocalRanks.transportFrames hd f p).reindex
      (e.trans (LocalRanks.columnCongr hd p))
      (r.trans (LocalRanks.parentCongr hd p))).linearEquiv =
      ((f p).reindex e r).linearEquiv := by
  have hh := congrArg (fun z : MatrixIso K (d.Columns p) (d.Parent p) =>
      (z.reindex e r).linearEquiv) (LocalRanks.transportFrames_reindex hd f p)
  simpa only [MatrixIso.reindex_reindex_eq] using hh

variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h)
variable (s : S) (b : Bool)
local notation "oo" => D.ports.attach.symm (s,b)
local notation "ha" => D.ports.attach.apply_symm_apply (s,b)
local notation "h0" => congrArg Prod.fst (ha)
local notation "ht" => Eq.symm (D.refinedCut_old_vertexRanks q w.shape rfl w.rowRanks w.colRanks (Sigma.fst (oo)))

lemma cutInherited_frameCoordinates :
    D.CutInheritedFrameCoordinates q w s b := by
  intro g T
  convert! (transportInheritedFrames_coordinates (ht)
    (fun p => D.portFrame g ⟨(oo).1,p⟩) (oo).2
    ((D.namedColumnsMatch (h0)).symm.trans (D.portNamedColumns (oo)))
    (finCongr (congrArg (fun z => D.rank (D.ports.facet ⟨z,none⟩)) (h0))).symm).trans
      (D.portFrame_namedCoordinates g (oo) s b (ha)) using 1
  all_goals try with_reducible_and_instances rfl

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_InheritedSeams
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades
variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h) (s : S)
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks

lemma cutInheritedSeamRows_coordinates (b : Bool) (hs : s≠q) :
    D.CutInheritedSeamRowCoordinates q w s b hs := by
  change ((D.cutInheritedRows q w s b).trans
    ((C).portRowIndex ⟨.inl (D.ports.attach.symm (s,b)).1,(D.ports.attach.symm (s,b)).2⟩)).trans
    (finCongr (congrArg (C).seamDim (congrArg Prod.fst (D.cutInherited_attach q w s b hs))))=
    D.cutInheritedSeamRows q w s
  apply Equiv.ext
  intro i
  apply Fin.ext
  rfl

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades HomTransport
variable {F S V K R : Type} {arity : S → ℕ} [Field K] [CommRing R]
    (D : Diagram F S V arity) (q : S) [Finite V]
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) K)ˣ)
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h)
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))))
    (hproper : D.Proper) (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩))
    (φ : R →+* K)
    (J Y : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))) K)ˣ)
local notation "C" => D.refinedMarkedDiagram q w.shape rfl w.rowRanks w.colRanks hproper hmax
local notation "FF" => D.markedCutFrames q w hproper hmax (D.portFrame g) T
local notation "gg" => valuesFromPorts (C) (FF)
  (D.refinedCutSideValues q w.shape rfl w.rowRanks w.colRanks
    (fun a=>g (Generator.side a)) J Y)

lemma markedInherited_seamHolds :
    D.MarkedInheritedSeamFlags q g w T hproper hmax φ J Y := by
  intro handle s hs hold
  change SameFramedFlag ((C).seamGrade (D.cutOldSeam q w.shape s))
    (matrixUnitEquiv (((C).seamLeft (D.cutOldSeam q w.shape s)).eval φ ((gg) handle)))
    (matrixUnitEquiv (((C).seamRight (D.cutOldSeam q w.shape s)).eval φ ((gg) handle)))
  have hf (b : Bool) :
      ((MatrixIso.unit (((gg) handle) (.frame (D.cutOldSeam q w.shape s) b))).reindex
        (D.cutInheritedSeamColumns q w s) (D.cutInheritedSeamRows q w s)).linearEquiv=
        D.namedSeamFrame s (g (.frame s b)) := by
    exact ((C).frameValues_coordinates (FF)
      ⟨.inl (D.ports.attach.symm (s,b)).1,(D.ports.attach.symm (s,b)).2⟩
      (D.cutOldSeam q w.shape s) b (D.cutInherited_attach q w s b hs)
      (D.cutInheritedColumns q w s b) (D.cutInheritedRows q w s b)
      (D.cutInheritedSeamColumns q w s) (D.cutInheritedSeamRows q w s)
      (D.cutInheritedSeamColumns_coordinates q w s b hs)
      (D.cutInheritedSeamRows_coordinates q w s b hs)).trans
      (D.cutInherited_frameCoordinates q w s b g T)
  apply (C).seamHolds_of_coordinates (D.cutOldSeam q w.shape s) φ ((gg) handle)
    (D.cutInheritedSeamColumns q w s) (D.cutInheritedSeamRows q w s)
    (fun i : (i : Fin (arity s)) × Fin (D.childDim s i) => i.1.val)
    (D.namedSeamFrame s (g (.frame s false))) (D.namedSeamFrame s (g (.frame s true)))
    (D.namedParentLinear s g) (D.namedChildInverse s g)
  · exact D.cutInheritedSeamColumns_grade q w s
  · exact hf false
  · exact hf true
  · exact (C).parentWord_coordinates (D.cutOldSeam q w.shape s) φ ((gg) handle)
      (D.cutOldSideRank q w.shape rfl w.rowRanks w.colRanks s none) (g (.side ⟨s,none⟩))
      (D.refinedCutSideValues_unchanged_parent q w.shape rfl w.rowRanks w.colRanks
        (fun a=>g (.side a)) J Y s hs)
      (D.cutInheritedSeamRows q w s) rfl
  · exact (C).childWord_coordinates (D.cutOldSeam q w.shape s) φ ((gg) handle) (D.childDim s)
      (finCongr (D.cutOldSeam_arity q w.shape s).symm)
      (fun i=>(D.cutOldSideRank q w.shape rfl w.rowRanks w.colRanks s (some i)).symm)
      (fun i=>g (.side ⟨s,some i⟩))
      (fun i=>D.refinedCutSideValues_old_child q w.shape rfl w.rowRanks w.colRanks
        (fun a=>g (.side a)) J Y s i)
      (D.cutInheritedSeamColumns q w s) rfl
  · exact hold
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
local notation "Y" => markedCutInnerTransport (D := D) (q := q) (g := g) (J := J) (T := T)

lemma markedCut_inheritedSeams_oai : D.MarkedCutInheritedSeams q g J w T hproper hmax φ := by
  intro handle hold s hs
  have out := D.markedInherited_seamHolds q g w T hproper hmax φ J (Y) handle s hs (hold s)
  exact out

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

theorem solution : type_of% @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_inheritedSeams_oai := @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_inheritedSeams_oai
