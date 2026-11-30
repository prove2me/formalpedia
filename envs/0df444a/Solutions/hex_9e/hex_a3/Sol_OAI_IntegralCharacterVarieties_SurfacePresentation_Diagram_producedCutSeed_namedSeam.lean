-- Prove2me | solution 1 for OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedCutSeed_namedSeam
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T18:23:10.788159+00:00
-- url     : https://prove2.me/submissions/00a24ed2-fb2e-40c5-a980-cce470a0e364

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
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_BoundaryFrames
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.MatrixIso.block_symm _root_.OAI.IntegralCharacterVarieties.MatrixIso.linearEquiv_ofLinearEquiv _root_.OAI.IntegralCharacterVarieties.MatrixIso.symm_symm_eq _root_.OAI.IntegralCharacterVarieties.MatrixIso.trans_symm_eq _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_block _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_inv _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_mul _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_toUnit _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.bandCut_fin_transport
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
variable {α β : Type*} [Fintype α] [Fintype β]

lemma conjugate_flag_entries (a : α → ℕ) (w : MatrixIso R α α)
    (hw : GradeDiagonal a w.val) (hi : GradeDiagonal a w.inv)
    (M : Matrix α α R) (hM : ∀ i j,a j≤a i → M i j=(1 : Matrix α α R) i j) :
    ∀ i j,a j≤a i → (w.inv*M*w.val) i j=(1 : Matrix α α R) i j := by
  intro i j hij
  have hh : (w.inv*M*w.val) i j=(w.inv*(1 : Matrix α α R)*w.val) i j := by
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hkj : a k=a j
    · rw [Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hil : a i=a l
      · rw [hM l k (by omega)]
      · rw [hi i l hil]
        simp
    · rw [hw k j hkj]
      simp
  rw [hh,Matrix.mul_one,w.inv_val]

/-- Common block changes on the source and common ambient changes on the TARGET preserve both flags
and their specified grade maps. -/
lemma sameFramedFlag_bases (a : α → ℕ) (x y : MatrixIso R α β)
    (w : MatrixIso R α α) (z : MatrixIso R β β)
    (hw : GradeDiagonal a w.val) (hi : GradeDiagonal a w.inv)
    (h : SameFramedFlag a x.linearEquiv y.linearEquiv) :
    SameFramedFlag a ((w.trans x).trans z).linearEquiv
      ((w.trans y).trans z).linearEquiv := by
  rw [sameFramedFlag_iff] at h ⊢
  have hh := conjugate_flag_entries a w hw hi (y.inv*x.val) h
  intro i j hij
  convert hh i j hij using 1
  all_goals try with_reducible_and_instances rfl
  simp only [trans]
  apply congrArg (fun M : Matrix α α R => M i j)
  calc
    (w.inv*y.inv*z.inv)*(z.val*(x.val*w.val)) =
        w.inv*y.inv*(z.inv*z.val)*(x.val*w.val) := by simp only [Matrix.mul_assoc]
    _ = w.inv*(y.inv*x.val)*w.val := by rw [z.inv_val]; simp [Matrix.mul_assoc]

lemma block_GradeDiagonal {ι : Type*} [Fintype ι] {d : ι → Type*}
    [∀ i,Fintype (d i)] (a : ι → ℕ) (w : ∀ i,MatrixIso R (d i) (d i)) :
    GradeDiagonal (fun x : (i : ι) × d i => a x.1) (block w).val ∧
    GradeDiagonal (fun x : (i : ι) × d i => a x.1) (block w).inv := by
  constructor <;> rintro ⟨i,x⟩ ⟨j,y⟩ h
  · apply Matrix.blockDiagonal'_apply_ne
    exact fun hij => h (congrArg a hij)
  · apply Matrix.blockDiagonal'_apply_ne
    exact fun hij => h (congrArg a hij)

end IntegralCharacterVarieties.MatrixIso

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

omit [Fintype α] [Fintype γ] in
lemma GradeDiagonal_reindex (a : α → ℕ) (M : Matrix α α R)
    (h : GradeDiagonal a M) (e : γ ≃ α) :
    GradeDiagonal (a ∘ e) (M.submatrix e e) := by
  intro i j hij
  exact h (e i) (e j) hij

end IntegralCharacterVarieties.MatrixIso

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_GeneratorGauge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
open HomTransport
variable {R : Type*} [CommRing R]
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma block_trans {I : Type*} [Fintype I] {a b c : I → Type*}
    [∀ i,Fintype (a i)] [∀ i,Fintype (b i)] [∀ i,Fintype (c i)]
    (x : ∀ i,MatrixIso R (a i) (b i)) (y : ∀ i,MatrixIso R (b i) (c i)) :
    block (fun i => (x i).trans (y i))=(block x).trans (block y) := by
  apply ext <;> simp only [block,trans,Matrix.blockDiagonal'_mul]

lemma bases_trans (A : MatrixIso R α α) (B : MatrixIso R β β)
    (C : MatrixIso R γ γ) (x : MatrixIso R α β) (y : MatrixIso R β γ) :
    ((A.symm.trans x).trans B).trans ((B.symm.trans y).trans C)=
      (A.symm.trans (x.trans y)).trans C := by
  simp only [trans_assoc,← trans_assoc B B.symm,trans_symm_self,refl_trans]

lemma unit_linearEquiv {n : ℕ} (x : (Matrix (Fin n) (Fin n) R)ˣ) :
    (unit x).linearEquiv=matrixUnitEquiv x := by
  apply LinearEquiv.ext
  intro v
  rfl
end IntegralCharacterVarieties.MatrixIso

namespace IntegralCharacterVarieties.MatrixExpression
open scoped Classical Matrix
open HomTransport
variable {R A E : Type*} [CommRing R] [CommRing A] {r : E → ℕ}
lemma Term.eval_cast_iso (φ : R →+* A)
    (g : (e : E) → (Matrix (Fin (r e)) (Fin (r e)) A)ˣ)
    {n m : ℕ} (h : n=m) (t : Term R E r n) :
    MatrixIso.unit ((cast (congrArg (Term R E r) h) t).eval φ g)=
      (MatrixIso.unit (t.eval φ g)).reindex (finCongr h.symm) (finCongr h.symm) := by
  subst m
  simp only [cast_eq,finCongr_refl,MatrixIso.reindex_refl_eq]
end IntegralCharacterVarieties.MatrixExpression

namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open HomTransport
open OccurrenceIncidence MatrixExpression
variable {F S V R A : Type} {arity : S → ℕ} [CommRing R] [CommRing A]
variable (D : Diagram F S V arity) (φ : R →+* A)
variable (G : D.CircleBases (R:=A))
variable (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) A)ˣ)

lemma parentWord_gauge (s : S) :
    MatrixIso.unit ((D.parentWord s).eval φ (D.gaugeGenerators G g))=
      (((D.seamParentBasis G s).symm.trans
        (MatrixIso.unit ((D.parentWord s).eval φ g))).trans (D.seamParentBasis G s)) := by
  unfold parentWord
  erw [Term.eval_cast_iso φ (D.gaugeGenerators G g) (D.seamRank s),
    Term.eval_cast_iso φ g (D.seamRank s)]
  simp only [sideWord,Term.eval,gaugeGenerators]
  erw [MatrixIso.unit_toUnit,MatrixIso.bases_reindex]
  rfl

lemma childInverse_gauge (s : S) :
    MatrixIso.unit (blockUnit (D.childDim s)
      (fun j => ((D.childWord s j).eval φ (D.gaugeGenerators G g))⁻¹))=
      (((D.seamColumnsBasis G s).symm.trans
        (MatrixIso.unit (blockUnit (D.childDim s)
          (fun j => ((D.childWord s j).eval φ g)⁻¹)))).trans (D.seamColumnsBasis G s)) := by
  let B (j : Fin (arity s)) : MatrixIso A (Fin (D.childDim s j)) (Fin (D.childDim s j)) :=
    D.sideBasis G ⟨s,some j⟩
  let x (j : Fin (arity s)) : (Matrix (Fin (D.childDim s j)) (Fin (D.childDim s j)) A)ˣ :=
    g (.side ⟨s,some j⟩)
  have hg (j) : (D.childWord s j).eval φ (D.gaugeGenerators G g) =
      (((B j).symm.trans (MatrixIso.unit (x j))).trans (B j)).toUnit := rfl
  have hx (j) : (D.childWord s j).eval φ g = x j := rfl
  simp_rw [hg,hx]
  change MatrixIso.unit (blockUnit (D.childDim s) (fun j =>
      ((((B j).symm.trans (MatrixIso.unit (x j))).trans (B j)).toUnit)⁻¹)) =
    ((((MatrixIso.block B).reindex (blockIndex (D.childDim s)) (blockIndex (D.childDim s))).symm.trans
      (MatrixIso.unit (blockUnit (D.childDim s) (fun j => (x j)⁻¹)))).trans
      ((MatrixIso.block B).reindex (blockIndex (D.childDim s)) (blockIndex (D.childDim s))))
  rw [MatrixIso.unit_block]
  simp only [MatrixIso.unit_inv,MatrixIso.unit_toUnit,MatrixIso.trans_symm_eq,
    MatrixIso.symm_symm_eq]
  rw [MatrixIso.block_trans,MatrixIso.block_trans,MatrixIso.block_symm]
  rw [MatrixIso.unit_block]
  simp only [MatrixIso.unit_inv,← MatrixIso.trans_assoc]
  erw [← MatrixIso.bases_reindex]

lemma seamLeft_gauge (s : S) :
    MatrixIso.unit ((D.seamLeft s).eval φ (D.gaugeGenerators G g))=
      (((D.seamColumnsBasis G s).symm.trans
        (MatrixIso.unit ((D.seamLeft s).eval φ g))).trans (D.seamParentBasis G s)) := by
  simp only [seamLeft,Term.eval,MatrixIso.unit_mul,frameWord,gaugeGenerators]
  erw [MatrixIso.unit_toUnit,D.parentWord_gauge φ G g]
  exact MatrixIso.bases_trans _ _ _ _ _

lemma seamRight_gauge (s : S) :
    MatrixIso.unit ((D.seamRight s).eval φ (D.gaugeGenerators G g))=
      (((D.seamColumnsBasis G s).symm.trans
        (MatrixIso.unit ((D.seamRight s).eval φ g))).trans (D.seamParentBasis G s)) := by
  simp only [seamRight,Term.eval,frameWord,gaugeGenerators]
  erw [MatrixIso.unit_mul,MatrixIso.unit_mul,MatrixIso.unit_toUnit,D.childInverse_gauge φ G g]
  exact MatrixIso.bases_trans _ _ _ _ _

lemma seamColumns_grade (s : S) :
    MatrixIso.GradeDiagonal (D.seamGrade s) (D.seamColumnsBasis G s).val ∧
    MatrixIso.GradeDiagonal (D.seamGrade s) (D.seamColumnsBasis G s).inv := by
  have h := MatrixIso.block_GradeDiagonal (fun j : Fin (arity s) => j.val)
    (fun j => D.sideBasis G ⟨s,some j⟩)
  exact ⟨MatrixIso.GradeDiagonal_reindex _ _ h.1 _,
    MatrixIso.GradeDiagonal_reindex _ _ h.2 _⟩

/-- Every regular seam equation is preserved, with the full graded identifications and opposite
child orientations. -/
theorem seamHolds_gauge (s : S)
    (h : SameFramedFlag (D.seamGrade s)
      (matrixUnitEquiv ((D.seamLeft s).eval φ g))
      (matrixUnitEquiv ((D.seamRight s).eval φ g))) :
    SameFramedFlag (D.seamGrade s)
      (matrixUnitEquiv ((D.seamLeft s).eval φ (D.gaugeGenerators G g)))
      (matrixUnitEquiv ((D.seamRight s).eval φ (D.gaugeGenerators G g))) := by
  simp only [← MatrixIso.unit_linearEquiv] at h ⊢
  rw [D.seamLeft_gauge,D.seamRight_gauge]
  have hg := D.seamColumns_grade G s
  exact MatrixIso.sameFramedFlag_bases _ _ _ (D.seamColumnsBasis G s).symm
    (D.seamParentBasis G s) hg.2 hg.1 h
end IntegralCharacterVarieties.SurfacePresentation.Diagram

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
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence MatrixExpression HomTransport
variable {F S V K R : Type} {arity : S → ℕ} [Field K] [CommRing R]
    (D : Diagram F S V arity) (q : S)
variable (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) K)ˣ)

lemma namedSeamLeft (φ : R →+* K) : D.namedSeamFrame q ((D.seamLeft q).eval φ g)=
    (D.namedSeamFrame q (g (.frame q false))).trans (D.namedParentLinear q g) := by
  unfold namedSeamFrame namedParentLinear
  simp only [seamLeft,Term.eval,frameWord]
  erw [MatrixIso.unit_mul]
  erw [MatrixIso.reindex_trans _ _ (blockIndex (D.childDim q)).symm
    (finCongr (D.seamRank q)) (finCongr (D.seamRank q))]
  have he : (MatrixIso.unit ((D.parentWord q).eval φ g)).reindex
      (finCongr (D.seamRank q)) (finCongr (D.seamRank q))=
      MatrixIso.unit (g (.side ⟨q,none⟩)) := by
    unfold parentWord
    erw [Term.eval_cast_iso φ g (D.seamRank q)]
    simp only [sideWord,Term.eval]
    erw [MatrixIso.reindex_reindex_eq]
    have e : (finCongr (D.seamRank q)).trans (finCongr (D.seamRank q).symm)=Equiv.refl _ := by ext i; rfl
    erw [e,MatrixIso.reindex_refl_eq]
    rfl
  erw [he]
  ext x i
  exact congrFun (MatrixIso.linearEquiv_trans_apply _ _ x) i

lemma namedSeamRight (φ : R →+* K) : D.namedSeamFrame q ((D.seamRight q).eval φ g)=
    (D.namedChildInverse q g).trans (D.namedSeamFrame q (g (.frame q true))) := by
  unfold namedSeamFrame namedChildInverse
  simp only [seamRight,Term.eval,frameWord,childWord,sideWord]
  erw [MatrixIso.unit_mul,MatrixIso.unit_block]
  erw [MatrixIso.reindex_trans _ _ (blockIndex (D.childDim q)).symm
    (blockIndex (D.childDim q)).symm (finCongr (D.seamRank q))]
  simp only [MatrixIso.reindex_reindex_eq]
  have ee := Equiv.symm_trans_self (blockIndex (D.childDim q))
  erw [ee,MatrixIso.reindex_refl_eq]
  apply LinearEquiv.ext
  intro x
  exact MatrixIso.linearEquiv_trans_apply _ _ x

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Seams_ProducedDiagram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# A marked diagram from a field-valued solution

A solution of positive genus determines the band, marked diagram,
punctures, frames, and generator values for a nonseparating cut.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades HomTransport
variable {F S V R K : Type} {arity : S → ℕ} [CommRing R] [Field K] [Algebra R K]
    (D : Diagram F S V arity) (q : S)

lemma namedSeam_of_seamHolds
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) K)ˣ)
    (h : SameFramedFlag (D.seamGrade q)
      (matrixUnitEquiv ((D.seamLeft q).eval (algebraMap R K) g))
      (matrixUnitEquiv ((D.seamRight q).eval (algebraMap R K) g))) :
    SameFramedFlag (fun i : (i : Fin (arity q)) × Fin (D.childDim q i) => i.1.val)
      ((D.namedSeamFrame q (g (.frame q false))).trans (D.namedParentLinear q g))
      ((D.namedChildInverse q g).trans (D.namedSeamFrame q (g (.frame q true)))) := by
  simp only [← MatrixIso.unit_linearEquiv] at h
  have z := MatrixIso.sameFramedFlag_reindex (D.seamGrade q) _ _
    (blockIndex (D.childDim q)).symm (finCongr (D.seamRank q)) h
  have he : (fun i => D.seamGrade q ((blockIndex (D.childDim q)).symm i))=
      (fun i : (i : Fin (arity q)) × Fin (D.childDim q i) => i.1.val) := by
    funext i
    simp only [seamGrade,Equiv.apply_symm_apply]
  erw [he] at z
  change SameFramedFlag (fun i : (i : Fin (arity q)) × Fin (D.childDim q i) => i.1.val)
    (D.namedSeamFrame q ((D.seamLeft q).eval (algebraMap R K) g))
    (D.namedSeamFrame q ((D.seamRight q).eval (algebraMap R K) g)) at z
  erw [D.namedSeamLeft,D.namedSeamRight] at z
  exact z

variable [Finite V]
    (hg : 0 < D.genus (D.bandCutParent q))
    (P : D.Punctures R) (x : D.Solution P K)
    (b0 : Fin (D.boundaryCount (D.bandCutParent q)))
    (i0 : Fin (D.boundaryLength (D.bandCutParent q) b0))

omit [Finite V] in
lemma producedCutSeed_namedSeam_oai (s : S) :
    SameFramedFlag (fun i : (i : Fin (arity s)) × Fin (D.childDim s i) => i.1.val)
      ((D.namedSeamFrame s (D.producedCutSeed q hg P x b0 (.frame s false))).trans
        (D.namedParentLinear s (D.producedCutSeed q hg P x b0)))
      ((D.namedChildInverse s (D.producedCutSeed q hg P x b0)).trans
        (D.namedSeamFrame s (D.producedCutSeed q hg P x b0 (.frame s true)))) := by
  apply D.namedSeam_of_seamHolds (R:=R) s (D.producedCutSeed q hg P x b0)
  exact D.seamHolds_gauge (algebraMap R K)
    (D.bandCutLiftGauge q (algebraMap R K) x.val.val b0
      (D.bandCutHandleT q hg P x) (D.bandCutHandleA q hg P x))
    x.val.val s (x.val.property (.inr s))

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

theorem solution : type_of% @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedCutSeed_namedSeam_oai := @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedCutSeed_namedSeam_oai
