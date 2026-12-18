-- Prove2me | solution 1 for TCS500.Atlas.TCS7290
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T11:41:39.086538+00:00
-- url     : https://prove2.me/submissions/1327f067-d150-4de0-95ae-d4e5c243ac6a

import Definitions.hex_1c.hex_7f.Def_TCS500_D_Combinatorics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_c8.hex_3b.Def_SqrtCDS_Layouts
import Definitions.hex_5a.hex_11.Def_SqrtCDS_Geometry
import Theorems.hex_83.hex_23.Thm_OAI_NumberTheory_Transcendence_Tensor_WireGeometry_PriceGeometry_assembled_sqrtCDS
import Theorems.hex_45.hex_2a.Thm_OAI_NumberTheory_Transcendence_Tensor_WireGeometry_MetricResults_assembled_sqrtCDS
import Theorems.hex_e5.hex_30.Thm_OAI_NumberTheory_Transcendence_Tensor_BlockObstruction_assembled_sqrtCDS
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Definitions.hex_af.hex_00.Def_OAIQ552S000
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Zorn
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Pi

open scoped BigOperators

/-! # The fixed-base sunflower theorem

Adapted from OpenAI, *An exponential bound for sunflowers* and the arithmetic
tensor geometry development in `openai/math` (Apache 2.0; license below).
Source: https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI
The tropical separation and sunflower sections use the Lean 4.33.1 ports in
Prove2Me submissions e9c8e9f0-6f13-4774-8006-797196fe2c95 (Kevin Bogner) and
75c2e5ba-4868-43d4-9174-9dfca7482844 (dbenbenn). Changes: extracted the needed sections,
adapted to Mathlib 0df444a, and replaced the spectral-plane input by a
construction from the arithmetic wire obstruction.
-/

-- Tensor/Layout.lean
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z I K : Type}

namespace Layout

@[ext]
theorem ext {L M : Layout S X} (h : ∀ s x y, L.rel s x y ↔ M.rel s x y) : L = M := by
  have : L.rel = M.rel := by funext s x y; exact propext (h s x y)
  cases L; cases M; cases this; rfl

@[simp]
theorem rel_atom (s t : S) (x y : X) :
    (atom s X).rel t x y ↔ (t = s → x = y) := Iff.rfl
/-- Change tensor index presentation. -/
def comap (L : Layout S X) (e : Y ≃ X) : Layout S Y where
  rel s a b := L.rel s (e a) (e b)
  equivalence s := ⟨fun a => L.refl s (e a), fun h => L.symm h, fun h k => L.trans h k⟩
  separate h := e.injective (L.separate h)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue (e a) fun s => e (f s)
    exact ⟨e.symm x, by simpa only [Equiv.apply_symm_apply]⟩
abbrev triple (s t u : S) (X : Type) := (atom s X).prod (wire t u X)

abbrev shared (f : I → S) (X : Type) := pi (fun i => atom (f i) X)

variable (L : Layout S X) (M : Layout S Y)

@[simp]
theorem rel_subsingle [Subsingleton X] (s : S) (x y : X) :
    (subsingle S X).rel s x y := trivial

@[simp]
theorem rel_prod (s : S) (a b : X × Y) :
    (L.prod M).rel s a b ↔ L.rel s a.1 b.1 ∧ M.rel s a.2 b.2 := Iff.rfl

@[simp]
theorem rel_pi {A : I → Type} (Ls : ∀ i, Layout S (A i)) (s : S) (a b : ∀ i, A i) :
    (pi Ls).rel s a b ↔ ∀ i, (Ls i).rel s (a i) (b i) := Iff.rfl

@[simp]
theorem rel_comap (e : Y ≃ X) (s : S) (a b : Y) :
    (L.comap e).rel s a b ↔ L.rel s (e a) (e b) := Iff.rfl

@[simp]
theorem rel_map (f : S → S') (t : S') (x y : X) :
    (L.map f).rel t x y ↔ ∀ s, f s = t → L.rel s x y := Iff.rfl

def supp : Set S := {s | ∃ x y, ¬ L.rel s x y}

theorem rel_of_notMem {s : S} (h : s ∉ L.supp) (x y : X) : L.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x,y,hn⟩

theorem res_iff [Fintype X] [CommSemiring K] (T : X → K) (U : Y → K) :
    L.Res T M U ↔ ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x,y) := by
  simp only [Res, finsum_eq_sum_of_fintype]

end Layout

@[simp] theorem tmul_apply [Mul K] (T : X → K) (U : Y → K) (p : X × Y) :
    tmul T U p = T p.1 * U p.2 := rfl

@[simp] theorem tpi_apply [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) (x : ∀ i, A i) :
    tpi T x = ∏ i, T i (x i) := rfl

theorem tpow_apply [CommMonoid K] (T : X → K) (n : ℕ) (x : Fin n → X) :
    tpow T n x = ∏ i, T (x i) := rfl

open scoped Classical

def triple (X K : Type) [Zero K] [One K] : X × X × X → K :=
  fun p => if p.1 = p.2.1 ∧ p.1 = p.2.2 then 1 else 0

/-- Diagonal across the indices `I`. For empty `I` we set this to 1
(even when the label set is empty). -/
def shared (I X K : Type) [Zero K] [One K] : (I → X) → K :=
  fun p => if ∀ i j, p i = p j then 1 else 0

end OAI.NumberTheory.Transcendence.Tensor
end

-- Tensor/Layout/Basic.lean
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' S'' X Y Z I K : Type}
variable {A : I → Type}
variable (L : Layout S X) (M : Layout S Y) (N : Layout S Z) (D : ∀ i, Layout S (A i))

/-! ## Supports -/

theorem supp_atom (s : S) (X : Type) : (atom s X).supp ⊆ {s} := by
  rintro t ⟨x,y,h⟩
  change t = s
  exact Classical.byContradiction fun h' => h fun e => (h' e).elim

theorem supp_prod : (L.prod M).supp ⊆ L.supp ∪ M.supp := by
  rintro s ⟨x,y,h⟩
  by_cases h1 : L.rel s x.1 y.1
  · exact Or.inr ⟨x.2, y.2, fun h2 => h ⟨h1,h2⟩⟩
  · exact Or.inl ⟨x.1, y.1, h1⟩

theorem supp_pi : (pi D).supp ⊆ ⋃ i, (D i).supp := by
  rintro s ⟨x,y,h⟩
  rw [rel_pi] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Set.mem_iUnion.mpr ⟨i, x i, y i, hi⟩

theorem supp_pow (n : ℕ) : (L.pow n).supp ⊆ L.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.rfl)

@[simp]
theorem supp_comap (e : Y ≃ X) : (L.comap e).supp = L.supp := by
  ext s
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨x,y,h⟩
    exact ⟨e.symm x, e.symm y, by simpa⟩

@[simp]
theorem supp_map (f : S → S') : (L.map f).supp = f '' L.supp := by
  ext t
  constructor
  · rintro ⟨x,y,h⟩
    rw [rel_map] at h
    obtain ⟨s,hs⟩ := not_forall.mp h
    obtain ⟨he, hn⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x,y,hn⟩, he⟩
  · rintro ⟨s,⟨x,y,h⟩,rfl⟩
    exact ⟨x,y, fun h' => h (h' s rfl)⟩

theorem subsingleton_of_supp {L : Layout S X} (h : L.supp = ∅) : Subsingleton X :=
  ⟨fun x y => L.separate fun _ => L.rel_of_notMem (by simp [h]) x y⟩

/-- Support sites can be told apart by their agreement tests. -/
theorem injOn_rel : Set.InjOn L.rel L.supp := by
  classical
  rintro s ⟨x,y,h⟩ t - e
  by_contra hne
  obtain ⟨z,hz⟩ := L.glue x fun i => if i = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have ht : L.rel s z y := by rw [e]; simpa [Ne.symm hne] using hz t
  exact h (L.trans (L.symm hs) ht)

theorem finite_supp [Finite X] : L.supp.Finite :=
  Set.finite_univ.of_injOn (fun _ _ => Set.mem_univ _) L.injOn_rel

/-! ## Map identities -/

@[simp] theorem map_id : L.map id = L := by
  ext s x y
  simp

theorem map_comp (f : S → S') (g : S' → S'') : L.map (g ∘ f) = (L.map f).map g := by
  ext s x y
  constructor
  · intro h t ht u hu
    exact h u ((congrArg g hu).trans ht)
  · intro h u hu
    exact h (f u) hu u rfl

@[simp]
theorem map_atom (s : S) (X : Type) (f : S → S') :
    (atom s X).map f = atom (f s) X := by
  ext t x y
  constructor
  · exact fun h e => h s e.symm rfl
  · intro h u e e'
    exact h (e.symm.trans (congrArg f e'))

@[simp]
theorem map_prod (f : S → S') :
    (L.prod M).map f = (L.map f).prod (M.map f) := by
  ext s x y
  exact ⟨fun h => ⟨fun t e => (h t e).1, fun t e => (h t e).2⟩,
    fun h t e => ⟨h.1 t e, h.2 t e⟩⟩

@[simp]
theorem map_pi (f : S → S') :
    (pi D).map f = pi (fun i => (D i).map f) := by
  ext s x y
  exact ⟨fun h i t e => h t e i, fun h t e i => h i t e⟩

@[simp]
theorem map_comap (f : S → S') (e : Y ≃ X) :
    (L.comap e).map f = (L.map f).comap e := by
  ext; exact Iff.rfl

theorem map_congr {f g : S → S'} (h : Set.EqOn f g L.supp) : L.map f = L.map g := by
  ext s x y
  constructor
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).trans e)
    · exact L.rel_of_notMem ht x y
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).symm.trans e)
    · exact L.rel_of_notMem ht x y

theorem rel_map_of_injective (f : S → S') (hf : Function.Injective f) (s : S) (x y : X) :
    (L.map f).rel (f s) x y ↔ L.rel s x y :=
  ⟨fun h => h s rfl, fun h _ e => (hf e).symm ▸ h⟩

/-! ## Local maps -/


theorem local_const (y : Y) : L.Local M (fun _ => y) := fun s _ _ _ => M.refl s y

theorem local_fst : (L.prod M).Local L Prod.fst := fun _ _ _ h => h.1

theorem local_snd : (L.prod M).Local M Prod.snd := fun _ _ _ h => h.2

theorem local_eval (i : I) : (pi D).Local (D i) (fun x => x i) := fun _ _ _ h => h i

theorem local_comap (e : Y ≃ X) : (L.comap e).Local L e := fun _ _ _ => id

theorem local_comap_symm (e : Y ≃ X) : L.Local (L.comap e) e.symm := by
  intro s x y h
  simpa

theorem local_atom_iff (s : S) (f : X → Y) : L.Local (atom s Y) f ↔ L.At s f := by
  constructor
  · exact fun h x y e => h s e rfl
  · rintro h _ _ _ e rfl
    exact h _ _ e

theorem at_atom (s : S) (f : X → Y) : (atom s X).At s f :=
  fun _ _ e => congrArg f (e rfl)

section
variable {L M N D}

theorem At.local_atom {s : S} {f : X → Y} (h : L.At s f) : L.Local (atom s Y) f :=
  (L.local_atom_iff s f).mpr h


theorem At.pull {s : S} {g : Y → K} {f : X → Y} (hg : M.At s g) (hf : L.Local M f) :
    L.At s (fun x => g (f x)) :=
  fun _ _ e => hg _ _ (hf s e)

theorem At.then_apply {s : S} {f : X → Y} (hf : L.At s f) (g : Y → Z) :
    L.At s (fun x => g (f x)) := fun _ _ e => congrArg g (hf _ _ e)

theorem Local.prod {f : X → Y} {g : X → Z} (hf : L.Local M f) (hg : L.Local N g) :
    L.Local (M.prod N) (fun x => (f x, g x)) :=
  fun s _ _ e => ⟨hf s e, hg s e⟩

theorem local_pi {f : X → ∀ i, A i} (h : ∀ i, L.Local (D i) (fun x => f x i)) :
    L.Local (pi D) f :=
  fun s _ _ e i => h i s e

theorem Local.map {f : X → Y} (h : L.Local M f) (g : S → S') :
    (L.map g).Local (M.map g) f := fun _ _ _ e s es => h s (e s es)

theorem At.map {s : S} {f : X → K} (h : L.At s f) (g : S → S') :
    (L.map g).At (g s) f := fun _ _ e => h _ _ (e s rfl)

theorem local_equiv_iff (e : X ≃ Y) : L.Local M e ↔ L = M.comap e := by
  constructor
  · intro h
    ext s x y
    exact (h.rel_iff e.injective s x y).symm
  · rintro rfl
    exact M.local_comap e

end

/-! ## Decomposition into site indices -/

@[simp]
theorem coord_eq_iff (s : S) (x y : X) : L.coord s x = L.coord s y ↔ L.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound _ (L.setoid s) x y⟩

theorem coord_surjective (s : S) : Function.Surjective (L.coord s) :=
  Quotient.mk_surjective

theorem at_coord (s : S) : L.At s (L.coord s) := fun x y => (L.coord_eq_iff s x y).mpr

variable {L} in
def At.lift {s : S} {f : X → K} (h : L.At s f) : L.Leg s → K :=
  Quotient.lift f h

variable {L} in
@[simp]
theorem At.lift_coord {s : S} {f : X → K} (h : L.At s f) (x : X) :
    h.lift (L.coord s x) = f x := rfl

theorem coord_out (s : S) (x : L.Leg s) : L.coord s x.out = x :=
  Quotient.out_eq _


/-- Product decomposition, explicit when the format is nonempty. -/
def legEquiv [Nonempty X] : X ≃ ∀ s, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    constructor
    · intro x y e
      exact L.separate fun s => (L.coord_eq_iff s x y).mp (congrFun e s)
    · intro f
      obtain ⟨x,hx⟩ := L.glue (Classical.arbitrary X) fun s => (f s).out
      exact ⟨x, funext fun s =>
        ((L.coord_eq_iff s ..).mpr (hx s)).trans (L.coord_out s _)⟩)

@[simp] theorem legEquiv_apply [Nonempty X] (x : X) (s : S) :
    L.legEquiv x s = L.coord s x := rfl

/-- Decomposition over a site subset containing the support. -/
def legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    X ≃ ∀ s : B, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    classical
    constructor
    · intro x y e
      apply L.separate
      intro s
      by_cases hs : s ∈ L.supp
      · exact (L.coord_eq_iff s x y).mp (congrFun e ⟨s,hB hs⟩)
      · exact L.rel_of_notMem hs x y
    · intro f
      let g (s : S) : L.Leg s := if hs : s ∈ B then f ⟨s,hs⟩ else Classical.arbitrary _
      obtain ⟨x,e⟩ := L.legEquiv.surjective g
      exact ⟨x, funext fun s => by simpa [g, s.property] using congrFun e s.val⟩)

@[simp] theorem legEquivOn_apply [Nonempty X] (B : Set S) (hB : L.supp ⊆ B)
    (x : X) (s : B) :
    L.legEquivOn B hB x s = L.coord s x := rfl

theorem local_legEquiv [Nonempty X] :
    L.Local (pi fun s => atom s (L.Leg s)) L.legEquiv :=
  local_pi (fun s => (L.at_coord s).local_atom)

theorem local_legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    L.Local (pi fun s : B => atom (s:S) (L.Leg s)) (L.legEquivOn B hB) :=
  local_pi (fun s => (L.at_coord s).local_atom)

end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- Tensor/Layout/Restrictions.lean
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' X Y Z X' Y' I K K' : Type}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
variable {T T' : X → K} {U : Y → K} {V : Z → K}

section Monoid
variable [CommMonoid K]

theorem Pure.congr (h : L.Pure T) (e : ∀ x, T x = T' x) : L.Pure T' :=
  funext e ▸ h

theorem pure_const (L : Layout S X) (c : K) : L.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ _ _ _ => rfl, by simp⟩

theorem At.pure {s : S} (h : L.At s T) : L.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h x y e
  · rfl

theorem Pure.mul (h : L.Pure T) (k : L.Pure T') : L.Pure (fun x => T x * T' x) := by
  classical
  obtain ⟨s,c,f,hf,he⟩ := h
  obtain ⟨t,d,g,hg,he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i x y e, hg i x y e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp

theorem pure_prod {J : Type*} {s : Finset J} {T : J → X → K}
    (h : ∀ i ∈ s, L.Pure (T i)) : L.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Pure.pull {f : Y → X} (h : L.Pure T) (hf : M.Local L f) :
    M.Pure (fun y => T (f y)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s,c, fun i y => g i (f y), fun i => (hg i).pull hf, fun y => e (f y)⟩

theorem Pure.tmul (h : L.Pure T) (k : M.Pure U) :
    (L.prod M).Pure (tmul T U) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))

theorem pure_tpi {A : I → Type} [Fintype I] {D : ∀ i, Layout S (A i)}
    {T : ∀ i, A i → K} (h : ∀ i, (D i).Pure (T i)) : (pi D).Pure (tpi T) :=
  pure_prod (fun i _ => (h i).pull (local_eval D i))

theorem Pure.map (h : L.Pure T) (f : S → S') : (L.map f).Pure T := by
  obtain ⟨s,c,g,hg,e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map f).pure)

theorem Pure.hom [CommMonoid K'] {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h : L.Pure T) (f : F) :
    L.Pure (fun x => f (T x)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s, f c, fun i x => f (g i x), fun i => (hg i).then_apply f,
    fun x => by simp only [e, map_mul, _root_.map_prod]⟩

/-- Factor over any finite site set containing the support. -/
theorem Pure.factor (h : L.Pure T) (s : Finset S) (hs : L.supp ⊆ s) :
    ∃ (c : K) (f : S → X → K),
      (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x := by
  classical
  obtain ⟨t,c,f,hf,e⟩ := h
  rcases isEmpty_or_nonempty X with hem | ⟨⟨a⟩⟩
  · exact ⟨c, f, hf, fun x => isEmptyElim x⟩
  let v := t \ (s ∩ t)
  refine ⟨c * ∏ i ∈ v, f i a, fun i x => if i ∈ t then f i x else 1, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    have hv : ∏ i ∈ v, f i a = ∏ i ∈ v, f i x := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨hi, his⟩ := Finset.mem_sdiff.mp hi
      apply hf i
      exact L.rel_of_notMem (fun hj => his (Finset.mem_inter.mpr ⟨hs hj, hi⟩)) a x
    dsimp only
    rw [e, hv, Finset.prod_ite_mem, mul_assoc,
        Finset.prod_sdiff Finset.inter_subset_right]

theorem Pure.factor_nonempty (h : L.Pure T) (s : Finset S) (hne : s.Nonempty)
    (hs : L.supp ⊆ s) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i ∈ s, f i x := by
  classical
  obtain ⟨c,f,hf,e⟩ := h.factor s hs
  obtain ⟨a,ha⟩ := hne
  refine ⟨fun i x => (if i = a then c else 1) * f i x, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    simp only [e, Finset.prod_mul_distrib]
    simp [ha]

theorem Pure.factor_all [Fintype S] [Nonempty S] (h : L.Pure T) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i, f i x :=
  h.factor_nonempty _ Finset.univ_nonempty (by simp)

end Monoid

/-- Equality tests between indices computed locally are themselves pure. -/
theorem pure_eq [CommMonoidWithZero K] [Finite Y] [DecidableEq Y]
    {f g : X → Y} (hf : L.Local M f) (hg : L.Local M g) :
    L.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := M.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if M.coord i (f x) = M.coord i (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [(M.coord_eq_iff i ..).mpr (hf i e), (M.coord_eq_iff i ..).mpr (hg i e)]
  · intro x
    have he : (∀ i ∈ s, M.coord i (f x) = M.coord i (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply M.separate
        intro i
        by_cases hi : i ∈ M.supp
        · exact (M.coord_eq_iff i ..).mp (h i (by simpa [s]))
        · exact M.rel_of_notMem hi _ _
      · intro h i _
        rw [h]
    simp only [one_mul, Finset.prod_boole, he]

variable [CommSemiring K]

/-- Sum over a finite tensor index factors into sums over leg indices. -/
theorem sum_factor [Fintype X] [Nonempty X] (s : Finset S) (hs : L.supp ⊆ s)
    (f : S → X → K) (hf : ∀ i, L.At i (f i)) :
    ∑ x, ∏ i ∈ s, f i x = ∏ i ∈ s, ∑ᶠ y : L.Leg i, f i y.out := by
  classical
  let (i : S) := Fintype.ofFinite (L.Leg i)
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl), Fintype.prod_sum]
  apply Fintype.sum_equiv (L.legEquivOn s hs)
  intro x
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
  apply Finset.prod_congr rfl
  intro i _
  exact hf i _ _ ((L.coord_eq_iff i ..).mp (L.coord_out i _).symm)

/-- Pure tensors remain pure when we sum out an index. -/
theorem Pure.contract [Fintype Y] {T : X × Y → K} (h : (L.prod M).Pure T) :
    L.Pure (fun x => ∑ y, T (x,y)) := by
  classical
  rcases isEmpty_or_nonempty Y with hem | hn
  · simpa using L.pure_const (0 : K)
  obtain ⟨s,c,f,hf,e⟩ := h
  let s' := s ∪ M.finite_supp.toFinset
  let g (x : X) (i : S) (y : Y) := if i ∈ s then f i (x,y) else (1 : K)
  refine ⟨s', c, fun i x => ∑ᶠ z : M.Leg i, g x i z.out, ?_, ?_⟩
  · intro i x x' he
    apply finsum_congr
    intro z
    simp only [g, hf i (x,z.out) (x',z.out) ⟨he, M.refl ..⟩]
  · intro x
    have hs' : M.supp ⊆ s' := by
      intro i hi
      exact Finset.mem_union_right _ (by simpa)
    have hg : ∀ i, M.At i (g x i) := by
      intro i y y' he
      simp only [g, hf i (x,y) (x,y') ⟨L.refl .., he⟩]
    dsimp only
    rw [← M.sum_factor s' hs' (g x) hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [g, e, Finset.prod_ite_mem]
    simp [s']

/-! ## Restriction calculus -/

theorem res_kernel [Fintype X] (T : X → K) {f : X × Y → K} (hf : (L.prod M).Pure f) :
    L.Res T M (fun y => ∑ x, T x * f (x,y)) :=
  (L.res_iff M ..).mpr ⟨f, hf, fun _ => rfl⟩

theorem Res.trans [Finite X] [Finite Y] (h : L.Res T M U) (k : M.Res U N V) :
    L.Res T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [res_iff] at h k ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := k
  let a (p : (X × Z) × Y) := (p.1.1, p.2)
  let b (p : (X × Z) × Y) := (p.2, p.1.2)
  have ha : ((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hb : ((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2,h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e', e, a, b, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Pull back along a local map, multiply by a pure tensor and sum out
an index. -/
theorem res_pull_contract [Finite X] [Fintype Z] (T : X → K)
    {f : Y × Z → X} {g : Y × Z → K}
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) :
    L.Res T M (fun y => ∑ z, T (f (y,z)) * g (y,z)) := by
  classical
  let := Fintype.ofFinite X
  rw [res_iff]
  let a (p : (X × Y) × Z) := p.1.1
  let b (p : (X × Y) × Z) := (p.1.2, p.2)
  have ha : ((L.prod M).prod N).Local L a := fun _ _ _ h => h.1.1
  have hb : ((L.prod M).prod N).Local (M.prod N) b := fun _ _ _ h => ⟨h.1.2,h.2⟩
  refine ⟨_, ((hg.pull hb).mul (pure_eq ha (hf.comp hb))).contract, ?_⟩
  intro y
  simp only [a, b, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x z => T x * _)]
  simp

theorem res_pull_mul [Finite X] (T : X → K) {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) :
    L.Res T M (fun y => T (f y) * g y) := by
  have h := M.local_fst (subsingle S Unit)
  simpa using res_pull_contract T (hf.comp h) (hg.pull h)

theorem res_pull [Finite X] (T : X → K) {f : Y → X} (hf : M.Local L f) :
    L.Res T M (fun y => T (f y)) := by
  simpa using res_pull_mul T hf (M.pure_const (1 : K))

theorem res_refl [Finite X] (L : Layout S X) (T : X → K) :
    L.Res T L T := res_pull T L.local_id

theorem res_contract [Finite X] [Fintype Y] (L : Layout S X) (M : Layout S Y)
    (T : X × Y → K) :
    (L.prod M).Res T L (fun x => ∑ y, T (x,y)) := by
  simpa using res_pull_contract T (L.prod M).local_id ((L.prod M).pure_const (1 : K))

theorem res_mul [Finite X] (T : X → K) (h : L.Pure T') :
    L.Res T L (fun x => T x * T' x) :=
  res_pull_mul T L.local_id h

theorem Res.map (h : L.Res T M U) (f : S → S') :
    (L.map f).Res T (M.map f) U := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨g, by rw [← map_prod]; exact hg.map f, e⟩

theorem Res.hom [Finite X] [CommSemiring K'] {F : Type*}
    [FunLike F K K'] [RingHomClass F K K'] (h : L.Res T M U) (f : F) :
    L.Res (fun x => f (T x)) M (fun y => f (U y)) := by
  let := Fintype.ofFinite X
  rw [res_iff] at h ⊢
  obtain ⟨g,hg,e⟩ := h
  exact ⟨_, hg.hom f, fun y => by simp only [e, map_sum, map_mul]⟩

theorem Res.tmul [Finite X] [Finite X']
    {L' : Layout S X'} {M' : Layout S Y'} {T' : X' → K} {U' : Y' → K}
    (h : L.Res T M U) (h' : L'.Res T' M' U') :
    (L.prod L').Res (tmul T T') (M.prod M') (tmul U U') := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  rw [res_iff] at h h' ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := h'
  let D := (L.prod L').prod (M.prod M')
  let a (p : (X × X') × (Y × Y')) := (p.1.1, p.2.1)
  let b (p : (X × X') × (Y × Y')) := (p.1.2, p.2.2)
  have ha : D.Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have hb : D.Local (L'.prod M') b := fun _ _ _ h => ⟨h.1.2,h.2.2⟩
  refine ⟨_, (hf.pull ha).mul (hg.pull hb), ?_⟩
  intro y
  rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, tmul_apply, a, b]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

theorem res_tpi [Fintype I] {X Y : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {M : ∀ i, Layout S (Y i)}
    {T : ∀ i, X i → K} {U : ∀ i, Y i → K}
    (h : ∀ i, (L i).Res (T i) (M i) (U i)) :
    (pi L).Res (tpi T) (pi M) (tpi U) := by
  classical
  let (i : I) := Fintype.ofFinite (X i)
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a (i : I) (p : (∀ j, X j) × (∀ j, Y j)) := (p.1 i, p.2 i)
  have ha (i : I) : ((pi L).prod (pi M)).Local ((L i).prod (M i)) (a i) :=
    fun _ _ _ h => ⟨h.1 i, h.2 i⟩
  refine ⟨fun p => ∏ i, f i (a i p), pure_prod (fun i _ => (hf i).1.pull (ha i)), ?_⟩
  intro y
  simp only [tpi_apply, fun i => (hf i).2, Fintype.prod_sum, Finset.prod_mul_distrib, a]

theorem Res.tpow [Finite X] (h : L.Res T M U) (n : ℕ) :
    (L.pow n).Res (tpow T n) (M.pow n) (tpow U n) :=
  res_tpi (fun _ => h)

theorem Pure.res [Finite X] (h : L.Pure T) (k : L.Res T M U) : M.Pure U := by
  let := Fintype.ofFinite X
  rw [res_iff] at k
  obtain ⟨f,hf,e⟩ := k
  rw [funext e]
  have hs : (M.prod L).Local (L.prod M) Prod.swap := fun _ _ _ h => ⟨h.2,h.1⟩
  exact ((h.pull (M.local_snd L)).mul (hf.pull hs)).contract

/-! ## Multiplexing restrictions -/

/-- Eliminating a shared label. -/
theorem sum_shared_mul [Nonempty I] [Fintype X] [Fintype (I → X)]
    (g : (I → X) → K) :
    ∑ x, Tensor.shared I X K x * g x = ∑ a, g (fun _ => a) := by
  classical
  let i := Classical.arbitrary I
  let f (a : X) (_ : I) := a
  have h (x : I → X) :
      Tensor.shared I X K x * g x = ∑ a, if x = f a then g x else 0 := by
    rw [Finset.sum_eq_single (x i)]
    · have hx : (∀ i j, x i = x j) ↔ x = f (x i) :=
        ⟨fun e => funext (fun _ => e _ _),
          fun e i j => (congrFun e i).trans (congrFun e j).symm⟩
      simp [Tensor.shared, hx]
    · intro b _ hb
      exact if_neg (fun e => hb (congrFun e i).symm)
    · simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [f]

/--
If every `U i` is a restriction of the same resource `T`, we can restrict
`T` tensored with a shared control index to the sum.
The control is only needed on the supports of the two layouts.
-/
theorem res_sum_shared [Finite X] [Fintype I] {U : I → Y → K} (s : Finset S)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s) (h : ∀ i, L.Res T M (U i)) :
    (L.prod (shared (fun a : s => (a:S)) I)).Res (tmul T (Tensor.shared s I K)) M
      (fun y => ∑ i, U i y) := by
  classical
  let := Fintype.ofFinite X
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  have hs : (L.prod M).supp ⊆ s :=
    (L.supp_prod M).trans (Set.union_subset hL hM)
  rcases s.eq_empty_or_nonempty with rfl | hne
  · -- The kernels are scalar.
    have hc (i : I) : ∃ c : K, ∀ p, f i p = c := by
      obtain ⟨c,g,_,e⟩ := (hf i).1.factor ∅ hs
      exact ⟨c, by simpa using e⟩
    obtain ⟨c,hc⟩ := Classical.axiomOfChoice hc
    refine ⟨_, pure_const _ (∑ i, c i), ?_⟩
    intro y
    simp [Fintype.sum_prod_type, fun i => (hf i).2, hc, Tensor.shared, Finset.mul_sum]
    rw [Finset.sum_comm]
  · have : Nonempty (↥s) := hne.to_subtype
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice fun i => (hf i).1.factor_nonempty s hne hs
    let k (a : s) (p : (X × (s → I)) × Y) := g (p.1.2 a) a (p.1.1,p.2)
    refine ⟨fun p => ∏ a, k a p, pure_prod (fun a _ => At.pure (s := a.val) ?_), ?_⟩
    · intro p q e
      dsimp only [k]
      rw [e.1.2 a rfl]
      exact (hg _).1 _ _ _ ⟨e.1.1,e.2⟩
    · intro y
      simp only [Fintype.sum_prod_type, tmul_apply, fun i => (hf i).2,
        mul_assoc, ← Finset.mul_sum, sum_shared_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hg i).2, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]

end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- Tensor/Price.lean
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X : Type}
/-- Half the perimeter. -/
def perim3 [Dist S] (a b c : S) := (dist a b + dist b c + dist c a)/2

variable [Dist S]
/-- Upper bound on price per bit to share a label among sites in `A`. -/
structure Width (A : Set S) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  tp {I : Type} [Finite I] (f : I → S) (hf : ∀ i, f i ∈ A)
    (X : Type) [Finite X] :
    TP (Layout.shared f X) (shared I X ℂ) (w * bits X)

end OAI.NumberTheory.Transcendence.Tensor
end

-- Tensor/Price/Basic.lean
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z : Type}

/-! ## Size -/

theorem bits_nonneg (X : Type) : 0 ≤ bits X := by
  unfold bits
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

theorem bits_congr (e : X ≃ Y) : bits X = bits Y := by
  rw [bits,bits,Nat.card_congr e]

theorem bits_eq (X : Type) [Fintype X] :
    bits X = Real.logb 2 (Fintype.card X) := by rw [bits, Nat.card_eq_fintype_card]

theorem bits_le_iff (X : Type) [Fintype X] [Nonempty X] (r : ℝ) :
    bits X ≤ r ↔ (Fintype.card X : ℝ) ≤ (2 : ℝ)^r := by
  rw [bits_eq, Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]

theorem rpow_bits (X : Type) [Fintype X] [Nonempty X] :
    (2 : ℝ)^(bits X) = Fintype.card X := by
  rw [bits_eq, Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]

theorem card_le_rpow_bits (X : Type) [Fintype X] :
    (Fintype.card X : ℝ) ≤ (2 : ℝ)^(bits X) := by
  rcases isEmpty_or_nonempty X with h|h
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    positivity
  rw [rpow_bits]

theorem bits_subsingleton (X : Type) [Subsingleton X] : bits X = 0 := by
  rcases isEmpty_or_nonempty X with h|h
  · simp [bits,Nat.card_of_isEmpty]
  simp [bits,Nat.card_unique]

@[simp] theorem bits_bool : bits Bool = 1 := by norm_num [bits_eq]

theorem bits_fun (X Y : Type) [Finite X] :
    bits (X → Y) = Nat.card X * bits Y := by
  rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]

theorem bits_prod (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    bits (X × Y) = bits X + bits Y := by
  rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl

theorem bits_pi {I : Type} [Fintype I] (X : I → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    bits (∀ i, X i) = ∑ i, bits (X i) := by
  rw [bits,Nat.card_pi,Nat.cast_prod,Real.logb_prod _ _
    (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl

/-! ## Wires -/

namespace Wires

def map (W : Wires S) (f : S → S') : Wires S' where
  E := W.E
  src := fun i => f (W.src i)
  dst := fun i => f (W.dst i)
  alphabet := W.alphabet

theorem layout_map (W : Wires S) (f : S → S') :
    (W.map f).layout = W.layout.map f := by
  simp [map,layout,Layout.wire]

theorem cost_map_le [Dist S] [Dist S'] (W : Wires S) (f : S → S') {c : ℝ}
    (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    (W.map f).cost ≤ c * W.cost := by
  simp only [map,cost,Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (hf _ _) (bits_nonneg _)

def empty (S : Type) : Wires S where
  E := Empty
  src := Empty.elim
  dst := Empty.elim
  alphabet := fun _ => Unit

def single (s t : S) (X : Type) [Finite X] [Nonempty X] : Wires S where
  E := Unit
  src := fun _ => s
  dst := fun _ => t
  alphabet := fun _ => X
  finA := fun _ => Fintype.ofFinite X

def append (V W : Wires S) : Wires S where
  E := V.E ⊕ W.E
  src := Sum.elim V.src W.src
  dst := Sum.elim V.dst W.dst
  alphabet := Sum.elim V.alphabet W.alphabet
  finA := Sum.rec V.finA W.finA
  nonempty := Sum.rec V.nonempty W.nonempty

theorem cost_append [Dist S] (V W : Wires S) :
    (V.append W).cost = V.cost + W.cost := by
  exact Fintype.sum_sum_type (fun i : V.E ⊕ W.E =>
    dist ((V.append W).src i) ((V.append W).dst i) * bits ((V.append W).alphabet i))

def join (V W : Wires S) (p : V.Index × W.Index) : (V.append W).Index :=
  Sum.rec p.1 p.2

theorem tensor_join (V W : Wires S) (p : V.Index × W.Index) (K : Type) [CommSemiring K] :
    (V.append W).tensor K (V.join W p) = tmul (V.tensor K) (W.tensor K) p := by
  exact Fintype.prod_sum_type (fun i : V.E ⊕ W.E =>
    wire ((V.append W).alphabet i) K (V.join W p i))

theorem local_join (V W : Wires S) :
    (V.layout.prod W.layout).Local (V.append W).layout (V.join W) := by
  intro s x y h i
  cases i with
  | inl i => exact h.1 i
  | inr i => exact h.2 i

end Wires

variable [Dist S] {L : Layout S X} {M : Layout S Y}
variable {T T' : X → ℂ} {U : Y → ℂ} {p q r d : ℝ}

/-! ## Exact supply -/

theorem Wires.supply (W : Wires S) : Supply W.layout (W.tensor ℂ) W.cost :=
  ⟨W, le_rfl, W.layout.res_refl _⟩

theorem Supply.mono (h : Supply L T p) (hp : p ≤ q) : Supply L T q := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw.trans hp,e⟩

theorem Supply.res [Finite X] (h : Supply L T p) (hr : L.Res T M U) :
    Supply M U p := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw,e.trans hr⟩

theorem Supply.pull [Finite X] (h : Supply L T p)
    {f : Y → X} (hf : M.Local L f) : Supply M (fun y => T (f y)) p :=
  h.res (Layout.res_pull T hf)

theorem Supply.map [Dist S'] (h : Supply L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    Supply (L.map f) T (c * p) := by
  obtain ⟨W,hw,e⟩ := h
  refine ⟨W.map f, (W.cost_map_le f hf).trans (mul_le_mul_of_nonneg_left hw hc), ?_⟩
  rw [W.layout_map f]
  exact e.map f

theorem Supply.tmul (h : Supply L T p) (k : Supply M U q) :
    Supply (L.prod M) (tmul T U) (p + q) := by
  obtain ⟨V,hv,e⟩ := h
  obtain ⟨W,hw,e'⟩ := k
  have z := (V.append W).supply.pull (V.local_join W)
  rw [funext (fun p => V.tensor_join W p ℂ), Wires.cost_append] at z
  exact (z.res (e.tmul e')).mono (add_le_add hv hw)

theorem Layout.Pure.supply (h : L.Pure T) : Supply L T 0 := by
  let W := Wires.empty S
  let a : W.Index := fun i => Empty.elim i
  have hc : W.cost = 0 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.cost]
  have he : W.tensor ℂ a = 1 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.tensor, tpi]
  have z := W.supply.res
    (Layout.res_pull_mul _ (L.local_const W.layout a) h)
  simpa only [hc,he,one_mul] using z

theorem supply_wire (s t : S) (X : Type) [Finite X] :
    Supply (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [bits_subsingleton, mul_zero]
    have e : wire X ℂ = fun _ => 1 := funext fun p => isEmptyElim p.1
    rw [e]
    exact (Layout.pure_const ..).supply
  let W := Wires.single s t X
  let a (p : X × X) : W.Index := fun _ => p
  have ha : (Layout.wire s t X).Local W.layout a := fun _ _ _ h _ => h
  have hc : W.cost = dist s t * bits X := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    simp only [Wires.cost]
    change (∑ _ : W.E, dist s t * bits X) = _
    rw [Finset.sum_const, Finset.card_univ, hcard, one_nsmul]
  have he (p) : W.tensor ℂ (a p) = wire X ℂ p := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    change (∏ _ : W.E, wire X ℂ p) = _
    rw [Finset.prod_const, Finset.card_univ, hcard, pow_one]
  simpa only [hc,he] using W.supply.pull ha

theorem Supply.mul [Finite X] (h : Supply L T p) (k : Supply L T' q) :
    Supply L (fun x => T x * T' x) (p + q) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)

theorem supply_prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, Supply L (T i) (p i)) :
    Supply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem supply_tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, Supply (L i) (T i) (p i)) :
    Supply (Layout.pi L) (tpi T) (∑ i, p i) :=
  supply_prod (fun i _ => (h i).pull (Layout.local_eval L i))

theorem Supply.tpow [Finite X] (h : Supply L T p) (n : ℕ) :
    Supply (L.pow n) (tpow T n) (n * p) := by
  simpa using supply_tpi (fun _ : Fin n => h)

/-! ## Short sums -/

theorem Supply.short (h : Supply L T p) : ShortSupply L T p 0 :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

namespace ShortSupply

theorem zero (L : Layout S X) (p r : ℝ) : ShortSupply L 0 p r :=
  ⟨Empty, inferInstance, Empty.elim,
    by simp only [Fintype.card_empty, Nat.cast_zero]; positivity, fun i => i.elim, by simp⟩

theorem mono (h : ShortSupply L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    ShortSupply L T q d := by
  obtain ⟨I,inst,W,hc,hw,e⟩ := h
  exact ⟨I,inst,W,hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr),
    fun i => (hw i).mono hp,e⟩

theorem map [Dist S'] (h : ShortSupply L T p r) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    ShortSupply (L.map f) T (c * p) r := by
  obtain ⟨I,inst,W,hI,hw,e⟩ := h
  exact ⟨I,inst,W,hI,fun i => (hw i).map f hc hf,e⟩

theorem res [Finite X] (h : ShortSupply L T p r) (hr : L.Res T M U) :
    ShortSupply M U p r := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at hr
  obtain ⟨f,hf,e⟩ := hr
  obtain ⟨I,inst,W,hI,hw,he⟩ := h
  refine ⟨I,inst,fun i y => ∑ x, W i x * f (x,y), hI,
    fun i => (hw i).res (Layout.res_kernel (W i) hf), ?_⟩
  funext y
  simp only [e,he,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem pull [Finite X] (h : ShortSupply L T p r)
    {f : Y → X} (hf : M.Local L f) : ShortSupply M (fun y => T (f y)) p r :=
  h.res (Layout.res_pull T hf)

theorem tmul (h : ShortSupply L T p r) (k : ShortSupply M U q d) :
    ShortSupply (L.prod M) (tmul T U) (p + q) (r + d) := by
  obtain ⟨I,inst,V,hI,hv,rfl⟩ := h
  obtain ⟨J,inst',W,hJ,hw,rfl⟩ := k
  refine ⟨I × J, inferInstance, fun a => Tensor.tmul (V a.1) (W a.2), ?_,
    fun a => (hv a.1).tmul (hw a.2), ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hI hJ (by positivity) (by positivity)
  · funext a
    simp only [Fintype.sum_prod_type, tmul_apply, Finset.sum_apply]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]

theorem mul [Finite X] (h : ShortSupply L T p r) (k : ShortSupply L T' q d) :
    ShortSupply L (fun x => T x * T' x) (p + q) (r + d) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)

end ShortSupply

/-! ## Tensor price upper bounds -/

theorem Supply.tp [Finite X] (h : Supply L T p) : TP L T p :=
  fun ε hε => Filter.Eventually.of_forall fun n =>
    (h.tpow n).short.mono (by linarith only [mul_nonneg hε.le (Nat.cast_nonneg n)])
      (mul_nonneg hε.le (Nat.cast_nonneg n))

theorem Layout.Pure.tp [Finite X] (h : L.Pure T) : TP L T 0 := h.supply.tp

theorem Layout.At.tp [Finite X] {s : S} (h : L.At s T) : TP L T 0 := h.pure.tp

theorem Wires.tp (W : Wires S) : TP W.layout (W.tensor ℂ) W.cost := W.supply.tp

theorem tp_wire (s t : S) (X : Type) [Finite X] :
    TP (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) :=
  (supply_wire ..).tp

namespace TP

theorem mono (h : TP L T p) (hp : p ≤ q) : TP L T q := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.mono (by gcongr) le_rfl

theorem congr (h : TP L T p) (e : ∀ x, T x = T' x) : TP L T' p := funext e ▸ h

theorem of_forall_lt (h : ∀ q, p < q → TP L T q) : TP L T p := by
  intro ε hε
  filter_upwards [h (p + ε/2) (by linarith) _ (half_pos hε)] with n hn
  exact hn.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))

theorem zero (L : Layout S X) (p : ℝ) : TP L 0 p := by
  intro ε _
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have e : tpow (0 : X → ℂ) n = 0 := by funext x; simp [hn.ne']
  rw [e]
  exact ShortSupply.zero ..

theorem const (L : Layout S X) [Finite X] (c : ℂ) : TP L (fun _ => c) 0 :=
  (L.pure_const c).tp

theorem res [Finite X] (h : TP L T p) (hr : L.Res T M U) : TP M U p := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.res (hr.tpow n)

theorem pull [Finite X] (h : TP L T p) {f : Y → X} (hf : M.Local L f) :
    TP M (fun y => T (f y)) p := h.res (Layout.res_pull T hf)

theorem map [Dist S'] (h : TP L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    TP (L.map f) T (c * p) := by
  intro ε hε
  let δ := ε / (c+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : c * δ + δ = ε := by unfold δ; field_simp
  filter_upwards [h δ hδ] with n hn
  replace hn := hn.map f hc hf
  rw [Layout.pow, Layout.map_pi, ← mul_assoc, mul_add] at hn
  exact hn.mono (by gcongr; linarith) (by gcongr; linarith [mul_nonneg hc hδ.le])

theorem mul [Finite X] (h : TP L T p) (k : TP L T' q) :
    TP L (fun x => T x * T' x) (p + q) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with n hn kn
  have e : tpow (fun x => T x * T' x) n = fun x => tpow T n x * tpow T' n x := by
    funext x; simp [Finset.prod_mul_distrib]
  rw [e]
  exact (hn.mul kn).mono (le_of_eq (by ring)) (le_of_eq (by ring))

theorem tmul [Finite X] [Finite Y] (h : TP L T p) (k : TP M U q) :
    TP (L.prod M) (tmul T U) (p + q) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))

theorem smul [Finite X] (h : TP L T p) (c : ℂ) : TP L (c • T) p :=
  ((const L c).mul h).mono (zero_add p).le

theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, TP L (T i) (p i)) :
    TP L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const L 1
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, TP (L i) (T i) (p i)) :
    TP (Layout.pi L) (tpi T) (∑ i, p i) :=
  prod (fun i _ => (h i).pull (Layout.local_eval L i))

theorem tpow [Finite X] (h : TP L T p) (n : ℕ) :
    TP (L.pow n) (tpow T n) (n * p) := by
  simpa using tpi (fun _ : Fin n => h)

/-- Sum out a whole index, at no extra cost. -/
theorem contract [Finite X] [Fintype Y] {V : X × Y → ℂ} (h : TP (L.prod M) V p) :
    TP L (fun x => ∑ y, V (x,y)) p :=
  h.res (L.res_contract M V)

/-- Contract a wire. -/
theorem trace [Finite X] [Fintype Y] {s t : S} {V : X × Y × Y → ℂ}
    (h : TP (L.prod (Layout.wire s t Y)) V p) :
    TP L (fun x => ∑ y, V (x,y,y)) (p + dist s t * bits Y) := by
  refine (h.mul ((tp_wire s t Y).pull (L.local_snd _))).contract.congr (fun x => ?_)
  classical
  simp [wire,Fintype.sum_prod_type]

/-- Send an index computed locally at s as a parameter to t. -/
theorem send [Finite X] [Finite Y] {s t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) {g : X → Y} (hg : L.At s g) :
    TP L (fun x => V (x, g x)) (p + dist s t * bits Y) := by
  let := Fintype.ofFinite Y
  have hf : (L.prod (Layout.atom t Y)).Local (Layout.wire s t Y)
      (fun u => (g u.1,u.2)) :=
    (hg.local_atom.comp (L.local_fst _)).prod (L.local_snd _)
  refine (h.mul ((tp_wire s t Y).pull hf)).contract.congr (fun x => ?_)
  classical
  simp [wire]

/-- Move one leg from t to s, paying for a wire s-to-t. -/
theorem move [Finite X] [Finite Y] {t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) (s : S) :
    TP (L.prod (Layout.atom s Y)) V (p + dist s t * bits Y) := by
  let M := L.prod (Layout.atom s Y)
  have hf : (M.prod (Layout.atom t Y)).Local (L.prod (Layout.atom t Y))
      (fun u => (u.1.1,u.2)) := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hg : M.At s Prod.snd := fun _ _ h => h.2 rfl
  exact (h.pull hf).send hg

end TP

namespace Width

variable {A B : Set S}

theorem mono (h : Width A p) (hp : p ≤ q) : Width A q where
  nonneg := h.nonneg.trans hp
  tp f hf X := (h.tp f hf X).mono (mul_le_mul_of_nonneg_right hp (bits_nonneg X))

theorem subset (h : Width A p) (hB : B ⊆ A) : Width B p where
  nonneg := h.nonneg
  tp f hf X := h.tp f (fun i => hB (hf i)) X

end Width

/-- If all summands are restrictions of a common resource, add them by
sharing a control index. -/
theorem TP.sum_res [Finite X] [Finite Y] (h : TP L T p)
    {I : Type} [Fintype I] {U : I → Y → ℂ} {w : ℝ}
    (hw : Width (L.supp ∪ M.supp) w)
    (hr : ∀ i, L.Res T M (U i)) :
    TP M (fun y => ∑ i, U i y) (p + w * bits I) := by
  let s := (L.finite_supp.union M.finite_supp).toFinset
  have he : (s : Set S) = L.supp ∪ M.supp := by simp [s]
  have hw' := hw.tp (fun i : s => (i:S))
    (by rw [← he]; exact fun i => i.property) I
  exact (h.tmul hw').res
    (Layout.res_sum_shared s
      (by rw [he]; exact Set.subset_union_left)
      (by rw [he]; exact Set.subset_union_right) hr)

end OAI.NumberTheory.Transcendence.Tensor
end

-- Tensor/Price/Power.lean
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X Y I : Type} [Dist S] {L : Layout S X} {T : X → ℂ}
variable {p q r d : ℝ}

namespace ShortSupply

theorem congr (h : ShortSupply L T p r) {U : X → ℂ} (e : ∀ x, T x = U x) :
    ShortSupply L U p r := funext e ▸ h

theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p r : I → ℝ}
    (h : ∀ i ∈ s, ShortSupply L (T i) (p i) (r i)) :
    ShortSupply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply.short
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, ShortSupply L (T i) p r) :
    ShortSupply L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold ShortSupply at h
  choose J fin U hc hu he using h
  refine ⟨Σ i, J i, inferInstance, fun a => U a.1 a.2, ?_, fun a => hu a.1 a.2, ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ ∑ _i : I, (2:ℝ)^r := Finset.sum_le_sum (fun i _ => hc i)
      _ = (Fintype.card I : ℝ) * _ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits _) (by positivity)
  · funext x
    simp only [Fintype.sum_sigma, he, Finset.sum_apply]

theorem format [Finite X] (L : Layout S X) (T : X → ℂ) :
    ShortSupply L T 0 (bits X) := by
  classical
  let := Fintype.ofFinite X
  let U (i x : X) := T i * (if x = i then (1 : ℂ) else 0)
  refine ⟨X, inferInstance, U, card_le_rpow_bits _, ?_, ?_⟩
  · exact fun i => ((L.pure_const (T i)).mul
      (Layout.pure_eq L.local_id (L.local_const L i))).supply
  · funext x; simp [U]

theorem pow_add [Finite X] {m n : ℕ}
    (h : ShortSupply (L.pow m) (tpow T m) p r)
    (k : ShortSupply (L.pow n) (tpow T n) q d) :
    ShortSupply (L.pow (m+n)) (tpow T (m+n)) (p+q) (r+d) := by
  have hf : (L.pow (m+n)).Local (L.pow m) (fun x i => x (Fin.castAdd n i)) :=
    fun _ _ _ e i => e _
  have hg : (L.pow (m+n)).Local (L.pow n) (fun x i => x (Fin.natAdd m i)) :=
    fun _ _ _ e i => e _
  exact ((h.pull hf).mul (k.pull hg)).congr
    (fun x => (Fin.prod_univ_add (fun i => T (x i))).symm)

theorem pow_mul [Finite X] {m n : ℕ}
    (h : ShortSupply ((L.pow n).pow m) (tpow (tpow T n) m) p r) :
    ShortSupply (L.pow (m*n)) (tpow T (m*n)) p r := by
  have hf : (L.pow (m*n)).Local ((L.pow n).pow m)
      (fun x i j => x (finProdFinEquiv (i,j))) :=
    fun _ _ _ e i j => e _
  refine (h.pull hf).congr (fun x => ?_)
  simpa only [Fintype.prod_prod_type,tpow_apply] using
    (finProdFinEquiv.prod_comp (fun i => T (x i)))

end ShortSupply

def Rate (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, ShortSupply (L.pow n) (tpow T n) (p*n+c) (r*n+c)

theorem Rate.mono (h : Rate L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    Rate L T q d := by
  obtain ⟨c,h⟩ := h
  exact ⟨c, fun n => (h n).mono (by gcongr) (by gcongr)⟩

/-- Supply along any slope pair on a finite initial segment. -/
theorem shortSupply_initial [Finite X] (L : Layout S X) (T : X → ℂ)
    (p r : ℝ) (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i < n,
      ShortSupply (L.pow i) (tpow T i) (p*i+c) (r*i+c) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨c,hc,h⟩ := ih
    let x := - (p*n)
    let y := bits (Fin n → X) - r*n
    let z := max c (max x y)
    have hcz : c ≤ z := le_max_left ..
    refine ⟨z,hc.trans hcz,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact (h i hi).mono (by gcongr) (by gcongr)
    · have hx : x ≤ z := le_max_of_le_right (le_max_left ..)
      have hy : y ≤ z := le_max_of_le_right (le_max_right ..)
      unfold x at hx
      unfold y at hy
      exact (ShortSupply.format ..).mono (by linarith) (by linarith)

theorem TP.rate [Finite X] (h : TP L T p) (ε : ℝ) (hε : 0 < ε) :
    Rate L T (p+ε) ε := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (h ε hε)
  obtain ⟨c,hc,h⟩ := shortSupply_initial L T (p+ε) ε n
  refine ⟨c,fun i => ?_⟩
  rcases lt_or_ge i n with hi|hi
  · exact h i hi
  · exact (hn i hi).mono (le_add_of_nonneg_right hc) (le_add_of_nonneg_right hc)

theorem TP.of_rate (h : ∀ ε : ℝ, 0 < ε → Rate L T (p+ε) ε) : TP L T p := by
  intro ε hε
  obtain ⟨c,h⟩ := h _ (half_pos hε)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ)
      (Filter.eventually_ge_atTop (c / (ε/2)))] with n hn
  have hcn : c ≤ n * (ε/2) := (div_le_iff₀ (half_pos hε)).mp hn
  exact (h n).mono (by linarith) (by linarith)

theorem Rate.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : Rate (L.pow m) (tpow T m) (p*m) (r*m)) :
    Rate L T p r := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,_,k⟩ := shortSupply_initial L T p r m
  refine ⟨c+d,?_⟩
  intro n
  obtain ⟨a,b,hb,rfl⟩ : ∃ a b, b < m ∧ n = a*m + b :=
    ⟨_,_, Nat.mod_lt n hm, (Nat.div_add_mod' n m).symm⟩
  push_cast
  exact ((h a).pow_mul.pow_add (k b hb)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))

theorem TP.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : TP (L.pow m) (Tensor.tpow T m) (m * p)) : TP L T p := by
  refine TP.of_rate (fun ε hε => Rate.of_tpow hm ?_)
  exact (h.rate (ε * m) (by positivity)).mono (le_of_eq (by ring)) le_rfl

/-- Pool equal letters of a word together for supply estimates. -/
theorem ShortSupply.word [Finite X] [Fintype I]
    {Tp : I → X → ℂ} {p r c : I → ℝ}
    (h : ∀ i (n : ℕ),
      ShortSupply (L.pow n) (tpow (Tp i) n) (p i*n + c i) (r i*n + c i))
    {n : ℕ} (f : Fin n → I) :
    ShortSupply (L.pow n) (tpi fun j => Tp (f j))
      ((∑ j, p (f j)) + ∑ i, c i) ((∑ j, r (f j)) + ∑ i, c i) := by
  classical
  let V (i : I) (x : Fin n → X) := ∏ j : {j // f j = i}, Tp (f j.val) (x j)
  have hi (i : I) :
      ShortSupply (L.pow n) (V i)
        ((∑ j : {j // f j = i}, p (f j.val)) + c i)
        ((∑ j : {j // f j = i}, r (f j.val)) + c i) := by
    let m := Fintype.card {j // f j = i}
    let e : Fin m ≃ {j // f j = i} := (Fintype.equivFin _).symm
    have ha : (L.pow n).Local (L.pow m) (fun x j => x (e j)) :=
      fun _ _ _ k j => k _
    have hz (d : I → ℝ) : ∑ j : {j // f j = i}, d (f j.val) = d i*m := by
      simp [show ∀ j : {j // f j = i}, f j.val = i from Subtype.property, m, mul_comm]
    rw [hz,hz]
    exact ((h i m).pull ha).congr (fun x =>
      Fintype.prod_equiv e _ _ (fun j => by rw [(e j).property]))
  have z := ShortSupply.prod (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => p (f j)),
      Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => r (f j))] at z
  exact z.congr (fun x => Fintype.prod_fiberwise f (fun j => Tp (f j) (x j)))

theorem Rate.sum [Finite X] [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, Rate L (T i) p r) :
    Rate L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold Rate at h
  obtain ⟨c,h⟩ := Classical.axiomOfChoice h
  refine ⟨∑ i, c i, fun n => ?_⟩
  have hw (f : Fin n → I) :
      ShortSupply (L.pow n) (tpi fun j => T (f j)) (p*n + ∑ i, c i) (r*n + ∑ i, c i) := by
    simpa [mul_comm] using
      ShortSupply.word (p := fun _ => p) (r := fun _ => r) (c := c) h f
  have hz := ShortSupply.sum hw
  rw [bits_fun, Nat.card_fin] at hz
  exact (hz.mono le_rfl (le_of_eq (by ring))).congr
    (fun x => (Fintype.prod_sum (fun j i => T i (x j))).symm)

/-- An upper bound from arbitrarily good growing blocks. -/
theorem tp_of_blocks [Finite X]
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → ℂ),
        0 < n ∧ bits I ≤ ε * n ∧
        (∀ i, TP (L.pow n) (U i) ((p+ε)*n)) ∧
        (∀ x, tpow T n x = ∑ i, U i x)) :
    TP L T p := by
  refine TP.of_rate (fun ε hε => ?_)
  obtain ⟨n,I,inst,U,hn,hI,hu,e⟩ := h _ (half_pos hε)
  refine Rate.of_tpow hn ?_
  rw [funext e]
  exact (Rate.sum (fun i => (hu i).rate (ε/2*n) (by positivity))).mono
    (le_of_eq (by ring)) (by linarith)

end OAI.NumberTheory.Transcendence.Tensor
end

-- Tensor/Price/Sums.lean
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {I : Type} {n : ℕ}

def wordType (f : Fin n → I) (i : I) : Fin (n+1) :=
  ⟨Nat.card {j // f j = i}, Nat.lt_succ_of_le (by
    simpa using Nat.card_le_card_of_injective
      (fun j : {j // f j = i} => j.val) Subtype.val_injective)⟩

theorem perm_of_wordType_eq {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, g (e j) = f j := by
  classical
  have hc (i : I) : Fintype.card {j // f j = i} = Fintype.card {j // g j = i} := by
    simp only [← Nat.card_eq_fintype_card]
    exact congrArg Fin.val (congrFun h i)
  exact ⟨_, Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq (hc i))⟩

open Filter in
theorem eventually_poly_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (↑(n+1 : ℕ) : ℝ)^k ≤ (2:ℝ)^(ε*n) := by
  let r := (2:ℝ)^ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have hr0 : 0 < r := zero_lt_one.trans hr
  have he : ∀ᶠ m : ℕ in atTop, (m:ℝ)^k / r^m ≤ 1/r :=
    (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
      (ge_mem_nhds (by positivity))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with n hn
  have h := (div_le_iff₀ (pow_pos hr0 (n+1))).mp hn
  rwa [pow_succ', ← mul_assoc, one_div, inv_mul_cancel₀ hr0.ne', one_mul,
       show r = (2:ℝ)^ε from rfl, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at h

open Filter in
theorem eventually_bits_types (I : Type) [Finite I] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, bits (I → Fin (n+1)) ≤ ε*n := by
  classical
  let := Fintype.ofFinite I
  filter_upwards [eventually_poly_le (Fintype.card I) hε] with n hn
  rw [bits_le_iff, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact hn

/-- Kraft length of a word is at least log size of its type class. -/
theorem bits_wordType_fiber [Fintype I] (f : Fin n → I)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1) :
    bits {g // wordType g = wordType f} ≤ ∑ j, ℓ (f j) := by
  classical
  let len (g : Fin n → I) := ∑ j, ℓ (g j)
  let W (g : Fin n → I) := (2:ℝ)^(-len g)
  have hw : ∑ g, W g ≤ 1 := by
    calc
      _ = ∑ g : Fin n → I, ∏ j, (2:ℝ)^(-ℓ (g j)) := by
        simp only [W,len, ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), Finset.sum_neg_distrib]
      _ = (∑ i, (2:ℝ)^(-ℓ i))^n := by
        simpa using (Fintype.prod_sum (fun (_ : Fin n) i => (2:ℝ)^(-ℓ i))).symm
      _ ≤ _ := pow_le_one₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hℓ
  let weight (a : I → Fin (n+1)) := ∑ g : {g // wordType g = a}, W g
  have ha : weight (wordType f) ≤ 1 := by
    have hsum : ∑ a, weight a ≤ 1 :=
      (Fintype.sum_fiberwise wordType W).trans_le hw
    have hnon (a) : 0 ≤ weight a :=
      Finset.sum_nonneg (fun _ _ => by unfold W; positivity)
    exact (Finset.single_le_sum (fun a _ => hnon a) (Finset.mem_univ _)).trans hsum
  have eq (g : {g // wordType g = wordType f}) : W g = W f := by
    obtain ⟨e,he⟩ := perm_of_wordType_eq g.property
    have : len g = len f := Fintype.sum_equiv e _ _ (fun j => congrArg ℓ (he j).symm)
    simp only [W,this]
  simp only [weight,eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
  dsimp only [W,len] at ha
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv] at ha
  have : Nonempty {g // wordType g = wordType f} := ⟨⟨f,rfl⟩⟩
  rw [bits_le_iff]
  simpa using (div_le_iff₀ (by positivity)).mp ha

variable {S X : Type} [Dist S] {L : Layout S X}

omit [Dist S] in
/-- Products of the same type are mutual restrictions by local permutation. -/
theorem res_of_wordType_eq [Finite X] {f g : Fin n → I} (h : wordType f = wordType g)
    (L : Layout S X) (T : I → X → ℂ) :
    (L.pow n).Res (tpi fun j => T (f j)) (L.pow n) (tpi fun j => T (g j)) := by
  obtain ⟨e,he⟩ := perm_of_wordType_eq h
  have ha : (L.pow n).Local (L.pow n) (fun x j => x (e j)) := fun _ _ _ h j => h _
  have eq : (fun x => tpi (fun j => T (f j)) (fun j => x (e j))) =
      tpi (fun j => T (g j)) := by
    funext x
    exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])
  rw [← eq]
  exact Layout.res_pull _ ha

variable [Finite X] {w p q : ℝ}

/-- Assign each summand a length. Pay width times length. -/
theorem tp_sum_length [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1)
    (h : ∀ i, TP L (T i) (p - w * ℓ i)) :
    TP L (fun x => ∑ i, T i x) p := by
  classical
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n,hn,hcard⟩ :=
    ((Filter.eventually_gt_atTop 0).and (eventually_bits_types I hε)).exists
  let U (f : Fin n → I) := tpi (fun j => T (f j))
  let V (a : I → Fin (n+1)) (x : Fin n → X) :=
    ∑ f : {f // wordType f = a}, U f x
  refine ⟨n, I → Fin (n+1), inferInstance, V, hn, hcard, ?_, ?_⟩
  · intro a
    rcases isEmpty_or_nonempty {f // wordType f = a} with he | hne
    · exact (TP.zero _ _).congr (fun x => by simp [V])
    obtain ⟨⟨f,rfl⟩⟩ := hne
    have hu := TP.tpi (fun j => h (f j))
    have hw' : Width ((L.pow n).supp ∪ (L.pow n).supp) w :=
      hw.subset (Set.union_subset (L.supp_pow n) (L.supp_pow n))
    have hv := hu.sum_res hw' (fun g : {g // wordType g = wordType f} =>
      res_of_wordType_eq g.property.symm L T)
    refine hv.mono ?_
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (bits_wordType_fiber f ℓ hℓ) hw.nonneg,
                   mul_nonneg hε.le (Nat.cast_nonneg n)]
  · intro x
    exact (Fintype.prod_sum (fun j i => T i (x j))).trans
      (Fintype.sum_fiberwise wordType (fun f => U f x)).symm

/-- Uniform sum bound. -/
theorem TP.sum [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i, TP L (T i) p) :
    TP L (fun x => ∑ i, T i x) (p + w * bits I) := by
  refine tp_sum_length hw (fun _ => bits I) ?_ (fun i => (h i).mono (by linarith))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (card_le_rpow_bits _)

/-- Sharp sum bound, in exponential form. -/
theorem TP.sum_sharp [Fintype I] {T : I → X → ℂ} {p : I → ℝ}
    (hw : Width L.supp w) (hw0 : 0 < w)
    (h : ∀ i, TP L (T i) (p i))
    (hq : ∑ i, (2:ℝ)^(p i/w) ≤ (2:ℝ)^(q/w)) :
    TP L (fun x => ∑ i, T i x) q := by
  refine tp_sum_length hw (fun i => q/w - p i/w) ?_ (fun i => (h i).mono ?_)
  · simp only [neg_sub, Real.rpow_sub (by norm_num : (0:ℝ)<2), ← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hq
  · exact le_of_eq (by field_simp; ring)

theorem TP.sum_finset {s : Finset I} {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i ∈ s, TP L (T i) p) :
    TP L (fun x => ∑ i ∈ s, T i x) (p + w * Real.logb 2 s.card) := by
  have h' := TP.sum hw (fun i : s => h i i.property)
  rw [bits_eq, Fintype.card_coe] at h'
  exact h'.congr (fun x =>
    (s.sum_subtype (p := (· ∈ s)) (fun _ => Iff.rfl) (fun i => T i x)).symm)

theorem TP.add {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T + U) (max p q + w) := by
  let V (i : Bool) := if i then T else U
  have hv : ∀ i, TP L (V i) (max p q) := by
    intro i
    cases i
    · exact k.mono (le_max_right ..)
    · exact h.mono (le_max_left ..)
  have z := TP.sum hw hv
  rw [bits_bool,mul_one] at z
  exact z.congr (fun x => by simp [V])

theorem TP.neg {T : X → ℂ} (h : TP L T p) : TP L (-T) p := by
  simpa using h.smul (-1)

theorem TP.sub {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T - U) (max p q + w) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg hw

end OAI.NumberTheory.Transcendence.Tensor
end

-- Shared/ZariskiCurve.lean
noncomputable section

namespace OAI.NumberTheory.Transcendence

/-! ## Port from ZariskiCurve -/

variable {K ι : Type*} [Field K]

/-- Affine Zariski closure expressed by polynomial equations in the coordinates. -/
def zcl (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ p : MvPolynomial ι K, (∀ y ∈ S, MvPolynomial.eval y p = 0) →
    MvPolynomial.eval x p = 0}

theorem subset_zcl (S : Set (ι → K)) : S ⊆ zcl S :=
  fun x hx _ hp ↦ hp x hx

/-- Substitution into a polynomial equation transports vanishing along any
polynomial map of affine coordinate spaces. -/
theorem mapsTo_zcl_of_polynomial {κ : Type*}
    (f : κ → MvPolynomial ι K) {S : Set (ι → K)} {T : Set (κ → K)}
    (hf : Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) S T) :
    Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) (zcl S)
      (zcl T) := by
  intro x hx p hp
  change MvPolynomial.eval (MvPolynomial.eval x ∘ f) p = 0
  rw [MvPolynomial.eval_assoc]
  apply hx
  intro y hy
  rw [← MvPolynomial.eval_assoc]
  exact hp _ (hf hy)

/-- A polynomial curve contained in `S` away from zero specializes to a point
of its Zariski closure. This also applies to curves arising from local Laurent
weights when their total exponents on the support are nonnegative. -/
theorem polynomialCurve_zero_mem_zcl [Infinite K]
    (c : ι → Polynomial K) {S : Set (ι → K)}
    (hc : ∀ t : K, t ≠ 0 → (fun i ↦ (c i).eval t) ∈ S) :
    (fun i ↦ (c i).eval 0) ∈ zcl S := by
  intro p hp
  let f : Polynomial K := p.eval₂ Polynomial.C c
  have heval (t : K) : f.eval t = MvPolynomial.eval (fun i ↦ (c i).eval t) p := by
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext; simp
    rw [show f = p.eval₂ Polynomial.C c from rfl, MvPolynomial.polynomial_eval_eval₂, hC,
      MvPolynomial.eval₂_id]
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0 : K)).infinite_compl.mono
    intro t ht
    exact (heval t).trans (hp _ (hc t ht))
  rw [← heval, hf, Polynomial.eval_zero]
end OAI.NumberTheory.Transcendence
end

-- Shared/PowerSpan.lean
section
namespace OAI.NumberTheory.Transcendence

section
variable {K : Type*} [Field K]

/-- Every linear subspace of a finite-dimensional coordinate space is affine
Zariski closed. -/
theorem zcl_submodule {κ : Type*} [Fintype κ] (U : Submodule K (κ → K)) :
    zcl (U : Set (κ → K)) = U := by
  classical
  apply Set.Subset.antisymm _ (subset_zcl _)
  intro x hx
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x).mp
  intro f hf
  let e (i : κ) : κ → K := fun j ↦ if i = j then 1 else 0
  let p : MvPolynomial κ K := ∑ i, MvPolynomial.C (f (e i)) * MvPolynomial.X i
  have hp (y : κ → K) : MvPolynomial.eval y p = f y := by
    have hy : ∑ i, y i • e i = y := by
      ext j
      simp [e, Finset.sum_apply, Pi.smul_apply, mul_ite]
    simpa [p, mul_comm] using congrArg f hy
  rw [← hp x]
  apply hx p
  intro y hy
  rw [hp]
  exact (Submodule.mem_dualAnnihilator f).mp hf y hy

end

namespace Tensor

variable {ι K : Type} [Field K]

/-- Membership in the affine Zariski closure preserves linear-span constraints
on the coordinates of each tensor power. -/
theorem tpow_mem_span_of_zcl [Fintype ι] {S : Set (ι → K)}
    {x : ι → K} (hx : x ∈ zcl S) (n : ℕ) :
    tpow x n ∈ Submodule.span K ((fun y => tpow y n) '' S) := by
  classical
  let f (w : Fin n → ι) : MvPolynomial ι K := ∏ j, MvPolynomial.X (w j)
  let U := Submodule.span K ((fun y => tpow y n) '' S)
  have heval (y : ι → K) (w : Fin n → ι) : MvPolynomial.eval y (f w) = tpow y n w := by
    simp [f, tpow]
  have hm : Set.MapsTo (fun y w ↦ MvPolynomial.eval y (f w)) S (U : Set _) := by
    intro y hy
    simp only [heval]
    exact Submodule.subset_span ⟨y, hy, rfl⟩
  have hh := mapsTo_zcl_of_polynomial f hm hx
  simp only [zcl_submodule, heval] at hh
  exact hh

end Tensor
end OAI.NumberTheory.Transcendence
end

-- Tensor/Dual/Symmetric.lean
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor

variable {I K : Type} {n : ℕ}

/-- Symmetry of a tensor, i.e., invariance under permutations of the copies. -/
def IsSymmetric (T : (Fin n → I) → K) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → I), T (w ∘ σ) = T w

theorem isSymmetric_tpow [CommMonoid K] (x : I → K) (n : ℕ) :
    IsSymmetric (tpow x n) :=
  fun σ w => Equiv.prod_comp σ (x ∘ w)

theorem IsSymmetric.factor [Nonempty K] {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    ∃ f, T = f ∘ wordType := by
  apply (Function.factorsThrough_iff T).mp
  intro w w' h
  obtain ⟨σ, hσ⟩ := perm_of_wordType_eq h
  have : w = w' ∘ σ := (funext hσ).symm
  rw [this]
  exact hT σ w'

section Linear
variable [Field K]

def symmetricSpace (I K : Type) (n : ℕ) [Field K] :
    Submodule K ((Fin n → I) → K) where
  carrier := {T | IsSymmetric T}
  zero_mem' _ _ := rfl
  add_mem' hf hg σ w := congrArg₂ (· + ·) (hf σ w) (hg σ w)
  smul_mem' c _ hf σ w := congrArg (c • ·) (hf σ w)

theorem span_le_symmetricSpace {A : Set ((Fin n → I) → K)} (hA : ∀ T ∈ A, IsSymmetric T) :
    Submodule.span K A ≤ symmetricSpace I K n :=
  Submodule.span_le.mpr fun T => hA T

theorem finrank_symmetricSpace_le [Finite I] :
    Module.finrank K (symmetricSpace I K n) ≤ (n + 1)^Nat.card I := by
  let L := LinearMap.funLeft K K (@wordType I n)
  have h : symmetricSpace I K n ≤ LinearMap.range L := by
    intro T hT
    obtain ⟨f, rfl⟩ := IsSymmetric.factor hT
    exact ⟨f, rfl⟩
  apply (Submodule.finrank_mono h).trans
  apply L.finrank_range_le.trans
  classical
  let := Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card]

theorem compress_span [Finite I] {A : Set ((Fin n → I) → K)}
    (hA : ∀ T ∈ A, IsSymmetric T) {U} (hU : U ∈ Submodule.span K A) :
    ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
      k ≤ (n + 1)^Nat.card I ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  obtain ⟨T, hT, h, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K A
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K (v := T) (x := U)).mp (h.symm ▸ hU)
  refine ⟨_, T, c, ?_, hT, hc.symm⟩
  exact (Submodule.finrank_mono (span_le_symmetricSpace hA)).trans finrank_symmetricSpace_le

open MvPolynomial

theorem IsSymmetric.mem_span_tpow [Finite I] [Infinite K]
    {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    T ∈ Submodule.span K (Set.range fun x => tpow x n) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨f, rfl⟩ := hT.factor
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).mp
  intro φ hφ
  let H := I → Fin (n+1)
  let e (h : H) (w) : K := if h = wordType w then 1 else 0
  have formula (g : H → K) :
      φ (g ∘ wordType) = ∑ h, φ (e h) * g h := by
    rw [show g ∘ wordType = ∑ h, g h • e h by ext; simp [e, H], map_sum]
    simp [mul_comm]
  let d (h : H) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => h i
  have inj : Function.Injective d := by
    intro h h' he
    exact _root_.funext fun i =>
      Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective he) i)
  have eq : ∑ h, monomial (d h) (φ (e h)) = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_sum, eval_monomial, map_zero]
    rw [← formula (fun h => (d h).prod (fun i j => x i ^ j))]
    apply (Submodule.mem_dualAnnihilator φ).mp hφ
    refine Submodule.subset_span ⟨x, ?_⟩
    funext w
    simp only [tpow_apply, Function.comp_apply]
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simpa [d, wordType, Nat.card_eq_fintype_card] using (Fintype.prod_fiberwise' w x).symm
  rw [formula]
  apply Finset.sum_eq_zero
  intro h _
  have hz : φ (e h) = 0 := by
    simpa [MvPolynomial.coeff_sum, coeff_monomial, inj.eq_iff, H] using congrArg (fun p : MvPolynomial I K => p.coeff (d h)) eq
  rw [hz, zero_mul]

end Linear

open Filter

variable [Finite I]

/-- Span compression at arbitrarily small rate. -/
theorem eventually_compress [Field K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Set ((Fin n → I) → K)),
      (∀ T ∈ A, IsSymmetric T) → ∀ U ∈ Submodule.span K A,
      ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
        bits (Fin k) ≤ ε*n ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  filter_upwards [eventually_poly_le (Nat.card I) hε] with n hn
  intro A hA U hU
  obtain ⟨k, T, c, hk, hT, heq⟩ := compress_span hA hU
  refine ⟨k, T, c, ?_, hT, heq⟩
  rcases isEmpty_or_nonempty (Fin k) with h | h
  · rw [bits_subsingleton]
    positivity
  · rw [bits_le_iff, Fintype.card_fin]
    apply le_trans _ hn
    exact_mod_cast hk

variable {S : Type} [Dist S]

/-- A uniform price bound for the span of a family of cheap symmetric
tensors (possibly priced after a linear map). -/
theorem eventually_tp_span {w ε : ℝ} (hw : 0 ≤ w) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Type) [Finite X] (L : Layout S X), Width L.supp w →
      ∀ (f : ((Fin n → I) → ℂ) →ₗ[ℂ] (X → ℂ)) (p : ℝ) (A : Set ((Fin n → I) → ℂ)),
      (∀ T ∈ A, IsSymmetric T) → (∀ T ∈ A, TP L (f T) p) →
      ∀ U ∈ Submodule.span ℂ A, TP L (f U) (p + ε*n) := by
  filter_upwards [eventually_compress (I := I) (K := ℂ)
    (show 0 < ε / (w+1) by positivity)] with n hn
  intro X _ L hL f p A hsym hA U hU
  obtain ⟨k, T, c, hk, hT, rfl⟩ := hn A hsym U hU
  rw [map_sum]
  refine ((TP.sum hL fun i => (hA _ (hT i)).smul (c i)).mono ?_).congr ?_
  · gcongr 1
    calc
      w * bits (Fin k) ≤ (w+1) * (ε / (w+1) * n) :=
        mul_le_mul (by linarith) hk (bits_nonneg _) (by linarith)
      _ = ε * n := by field_simp
  · simp

/-- Price sublevels are Zariski closed. -/
theorem TP.of_mem_zcl {L : Layout S I} {p : ℝ}
    {A : Set (I → ℂ)} (hA : ∀ T ∈ A, TP L T p)
    {U} (hU : U ∈ zcl A) :
    TP L U p := by
  let := Fintype.ofFinite I
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n, hn, h⟩ :=
    ((eventually_gt_atTop 0).and (eventually_compress (I := I) (K := ℂ) hε)).exists
  obtain ⟨k, T, c, hk, hT, heq⟩ :=
    h _ (by rintro _ ⟨x, -, rfl⟩; exact isSymmetric_tpow x n) _ (tpow_mem_span_of_zcl hU n)
  refine ⟨n, Fin k, inferInstance, fun i => c i • T i, hn, hk, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx, he⟩ := hT i
    beta_reduce
    rw [← he]
    refine (((hA x hx).tpow n).smul (c i)).mono ?_
    rw [mul_comm]
    gcongr
    exact le_add_of_nonneg_right hε.le
  · intro x
    rw [heq, Finset.sum_apply]

end OAI.NumberTheory.Transcendence.Tensor
end

-- Tensor/Price/Width.lean
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X Y I J : Type}
variable [PseudoMetricSpace S]
open scoped Classical

/-! ### Sharing restrictions -/

/-- Use sharing on a bigger set of sites (carried as the image of `f`). -/
theorem TP.shared_of_subset [Finite I] [Finite J] [Nonempty J] [Finite X]
    {f : I → S} {g : J → S} {p : ℝ}
    (h : TP (Layout.shared f X) (shared I X ℂ) p) (hs : Set.range g ⊆ Set.range f) :
    TP (Layout.shared g X) (shared J X ℂ) p := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite I
  choose j hj using fun k => hs (Set.mem_range_self (f := g) k)
  let := Fintype.ofFinite J
  have : Nonempty I := Nonempty.map j inferInstance
  have hf : ((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
      (fun a k => a.1 (j k)) :=
    fun _ _ _ e k t => e.1 (j k) (t.trans (hj k).symm)
  apply h.res
  rw [Layout.res_iff]
  refine ⟨_, Layout.pure_eq hf (Layout.local_snd _ _), ?_⟩
  intro y
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul
    (fun z : J → X => if z = y then (1 : ℂ) else 0)

/-- Relabel injection. -/
theorem TP.shared_of_injective [Finite I] [Finite Y] {f : I → S} {p : ℝ}
    (h : TP (Layout.shared f Y) (shared I Y ℂ) p) (e : X ↪ Y) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : (Layout.shared f X).Local (Layout.shared f Y) (fun a i => e (a i)) :=
    fun _ _ _ g i t => congrArg _ (g i t)
  exact (h.pull hf).congr (by intro; simp [shared])

theorem TP.shared_of_block [Finite I] [Finite X] {f : I → S} {p : ℝ} {m : ℕ} (hm : 0 < m)
    (h : TP (Layout.shared f (Fin m → X)) (shared I (Fin m → X) ℂ) (m*p)) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : ((Layout.shared f X).pow m).Local (Layout.shared f (Fin m → X))
      (fun a i j => a j i) :=
    fun _ _ _ g i t => funext fun j => g j i t
  refine TP.of_tpow hm ((h.pull hf).congr (fun x => ?_))
  simp only [shared, tpow_apply, funext_iff]
  rw [Finset.prod_boole]
  congr 1
  simp only [Finset.mem_univ, forall_const]
  grind

theorem width_range [Finite I] {f : I → S} {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ X : Type, [Finite X] →
      TP (Layout.shared f X) (shared I X ℂ) (p * bits X)) :
    Width (Set.range f) p where
  nonneg := hp
  tp {J} _ g hg X _ := by
    rcases isEmpty_or_nonempty J with e|e
    · exact ((TP.const _ 1).congr (by simp [shared])).mono
        (mul_nonneg hp (bits_nonneg X))
    · exact (h X).shared_of_subset (by rintro _ ⟨j,rfl⟩; exact hg j)

theorem width_empty : Width (∅ : Set S) 0 := by
  exact (width_range (f := Empty.elim (C := S)) le_rfl
    (by intro X _; rw [zero_mul]; exact (TP.const _ 1).congr (by simp [shared]))).subset (Set.empty_subset _)

/-! ### Specializing a Laurent weighting -/

theorem TP.initial [Finite X] {L : Layout S X} (T : X → ℂ) (e : X → ℤ)
    (he : ∀ x, T x ≠ 0 → 0 ≤ e x) {p : ℝ}
    (h : ∀ z : ℂ, z ≠ 0 → TP L (fun x => T x * z ^ e x) p) :
    TP L (fun x => if e x = 0 then T x else 0) p := by
  let A := {u | TP L u p}
  let c (x : X) := Polynomial.C (T x) * Polynomial.X ^ (e x).toNat
  have H : TP L (fun x => (c x).eval 0) p := by
    apply TP.of_mem_zcl (A:=A) (fun _ a => a) (polynomialCurve_zero_mem_zcl c _)
    intro z hz
    apply (h z hz).congr
    intro x
    simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hx : T x = 0
    · simp [hx]
    rw [← zpow_natCast, Int.toNat_of_nonneg (he x hx)]
  refine H.congr (fun x => ?_)
  simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  by_cases hx : T x = 0
  · simp [hx]
  split
  · rename_i h0; simp [h0]
  · have := he x hx
    rw [zero_pow (by omega), mul_zero]

/-! ### Intercept-slope construction -/

namespace SharingCycle

variable {n q : ℕ}

abbrev Label (q : ℕ) := Fin q × Fin q

/-- A position on a line determined by a label. -/
def atTime (x : Label q) (i : ℕ) : ℕ := x.1.val + i*x.2.val

abbrev Track (n q : ℕ) := Fin ((n+2)*q)

def packet (i : Fin n) (x : Label q) : Track n q :=
  ⟨atTime x (i.val+1), by
    unfold atTime
    calc
      _ < q + (n+1)*q := Nat.add_lt_add_of_lt_of_le x.1.isLt
        (Nat.mul_le_mul (by omega) x.2.isLt.le)
      _ = _ := by ring⟩

abbrev Scene (n q : ℕ) := Fin (n+1) → Label q

/-- Nonzero entry of the wire restriction. -/
def valid (x : Scene n q) : Prop :=
  (x (Fin.last n)).2 = (x 0).2 ∧
  ∀ i : Fin n, packet i (x i.castSucc) = packet i (x i.succ)

/-- Total slope equals final minus initial position. -/
theorem valid.sum {x : Scene n q} (h : valid x) :
    ∑ i, ((x i).2.val : ℤ) =
      atTime (x (Fin.last n)) (n+1) - (atTime (x 0) 0 : ℤ) := by
  let u (i : Fin (n+1)) : ℤ := atTime (x i) i.val
  let v (i : Fin (n+1)) : ℤ := atTime (x i) (i.val+1)
  have link (i : Fin n) : v i.castSucc = u i.succ :=
    congrArg (fun a : Track n q => (a.val : ℤ)) (h.2 i)
  have vel (i : Fin (n+1)) : ((x i).2.val : ℤ) = v i - u i := by
    unfold v u atTime
    push_cast
    ring
  change _ = v (Fin.last n) - u 0
  simp_rw [vel]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc v, Fin.sum_univ_succ u]
  simp_rw [link]
  ring

/-- Penalty via local terms. Last two terms are boundary terms. -/
def energy (x : Scene n q) : ℤ :=
  (∑ i, ((x i).2.val : ℤ)^2) +
    (2 * (x 0).2.val * (atTime (x 0) 0 : ℤ) + (n+1 : ℤ) * ((x 0).2.val : ℤ)^2) +
    (-2 * (x (Fin.last n)).2.val * (atTime (x (Fin.last n)) (n+1) : ℤ))

theorem valid.energy_eq {x : Scene n q} (h : valid x) :
    energy x = ∑ i, (((x i).2.val : ℤ) - (x 0).2.val)^2 := by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, h.sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold energy
  rw [h.1]
  push_cast
  ring

theorem valid.nonneg {x : Scene n q} (h : valid x) : 0 ≤ energy x := by
  rw [h.energy_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem zero_iff (x : Scene n q) : energy x = 0 ∧ valid x ↔ ∀ i j, x i = x j := by
  constructor
  · rintro ⟨e,h⟩
    have vel (i) : (x i).2 = (x 0).2 := by
      rw [h.energy_eq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at e
      have := e i (Finset.mem_univ _)
      rw [sq_eq_zero_iff, sub_eq_zero] at this
      exact Fin.ext (by exact_mod_cast this)
    have eq (i : Fin n) : x i.castSucc = x i.succ := by
      have hs := congrArg Fin.val (h.2 i)
      simp only [packet, atTime] at hs
      rw [vel i.castSucc, vel i.succ] at hs
      exact Prod.ext (Fin.ext (Nat.add_right_cancel hs))
        ((vel _).trans (vel _).symm)
    have eq0 (i) : x 0 = x i :=
      Fin.induction rfl (fun i e => e.trans (eq i)) i
    exact fun i j => (eq0 _).symm.trans (eq0 _)
  · intro g
    have h : valid x :=
      ⟨congrArg _ (g ..), fun i => congrArg _ (g ..)⟩
    refine ⟨?_,h⟩
    rw [h.energy_eq]
    exact Finset.sum_eq_zero fun i _ => by rw [g i 0]; simp

variable (f : Fin (n+1) → S)

theorem site (a : Label q → ℂ) (i : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => a (x i)) 0 := by
  apply Layout.At.tp (s := f i)
  exact fun _ _ h => congrArg _ (h i rfl)

theorem edge {A : Type} [Finite A] [DecidableEq A] (a : Label q → A) (i j : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => if a (x i) = a (x j) then 1 else 0)
      (dist (f i) (f j) * bits A) := by
  have hf : (Layout.shared f (Label q)).Local (Layout.wire (f i) (f j) A)
      (fun x => (a (x i), a (x j))) :=
    fun _ _ _ h => ⟨fun t => congrArg a (h i t), fun t => congrArg a (h j t)⟩
  refine ((tp_wire _ _ _).pull hf).congr (fun x => ?_)
  by_cases g : a (x i) = a (x j) <;> simp [wire,g]

def path : ℝ := ∑ i : Fin n, dist (f i.castSucc) (f i.succ)

theorem price_mask :
    TP (Layout.shared f (Label q)) (fun x => if valid x then 1 else 0)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  rw [path, Finset.sum_mul]
  refine ((edge f Prod.snd (Fin.last n) 0).mul
    (TP.prod (fun i _ => edge f (packet i) i.castSucc i.succ))).congr ?_
  intro x
  rw [Finset.prod_boole]
  by_cases e : (x (Fin.last n)).2 = (x 0).2 <;> simp [valid,e]

theorem price_weight {z : ℂ} (hz : z ≠ 0) :
    TP (Layout.shared f (Label q)) (fun x => z ^ energy x) 0 := by
  have core (s : Finset (Fin (n+1))) : TP (Layout.shared f (Label q))
      (fun x => z ^ ∑ i ∈ s, ((x i).2.val : ℤ)^2) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zpow_zero]
      exact TP.const _ _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, zpow_add₀ hz]
      simpa using (site f (fun a => z ^ (a.2.val : ℤ)^2) i).mul ih
  have first := site f (q:=q)
    (fun a => z ^ (2 * a.2.val * (atTime a 0 : ℤ) + (n+1 : ℤ) * (a.2.val : ℤ)^2)) 0
  have last := site f (q:=q)
    (fun a => z ^ (-2 * a.2.val * (atTime a (n+1) : ℤ))) (Fin.last n)
  simpa only [energy, zpow_add₀ hz, add_zero] using ((core Finset.univ).mul first).mul last

theorem price :
    TP (Layout.shared f (Label q)) (shared _ _ _)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  refine (TP.initial (L:=Layout.shared f (Label q))
    (fun x => if valid x then 1 else 0) energy ?_ ?_).congr ?_
  · simpa using (fun x h => valid.nonneg (x:=x) h)
  · intro z hz
    simpa only [add_zero] using (price_mask f (q:=q)).mul (price_weight f hz)
  · intro x
    simp [shared, ← zero_iff, ite_and]

end SharingCycle

/-! ### Amplification -/

variable {n : ℕ}

/-- Semiperimeter of a polygon. -/
def semiPerim (f : Fin (n+1) → S) : ℝ :=
  ((∑ i : Fin n, dist (f i.castSucc) (f i.succ)) + dist (f (Fin.last n)) (f 0)) / 2

theorem semiPerim_nonneg (f : Fin (n+1) → S) : 0 ≤ semiPerim f :=
  div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) dist_nonneg) (by norm_num)

open SharingCycle in
theorem width_polygon (f : Fin (n+1) → S) : Width (Set.range f) (semiPerim f) := by
  refine width_range (semiPerim_nonneg f) ?_
  intro X _
  rcases isEmpty_or_nonempty X with he|hne
  · exact (TP.zero _ _).congr (fun x => isEmptyElim (x 0))
  refine TP.of_forall_lt ?_
  intro p hp
  let d := path f * bits (Fin (n+2))
  let e := p - semiPerim f * bits X
  have he : 0 < e := sub_pos.mpr hp
  obtain ⟨k,hk⟩ := exists_nat_gt (max (d/(2*e)) 0)
  have hk0 : 0 < k := Nat.cast_pos.mp (lt_of_le_of_lt (le_max_right _ _) hk)
  have hd : d ≤ k*(2*e) := (div_le_iff₀ (by positivity : 0 < 2*e)).mp
    ((le_max_left (d/(2*e)) _).trans hk.le)

  let q := Nat.card (Fin k → X)
  have hbits : bits (Fin q) = k * bits X := by
    rw [← bits_congr (Finite.equivFin (Fin k → X)), bits_fun, Nat.card_fin]
  have htrack : bits (Track n q) = bits (Fin (n+2)) + k * bits X := by
    have hq : 0 < q := Nat.card_pos
    have : NeZero q := ⟨hq.ne'⟩
    exact (bits_congr (finProdFinEquiv.symm)).trans
      ((bits_prod _ _).trans (by rw [hbits]))

  refine TP.shared_of_block (m:=k+k) (by omega) ?_
  have eq : Nat.card (Fin (k+k) → X) = Nat.card (Label q) := by
    simp [Label, q, Nat.card_fun, pow_add]
  obtain ⟨g⟩ := Finite.card_eq.mp eq
  refine ((price f).shared_of_injective g.toEmbedding).mono ?_
  rw [hbits,htrack]
  push_cast
  unfold d e semiPerim path at hd
  unfold path
  linarith only [hd]

/-- A finite set of sites has a sharing cost. -/
theorem exists_width {A : Set S} (h : A.Finite) : ∃ w, Width A w := by
  rcases A.eq_empty_or_nonempty with e | hne
  · exact e.symm ▸ ⟨_, width_empty⟩
  let := h.fintype
  have : Nonempty A := hne.to_subtype
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.card A ≠ 0 from Nat.card_pos.ne')
  let e := (Finite.equivFinOfCardEq hn).symm
  let f (i : Fin (n+1)) := (e i).val
  refine ⟨_, (width_polygon f).subset (fun a ha => ?_)⟩
  exact ⟨e.symm ⟨a,ha⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩

theorem Layout.exists_width [Finite X] (L : Layout S X) : ∃ w, Width L.supp w :=
  Tensor.exists_width L.finite_supp

/-! ### Short polygons -/

theorem width_singleton (a : S) : Width ({a} : Set S) 0 := by
  simpa [semiPerim] using width_polygon (n:=0) (fun _ => a)

theorem width_pair (a b : S) : Width ({a,b} : Set S) (dist a b) := by
  refine ((width_polygon (n:=1) ![a,b]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,dist_comm b]

theorem width_triangle (a b c : S) :
    Width ({a,b,c} : Set S) (perim3 a b c) := by
  refine ((width_polygon (n:=2) ![a,b,c]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,perim3,Fin.sum_univ_succ]

variable {L : Layout S X} {p q : ℝ}

/-! ### Finiteness -/

theorem ShortSupply.tp [Finite X] {T : X → ℂ}
    (h : ShortSupply L T p q) {w : ℝ} (hw : Width L.supp w) :
    TP L T (p + w*q) := by
  obtain ⟨I,inst,U,hc,hu,he⟩ := h
  rcases isEmpty_or_nonempty I with e | e
  · rw [he, Fintype.sum_empty]
    exact TP.zero _ _
  have hi := (bits_le_iff I q).mpr hc
  refine ((TP.sum hw (fun i => (hu i).tp)).mono
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hw.nonneg))).congr ?_
  intro x; rw [he, Finset.sum_apply]

theorem tp_format [Finite X] {w : ℝ} (hw : Width L.supp w) (T : X → ℂ) :
    TP L T (w * bits X) := by
  simpa using (ShortSupply.format L T).tp hw

theorem exists_tp_format [Finite X] (L : Layout S X) :
    ∃ p, ∀ T, TP L T p := by
  obtain ⟨_,h⟩ := L.exists_width
  exact ⟨_, tp_format h⟩

end OAI.NumberTheory.Transcendence.Tensor
end

-- Tensor/Flat/Defs.lean
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical

/-- Gaussian mean width in the normalization of EP. -/
def width (S : Finset Plane) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian Plane)
  else 0
end OAI.NumberTheory.Transcendence.Tensor.Flat
end

-- Tensor/Flat/Profile.lean
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter Topology
open scoped Classical

abbrev sh (s : Finset Plane) (I : Type) := Layout.shared (fun x : s => x.val) I

/-- Exponential units (base two). We test only nonempty finite formats. -/
structure Profile where
  ρ {X : Type} (L : Layout Plane X) (T : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (T) : 0 ≤ ρ L T
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  mono {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y} {T U} :
    L.Res T M U → ρ M U ≤ ρ L T
  prod {I} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (T) :
    ρ (Layout.pi L) (tpi T) = ∏ i, ρ (L i) (T i)
  weak (s : Finset Plane) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X), L.supp ⊆ s →
    ∀ {I} [Fintype I] [Nonempty I] (T : I → X → ℂ), ∃ i,
      ρ L (∑ i, T i) ≤ ρ L (T i) * 2 ^ (c * bits I)

namespace Profile

variable (v : Profile) {s : Finset Plane}

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ}

lemma pull {f : Y → X} (hf : M.Local L f) (h : ∀ y, U y = T (f y)) : v.ρ M U ≤ v.ρ L T := by
  rw [funext h]
  exact v.mono (Layout.res_pull _ hf)

lemma equiv (e : Y ≃ X) (hf : M.Local L e) (h : ∀ y, U y = T (e y)) : v.ρ M U = v.ρ L T :=
  le_antisymm (v.pull hf h) (v.pull hf.symm (fun x => by rw [h, e.apply_symm_apply]))

lemma mul (L : Layout Plane X) (M : Layout Plane Y) (T U) :
    v.ρ (L.prod M) (tmul T U) = v.ρ L T * v.ρ M U := by
  let A (i : Bool) := cond i X Y
  have fa (i) : Finite (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  have ne (i) : Nonempty (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  let l (i : Bool) : Layout Plane (A i) := Bool.rec M L i
  let t (i : Bool) : A i → ℂ := Bool.rec U T i
  let e : (∀ i, A i) ≃ X × Y :=
    ⟨fun a => (a true, a false), fun p i => Bool.rec p.2 p.1 i,
      fun _ => funext (by rintro (_|_) <;> rfl), fun _ => rfl⟩
  rw [← v.equiv e (M := Layout.pi l) (U := tpi t), v.prod]

  · rw [Fintype.prod_bool]
  · exact fun _ _ _ h => ⟨h true, h false⟩
  · intro; rw [tpi_apply, Fintype.prod_bool]; rfl

lemma pow (L : Layout Plane X) (T) (n : ℕ) :
    v.ρ (L.pow n) (tpow T n) = v.ρ L T ^ n :=
  (v.prod _ _).trans (by simp)

lemma pure_le (h : M.Pure U) (hne : T ≠ 0) : v.ρ M U ≤ v.ρ L T := by
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := not_forall.mp (fun h => hne (funext h))
  simpa only [← mul_assoc, mul_inv_cancel₀ hx, one_mul] using
    v.mono (Layout.res_pull_mul T (M.local_const L x) ((M.pure_const (T x)⁻¹).mul h))

lemma one_le (L : Layout Plane X) (h : T ≠ 0) : 1 ≤ v.ρ L T := by
  rw [← pow_zero (v.ρ L T), ← v.pow]
  exact v.pure_le (((L.pow 0).pure_const 1).congr (fun x => by simp)) h

lemma le_one (h : L.Pure T) : v.ρ L T ≤ 1 := by
  rw [← pow_zero (v.ρ L T), ← v.pow]
  apply v.pure_le h
  intro hz
  simpa using congrFun hz (Classical.arbitrary _)

lemma smul_le (L : Layout Plane X) (T) (c : ℂ) : v.ρ L (c • T) ≤ v.ρ L T := by
  rw [show c • T = fun x => T x * c from funext (fun x => mul_comm ..)]
  exact v.mono (Layout.res_mul T (L.pure_const c))

def log (L : Layout Plane X) (T : X → ℂ) := Real.logb 2 (v.ρ L T)

lemma log_nn (L : Layout Plane X) (T : X → ℂ) : 0 ≤ v.log L T := by
  by_cases h : T = 0
  · simp [log, h, v.zero]
  exact Real.logb_nonneg (by norm_num) (v.one_le L h)

lemma rpow_log (L : Layout Plane X) (h : T ≠ 0) : (2:ℝ) ^ v.log L T = v.ρ L T :=
  Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le (v.one_le L h))

/-! ### Selector scaling -/

def shPrice (s : Finset Plane) (I : Type) := v.log (sh s I) (shared _ _ ℂ)

def overhead (s : Finset Plane) := v.shPrice s Bool

lemma overhead_nn (s : Finset Plane) : 0 ≤ v.overhead s := v.log_nn ..

lemma shared_ne (J I : Type) [Nonempty I] : shared J I ℂ ≠ 0 := fun h => by
  simpa [shared] using congrFun h (fun _ => Classical.arbitrary I)

lemma sh_pow (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] (n : ℕ) :
    v.shPrice s (Fin n → I) = n * v.shPrice s I := by
  unfold shPrice log
  rw [← Real.logb_pow, ← v.pow]
  refine congrArg _ (v.equiv (Equiv.piComm _) (fun _ _ _ h i j t => congrFun (h j t) i) ?_)
  intro y
  simp [shared, Finset.prod_boole, funext_iff]

  exact if_congr ⟨fun h i a b c d => h a b c d i, fun h a b c d i => h i a b c d⟩ rfl rfl

lemma sh_mono (s : Finset Plane) (h : bits X ≤ bits Y) :
    v.shPrice s X ≤ v.shPrice s Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [bits_le_iff, rpow_bits, Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans_le (v.one_le _ (shared_ne _ _)))
    (v.pull (f := fun a i => e (a i)) (fun _ _ _ h i t => congrArg e (h i t)) ?_)
  simp [shared]

lemma sh_eq (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] :
    v.shPrice s I = v.overhead s * bits I := by
  by_contra hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n, hn⟩ := exists_nat_gt (v.overhead s / |v.shPrice s I - v.overhead s * bits I|)
  rw [div_lt_iff₀ hp, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hn
  let m := ⌊n * bits I⌋₊
  have lo : (m:ℝ) ≤ n * bits I :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))
  have hi : n * bits I ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have h1 : m * v.overhead s ≤ n * v.shPrice s I := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun]

  have h2 : n * v.shPrice s I ≤ ↑(m + 1 : ℕ) * v.overhead s := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun]
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith only [h1, h2, mul_le_mul_of_nonneg_right lo (v.overhead_nn s),
    mul_le_mul_of_nonneg_right hi (v.overhead_nn s)]

lemma sh_eq_exp (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] :
    v.ρ (sh s I) (shared _ _ ℂ) = 2 ^ (v.overhead s * bits I) := by
  rw [← v.sh_eq]
  exact (v.rpow_log _ (shared_ne _ _)).symm

/-! ### Sharp sum bounds -/

lemma le_of_slow (I : Type) [Finite I] {x y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h : ∀ n : ℕ, x ^ n ≤ y ^ n * 2 ^ (c * bits (I → Fin (n + 1)))) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ => y * (2:ℝ) ^ (c * ε)) (𝓝[>] 0)
      (𝓝 (y * (2:ℝ) ^ (c * (0:ℝ)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.rpow
      (tendsto_const_nhds.mul nhdsWithin_le_nhds) (.inl (by norm_num)))
  rw [mul_zero, Real.rpow_zero, mul_one] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop 0).and
    (eventually_bits_types I (show 0 < ε from hε))).exists
  refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) ((h n).trans ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
  gcongr
  norm_num

variable {I : Type} [Fintype I] {n : ℕ}

abbrev fiber (f : Fin n → I) := {g // wordType g = wordType f}

abbrev word (t : I → X → ℂ) (f : Fin n → I) := tpi (fun j => t (f j))

def weight (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) (f : Fin n → I) :=
  v.ρ (L.pow n) (word t f) * 2 ^ (v.overhead s * bits (fiber f))

omit [Finite X] [Nonempty X] in
lemma pow_words (t : I → X → ℂ) (n : ℕ) :
    tpow (∑ i, t i) n = ∑ f, word t f := by
  funext x
  simp [word, Fintype.prod_sum]

lemma le_of_weight (hL : L.supp ⊆ s) (t : I → X → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n (f : Fin n → I), v.weight s L t f ≤ B ^ n) :
    v.ρ L (∑ i, t i) ≤ B := by
  obtain ⟨c, hc, weak⟩ := v.weak s
  refine le_of_slow I hB hc fun n => ?_
  rw [← v.pow, pow_words, ← Fintype.sum_fiberwise wordType]
  have hL' := (L.supp_pow n).trans hL
  obtain ⟨a, ha⟩ := weak _ hL' (fun a => ∑ f : {f // wordType f = a}, word t f.val)
  refine ha.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rcases isEmpty_or_nonempty {f // wordType f = a} with he|hne
  · simpa only [Fintype.sum_empty, v.zero] using pow_nonneg hB n
  obtain ⟨⟨f, rfl⟩⟩ := hne
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  refine le_trans ?_ (h n f)
  rw [weight, ← v.sh_eq_exp, ← v.mul]
  apply v.mono
  simpa only [← Finset.sum_apply] using Layout.res_sum_shared s hL' hL'
    (fun g : fiber f => res_of_wordType_eq g.property.symm L t)

lemma sum [Nonempty I] (hL : L.supp ⊆ s) (t : I → X → ℂ) :
    ∃ i, v.ρ L (∑ i, t i) ≤ v.ρ L (t i) * 2 ^ (v.overhead s * bits I) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => v.ρ L (t i))
    Finset.univ_nonempty
  refine ⟨i, v.le_of_weight hL t (mul_nonneg (v.nonneg ..) (by positivity)) (fun n f => ?_)⟩
  rw [weight, mul_pow]
  refine mul_le_mul ?_ ?_ (by positivity) (pow_nonneg (v.nonneg ..) _)
  · refine (v.prod _ _).trans_le ((Finset.prod_le_prod
      (fun _ _ => v.nonneg ..) (fun j _ => hi (f j) (Finset.mem_univ _))).trans_eq ?_)
    simp
  · rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    refine mul_le_mul_of_nonneg_left ?_ (v.overhead_nn s)
    have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
    have h : bits (fiber f) ≤ bits (Fin n → I) := by
      rw [bits_le_iff, rpow_bits, Nat.cast_le]
      exact Fintype.card_subtype_le _
    simpa [bits_fun, mul_comm] using h

def group (L : Layout Plane X) (t : I → X → ℂ) (p : ℝ) (a : I → Fin (n + 1)) : ℝ :=
  ∑ f : {f // wordType f = a}, v.ρ (L.pow n) (word t f) ^ p

lemma group_nn (t : I → X → ℂ) (p : ℝ) (a : I → Fin (n + 1)) : 0 ≤ v.group L t p a :=
  Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (v.nonneg ..) _)

lemma group_eq (t : I → X → ℂ) (f : Fin n → I) (hd : 0 < v.overhead s) :
    v.group L t (v.overhead s)⁻¹ (wordType f) = v.weight s L t f ^ (v.overhead s)⁻¹ := by
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  rw [weight, Real.mul_rpow (v.nonneg ..) (by positivity),
    mul_comm (v.overhead s), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_rpow_inv (by positivity) hd.ne', rpow_bits, mul_comm, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl (fun g _ => congrArg (· ^ (v.overhead s)⁻¹)
    (le_antisymm (v.mono (res_of_wordType_eq g.property.symm L t))
      (v.mono (res_of_wordType_eq g.property L t))))

lemma pow_sum (t : I → X → ℂ) (p : ℝ) (n : ℕ) :
    (∑ i, v.ρ L (t i) ^ p) ^ n = ∑ a : I → Fin (n + 1), v.group L t p a := by
  unfold group
  rw [Fintype.sum_fiberwise wordType (fun f => v.ρ (L.pow n) (word t f) ^ p)]
  have h (f : Fin n → I) : ∏ j, v.ρ L (t (f j)) ^ p = v.ρ (L.pow n) (word t f) ^ p :=
    (Real.finsetProd_rpow _ _ (fun _ _ => v.nonneg ..) p).trans
      (congrArg (· ^ p) (v.prod _ _).symm)
  rw [Finset.sum_congr rfl (fun f _ => (h f).symm), ← Fintype.prod_sum (fun (_ : Fin n) i => v.ρ L (t i) ^ p)]
  simp

lemma pow_rpow_comm {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (p : ℝ) :
    (x ^ p) ^ n = (x ^ n) ^ p := by
  rw [← Real.rpow_mul_natCast hx, mul_comm, Real.rpow_natCast_mul hx]

lemma sum_le (hL : L.supp ⊆ s) (t : I → X → ℂ) (hd : 0 < v.overhead s) :
    v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ ≤ ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  have hh : 0 ≤ ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ :=
    Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (v.nonneg ..) _)
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (v.nonneg ..) _) hh hd,
    Real.rpow_inv_rpow (v.nonneg ..) hd.ne']
  refine v.le_of_weight hL t (by positivity) (fun n f => ?_)

  have hw : 0 ≤ v.weight s L t f := mul_nonneg (v.nonneg ..) (by positivity)
  rw [pow_rpow_comm hh, ← Real.rpow_inv_rpow hw hd.ne', ← v.group_eq _ f hd, v.pow_sum]
  exact Real.rpow_le_rpow (v.group_nn ..) (Finset.single_le_sum
    (fun a _ => v.group_nn (L := L) t (v.overhead s)⁻¹ a) (Finset.mem_univ _)) hd.le

/-! ### Direct sum -/

def Block (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → t i x ≠ 0 → t j y ≠ 0 → i = j

omit [Nonempty X] [Finite Y] [Nonempty Y] in
/-- If several disjoint summands yield a common resource, the direct sum
yields it tensored with a selector: at each site use block membership to
multiplex restrictions. -/
lemma Block.extract {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    {J : Type} (e : J → I) (he : Function.Injective e) (h : ∀ j, L.Res (t (e j)) M U) :
    L.Res (∑ i, t i) (M.prod (sh s J)) (tmul U (shared _ _ ℂ)) := by
  let := Fintype.ofFinite X
  simp only [Layout.res_iff] at h ⊢
  choose F hF hU using h
  choose g hg hprod using fun j => (hF j).factor_nonempty s hs
    ((L.supp_prod M).trans (Set.union_subset hL hM))
  let P (a : s) (x : X) (j : J) := ∃ z, L.rel a x z ∧ t (e j) z ≠ 0
  let k (a : s) (p : X × Y × (s → J)) :=
    if P a p.1 (p.2.2 a) then g (p.2.2 a) a (p.1, p.2.1) else 0

  refine ⟨fun p => ∏ a, k a p, Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q r
    dsimp only [k]
    rw [r.2.2 a rfl]
    exact if_congr (exists_congr (fun z => and_congr_left (fun _ =>
      ⟨L.trans (L.symm r.1), L.trans r.1⟩))) (hg _ _ _ _ ⟨r.1, r.2.1⟩) rfl
  rintro ⟨y, f⟩
  let b : s := ⟨hs.choose, hs.choose_spec⟩
  rw [tmul_apply, hU (f b) y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have zero (i) (a : s) (hi : i ≠ e (f a)) : t i x * ∏ c, k c (x, y, f) = 0 := by
    refine mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun hx => ?_)
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    refine if_neg ?_
    rintro ⟨z, r, hz⟩
    exact hi (ht _ a.property _ _ _ _ r hx hz)
  rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_eq_single (e (f b))
    (fun i _ hi => zero i b hi) (by simp)]
  unfold shared
  split
  · rename_i hf
    rw [mul_one]
    by_cases hx : t (e (f b)) x = 0
    · simp [hx]
    rw [hprod, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
    refine congrArg _ (Finset.prod_congr rfl fun a _ => ?_)
    dsimp only [k]
    have heq : f a = f b := hf a b
    rw [if_pos (show P a x (f a) from heq.symm ▸ (show P a x (f b) from ⟨x, L.refl _ _, hx⟩)), heq]
  · rename_i hf
    obtain ⟨a, ha⟩ : ∃ a, f b ≠ f a := not_forall.mp (fun h => hf (fun i j => (h i).symm.trans (h j)))
    rw [mul_zero, zero _ a (he.ne ha)]

lemma weight_le {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (f : Fin n → I) :
    v.weight s L t f ≤ v.ρ L (∑ i, t i) ^ n := by
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  rw [← v.pow, pow_words, weight, ← v.sh_eq_exp, ← v.mul]
  have hL' := (L.supp_pow n).trans hL
  refine v.mono (Block.extract ?_ hs hL' hL' Subtype.val Subtype.val_injective
    (fun g => res_of_wordType_eq g.property L t))
  intro a ha i j x y r hx hy
  simp only [word, tpi_apply, Ne, Finset.prod_eq_zero_iff, not_exists, Finset.mem_univ,
    true_and] at hx hy
  exact funext (fun k => ht a ha _ _ _ _ (r k) (hx k) (hy k))

lemma direct {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hd : 0 < v.overhead s) :
    v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ = ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  have hy : 0 ≤ v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ :=
    Real.rpow_nonneg (v.nonneg ..) _
  refine le_antisymm (v.sum_le hL t hd) (le_of_slow I hy zero_le_one (fun n => ?_))
  rw [v.pow_sum, one_mul, rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rcases isEmpty_or_nonempty {f // wordType f = a} with he|⟨⟨f, rfl⟩⟩
  · rw [group, Fintype.sum_empty]
    positivity
  rw [v.group_eq _ _ hd, pow_rpow_comm (v.nonneg ..)]
  exact Real.rpow_le_rpow (mul_nonneg (v.nonneg ..) (by positivity)) (v.weight_le ht hs hL f)
    (by positivity)

end Profile

lemma sh_supp (s : Finset Plane) (I : Type) : (sh s I).supp ⊆ s :=
  (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
    (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr i.property))

/-! ### Dropping labels -/

section

variable {K : Type} [CommSemiring K] {s t : Finset Plane} {I : Type} [Fintype I]
  {a b : Plane}

/-- A special restriction by pushforward, useful also for integral
kernels with controlled error amplification. -/
def Push {X Y : Type} [Fintype X] [Fintype Y]
    (L : Layout Plane X) (T : X → K) (M : Layout Plane Y) (U : Y → K) : Prop :=
  ∃ f, L.Local M f ∧ ∀ g : Y → K, ∑ x, T x * g (f x) = ∑ y, U y * g y

namespace Push

variable {X Y : Type} [Fintype X] [Fintype Y] {L : Layout Plane X} {M : Layout Plane Y}
  {T : X → K} {U : Y → K}

lemma formula (h : Push L T M U) [DecidableEq Y] :
    ∃ f, L.Local M f ∧ ∀ y, U y = ∑ x, T x * (if f x = y then 1 else 0) := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨f, hf, fun y => by simpa using (e (fun z => if z = y then 1 else 0)).symm⟩

lemma res (h : Push L T M U) : L.Res T M U := by
  obtain ⟨_, hf, e⟩ := h.formula
  rw [Layout.res_iff]
  exact ⟨_, Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M), e⟩

lemma sh_drop (h : t ⊆ s) (ht : t.Nonempty) :
    Push (sh s I) (shared _ _ K) (sh t I) (shared _ _ K) := by
  have := ht.to_subtype
  have := (ht.mono h).to_subtype
  refine ⟨fun x i => x ⟨_, h i.property⟩, fun _ _ _ r i e => r _ e, fun g => ?_⟩
  rw [Layout.sum_shared_mul (fun x : s → I => g (fun i => x ⟨_, h i.property⟩)), Layout.sum_shared_mul]

lemma wire_mul (g : I × I → K) : ∑ x, wire I K x * g x = ∑ i, g (i, i) := by
  simp [Fintype.sum_prod_type, wire]

lemma sh_wire (ha : a ∈ s) (hb : b ∈ s) :
    Push (sh s I) (shared _ _ K) (Layout.wire a b I) (wire I K) := by
  have : Nonempty (↥s) := ⟨⟨a, ha⟩⟩
  refine ⟨fun x => (x ⟨_, ha⟩, x ⟨_, hb⟩), fun _ _ _ r => ⟨r ⟨_, ha⟩, r ⟨_, hb⟩⟩, fun g => ?_⟩
  rw [Layout.sum_shared_mul (fun x : s → I => g (x ⟨_, ha⟩, x ⟨_, hb⟩)), wire_mul]

lemma wire_sh (a b : Plane) :
    Push (Layout.wire a b I) (wire I K) (sh {a, b} I) (shared _ _ K) := by
  refine ⟨fun x i => if i.val = a then x.1 else x.2, ?_, fun g => ?_⟩
  · intro z x y r i e
    have h : i.val = a ∨ i.val = b := by simpa only [Finset.mem_insert, Finset.mem_singleton] using i.property
    dsimp only
    split

    · exact r.1 (e.trans ‹_›)
    · exact r.2 (e.trans (h.resolve_left ‹_›))
  · have : Nonempty (↥({a, b} : Finset Plane)) := ⟨⟨a, by simp⟩⟩
    rw [wire_mul (fun x => g (fun i => if i.val = a then x.1 else x.2)), Layout.sum_shared_mul]
    simp

end Push
end

namespace Profile

variable (v : Profile) {s t : Finset Plane}

lemma overhead_subsingleton (hs : s.card ≤ 1) : v.overhead s = 0 := by
  have : Subsingleton (↥s) := Fintype.card_le_one_iff_subsingleton.mp (by simpa)
  have hp : (sh s Bool).Pure (shared _ _ ℂ) :=
    ((sh s Bool).pure_const 1).congr (fun x => (if_pos
      (show ∀ i j, x i = x j from fun i j => congrArg x (Subsingleton.elim _ _))).symm)
  unfold overhead shPrice log
  rw [le_antisymm (v.le_one hp) (v.one_le _ (shared_ne _ _)), Real.logb_one]

lemma overhead_mono (h : s ⊆ t) : v.overhead s ≤ v.overhead t := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [v.overhead_subsingleton (by simp)]
    exact v.overhead_nn _
  exact Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans_le (v.one_le _ (shared_ne _ _))) (v.mono (Push.sh_drop h hs).res)

lemma wire_eq (a b : Plane) (I : Type) [Finite I] [Nonempty I] :
    v.ρ (Layout.wire a b I) (wire I ℂ) = 2 ^ (v.overhead {a, b} * bits I) := by
  let := Fintype.ofFinite I
  rw [← v.sh_eq_exp]
  exact le_antisymm (v.mono (Push.sh_wire (by simp) (by simp)).res) (v.mono (Push.wire_sh _ _).res)

/-! ### TP upper bound -/

/-- Paying at most the cost of wires. -/
def Good : Prop := ∀ a b, v.overhead {a, b} ≤ dist a b

/-- Paying the cost of wires. -/
def Tight : Prop := ∀ a b, v.overhead {a, b} = dist a b

lemma bound_sum {X I : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
    (hL : L.supp ⊆ s) [Fintype I] {T : I → X → ℂ} {p : ℝ} (h : ∀ i, v.ρ L (T i) ≤ 2 ^ p) :
    v.ρ L (∑ i, T i) ≤ 2 ^ (p + v.overhead s * bits I) := by
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
  obtain ⟨i, hi⟩ := v.sum hL T
  exact hi.trans (mul_le_mul_of_nonneg_right (h i) (by positivity))

variable {v} {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {T : X → ℂ} {p : ℝ}

lemma Tight.good (h : v.Tight) : v.Good := fun a b => (h a b).le

lemma Good.supply (hv : v.Good) (h : Supply L T p) : v.ρ L T ≤ 2 ^ p := by
  obtain ⟨W, hc, hr⟩ := h
  refine (v.mono hr).trans (le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc))
  rw [Wires.layout, Wires.tensor, Wires.cost, v.prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]

  refine Finset.prod_le_prod (fun _ _ => v.nonneg ..) fun i _ => ?_
  rw [v.wire_eq]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (hv _ _) (bits_nonneg _))

lemma le_exp_of_forall {x : ℝ} (h : ∀ ε : ℝ, 0 < ε → x ≤ 2 ^ (p+ε)) : x ≤ 2 ^ p := by
  rcases le_or_gt x 0 with hx|hx
  · exact hx.trans (by positivity)
  simp only [← Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hx] at h ⊢
  exact le_of_forall_pos_le_add h

lemma Good.tp (hv : v.Good) (h : TP L T p) : v.ρ L T ≤ 2 ^ p := by
  let s := L.finite_supp.toFinset
  have sub : L.supp ⊆ s := by simp [s]
  have hnn := v.overhead_nn s
  refine le_exp_of_forall fun ε hε => ?_
  obtain ⟨n, hn, I, _, U, hc, hU, he⟩ := ((eventually_gt_atTop 0).and
    (h (ε / (1 + v.overhead s)) (by positivity))).exists
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [← v.pow, he]
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  refine (v.bound_sum ((L.supp_pow n).trans sub) (fun i => hv.supply (hU i))).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ((add_le_add_right
    (mul_le_mul_of_nonneg_left ((bits_le_iff _ _).mpr hc) hnn) _).trans_eq ?_)
  field_simp
  ring

lemma Tight.pos (hv : v.Tight) (hs : 2 ≤ s.card) : 0 < v.overhead s := by
  obtain ⟨a, ha, b, hb, h⟩ := Finset.one_lt_card.mp hs
  have h' : ({a, b} : Finset Plane) ⊆ s := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  exact (show 0 < v.overhead {a, b} from (hv _ _).symm ▸ dist_pos.mpr h).trans_le
    (v.overhead_mono h')

end Profile

end OAI.NumberTheory.Transcendence.Tensor.Flat
end

-- Tensor/Flat/Compact.lean
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter Topology
open scoped Classical

class TPComplete : Prop where
  of_profiles {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {T : X → ℂ} {p : ℝ} :
    (∀ v : Profile, v.Good → v.ρ L T ≤ 2 ^ p) → TP L T p

namespace Profile

variable {ι : Type}

lemma compact (u : Ultrafilter ι) (w : ι → Profile)
    (h : ∀ {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {T : X → ℂ} {p : ℝ},
      TP L T p → ∀ᶠ i in u, (w i).ρ L T ≤ 2 ^ p) :
    ∃ v : Profile, v.Good ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (T : X → ℂ),
        Tendsto (fun i => (w i).ρ L T) u (𝓝 (v.ρ L T)) := by
  let f {X : Type} (L : Layout Plane X) (T : X → ℂ) :=
    limUnder (u : Filter ι) (fun i => (w i).ρ L T)
  have lim {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (T) :
      Tendsto (fun i => (w i).ρ L T) u (𝓝 (f L T)) := by
    obtain ⟨p, hp⟩ := exists_tp_format L
    have ev : ∀ᶠ i in u, (w i).ρ L T ∈ Set.Icc 0 (2 ^ p) :=
      (h (hp T)).mono (fun i hi => ⟨(w i).nonneg .., hi⟩)
    obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds
      (u.map (fun i => (w i).ρ L T)) (le_principal_iff.mpr ev)
    exact tendsto_nhds_limUnder ⟨x, hx⟩

  let v : Profile :=
    { ρ := f
      nonneg := fun _ _ => ge_of_tendsto (lim _ _) (.of_forall fun i => (w i).nonneg ..)
      zero := fun _ => tendsto_nhds_unique (lim _ _)
        (tendsto_const_nhds.congr' (.of_forall fun i => ((w i).zero ..).symm))
      mono := fun e => le_of_tendsto_of_tendsto (lim _ _) (lim _ _)
        (.of_forall fun i => (w i).mono e)
      prod := fun L T => tendsto_nhds_unique (lim _ _)
        ((tendsto_finsetProd Finset.univ (fun j _ => lim (L j) (T j))).congr'
          (.of_forall fun i => ((w i).prod L T).symm))
      weak := by
        intro s
        obtain ⟨c, hc⟩ := exists_width s.finite_toSet
        refine ⟨c, hc.nonneg, ?_⟩
        intro X _ _ L hL I _ _ T
        obtain ⟨j, hj⟩ := (frequently_exists (p := fun j i =>
          (w i).ρ L (∑ j, T j) ≤ (w i).ρ L (T j) * 2 ^ ((w i).overhead s * bits I))
          (l := (u : Filter ι))).mp
          (Eventually.of_forall (fun i => (w i).sum hL T)).frequently

        refine ⟨j, le_of_tendsto_of_tendsto_of_frequently (lim _ _)
          ((lim _ _).mul tendsto_const_nhds) ?_⟩
        have hg : TP (sh s I) (shared _ _ ℂ) (c * bits I) :=
          hc.tp _ (fun a => a.property) _
        refine (hj.and_eventually (h hg)).mono (fun i hi => hi.1.trans
          (mul_le_mul_of_nonneg_left ?_ ((w i).nonneg ..)))
        exact ((w i).sh_eq_exp _ _).symm.trans_le hi.2 }
  refine ⟨v, fun a b => ?_, lim⟩
  have hg : v.ρ (Layout.wire a b Bool) (wire Bool ℂ) ≤ 2 ^ (dist a b * bits Bool) :=
    le_of_tendsto (lim _ _) (h (tp_wire a b Bool))
  rwa [v.wire_eq, Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2), bits_bool, mul_one, mul_one] at hg

def defect (v : Profile) (W : Wires Plane) : ℝ :=
  ∑ i, (dist (W.src i) (W.dst i) - v.overhead {W.src i, W.dst i}) * bits (W.alphabet i)

lemma Good.defect_nn {v : Profile} (hv : v.Good) (W : Wires Plane) : 0 ≤ v.defect W :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (sub_nonneg.mpr (hv _ _)) (bits_nonneg _))

lemma wires (v : Profile) (W : Wires Plane) :
    v.ρ W.layout (W.tensor ℂ) = 2 ^ (W.cost - v.defect W) := by
  rw [Wires.layout, Wires.tensor, Wires.cost, v.prod, defect, ← Finset.sum_sub_distrib,
    Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  simp [v.wire_eq, sub_mul]

abbrev Scan := Finset (Plane × Plane) × ℕ

def scanU : Ultrafilter Scan := Ultrafilter.of atTop

def probe (i : Scan) : Wires Plane where
  E := ↥i.1
  src e := e.val.1
  dst e := e.val.2
  alphabet _ := Fin i.2 → Bool

lemma Good.probe_le {v : Profile} (hv : v.Good) (i : Scan) (a b : Plane) (h : (a, b) ∈ i.1) :
    (dist a b - v.overhead {a, b}) * i.2 ≤ v.defect (probe i) := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun e : (probe i).E =>
    (dist ((probe i).src e) ((probe i).dst e) - v.overhead {(probe i).src e, (probe i).dst e}) *
    bits ((probe i).alphabet e))
    (fun _ _ => mul_nonneg (sub_nonneg.mpr (hv _ _)) (bits_nonneg _))
    (Finset.mem_univ ⟨(a, b), h⟩))
  simp [probe, bits_fun]

lemma probe_limit (w : Scan → Profile) (C : ℝ)
    (h : ∀ᶠ i in scanU, (w i).Good ∧ (w i).defect (probe i) ≤ C) :
    ∃ v : Profile, v.Tight ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (T : X → ℂ),
        Tendsto (fun i => (w i).ρ L T) scanU (𝓝 (v.ρ L T)) := by
  obtain ⟨v, hv, lim⟩ := compact scanU w (fun ht => h.mono (fun _ hi => hi.1.tp ht))
  refine ⟨v, fun a b => le_antisymm (hv _ _) (le_of_forall_pos_le_add fun ε he => ?_), lim⟩

  obtain ⟨n, hn⟩ := exists_nat_gt (C/ε)
  have big : ∀ᶠ i in (scanU : Filter Scan), ({(a, b)}, n) ≤ i :=
    (Ultrafilter.of_le _) (eventually_ge_atTop _)
  have limD : Tendsto (fun i => (w i).overhead {a, b}) scanU (𝓝 (v.overhead {a, b})) := by
    have hp : 0 < v.ρ (sh {a, b} Bool) (shared _ _ ℂ) :=
      zero_lt_one.trans_le (v.one_le _ (shared_ne _ _))
    unfold overhead shPrice log Real.logb
    exact ((lim _ _).log hp.ne').div_const _
  refine ge_of_tendsto (limD.add_const ε) ?_
  filter_upwards [h, big] with i hi hi'
  have hp := (hi.1.probe_le i a b (hi'.1 (Finset.mem_singleton_self _))).trans hi.2
  have hlt : C < i.2 * ε := (div_lt_iff₀ he).mp (hn.trans_le (Nat.cast_le.mpr hi'.2))
  by_contra! he'
  linarith only [hp, hlt, mul_le_mul_of_nonneg_left he'.le (Nat.cast_nonneg i.2)]

lemma defect_small [TPComplete] [BlockObstruction] (W : Wires Plane) :
    ∃ v : Profile, v.Good ∧ v.defect W ≤ 1 := by
  by_contra! h
  have ht : TP W.layout (W.tensor ℂ) (W.cost - 1) := by
    refine TPComplete.of_profiles (fun v hv => ?_)
    rw [v.wires]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h v hv])
  refine BlockObstruction.forbid W 1 one_pos (fun p η hη => ⟨?_⟩)
  exact
    { H := Unit
      I := Unit
      card_le := by
        simpa using Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hη.le
      z := fun _ => tpi (fun _ => W.tensor ℂ)
      price := fun _ => W.cost - 1
      tp := fun _ => by simpa using TP.tpi (fun _ : Unit => ht)
      expansion := fun k =>
        ⟨{default}, fun _ _ => by simp [mul_comm]; linarith, fun x =>
          ⟨0, by simp⟩⟩ }

theorem exists_tight [TPComplete] [BlockObstruction] : ∃ v : Profile, v.Tight := by
  choose w hw using fun i => defect_small (probe i)
  obtain ⟨v, hv, _⟩ := probe_limit w 1 (.of_forall hw)
  exact ⟨v, hv⟩
end Profile
end OAI.NumberTheory.Transcendence.Tensor.Flat
end

-- vendor/OAI/NumberTheory/Transcendence/Tensor/Tropical/Separation.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {A : Type*} [CommMonoid A] [SemilatticeSup A]

lemma SupDistrib.mul_sup [SupDistrib A] (a b c : A) : a * (b ⊔ c) = a * b ⊔ a * c := by
  rw [mul_comm, SupDistrib.sup_mul, mul_comm b, mul_comm c]

/-- A compatible preorder extending the order from the join operation, with bottom 1. -/
structure Compatible (R : A → A → Prop) : Prop where
  of_le {x y} : x ≤ y → R x y
  trans {x y z} : R x y → R y z → R x z
  mul_right {x y} (z) : R x y → R (x * z) (y * z)
  sup_le {x y z} : R x z → R y z → R (x ⊔ y) z
  one_le (x) : R 1 x

/-- A tropical price. -/
structure IsPrice (R : A → A → Prop) (v : A → ℝ) : Prop where
  mono {x y} : R x y → v x ≤ v y
  mul (x y) : v (x * y) = v x + v y
  sup (x y) : v (x ⊔ y) = max (v x) (v y)

def IsPowerUnit (R : A → A → Prop) (u : A) : Prop :=
  ∀ x, ∃ n : ℕ, R x (u ^ n)

/-- Catalytic preorder. -/
def catalytic (R : A → A → Prop) (x y : A) : Prop :=
  ∃ c, R (x * c) (y * c)

variable {R : A → A → Prop} {u x y z a b : A}

namespace Compatible

variable (hR : Compatible R)

include hR

lemma refl (x) : R x x := hR.of_le le_rfl

lemma mul_left (z) (h : R x y) : R (z * x) (z * y) := by
  rw [mul_comm z, mul_comm z]
  exact hR.mul_right _ h

lemma mul (h : R x a) (g : R y b) : R (x * y) (a * b) :=
  hR.trans (hR.mul_right _ h) (hR.mul_left _ g)

lemma le_mul_right (x y) : R x (x * y) := by
  simpa only [mul_one] using hR.mul_left x (hR.one_le y)

lemma pow (n : ℕ) (h : R x y) : R (x ^ n) (y ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact hR.refl _
  | succ n ih => rw [pow_succ, pow_succ]; exact hR.mul ih h

lemma pow_mono (x) {m n : ℕ} (h : m ≤ n) : R (x ^ m) (x ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact hR.le_mul_right _ _

lemma reuse {c} (h : R (x * c) (y * c)) (n : ℕ) : R (x ^ n * c) (y ^ n * c) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact hR.refl _
  | succ n ih =>
    rw [pow_succ', pow_succ, mul_assoc, mul_assoc]
    refine hR.trans (hR.mul_left _ ih) ?_
    rw [mul_left_comm]
    exact hR.mul_left _ h

lemma powers_of_catalytic (hu : IsPowerUnit R u) (h : catalytic R x y) :
    ∃ k : ℕ, ∀ n : ℕ, R (x ^ n) (y ^ n * u ^ k) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨k, hk⟩ := hu c
  exact ⟨k, fun n => hR.trans (hR.le_mul_right _ _) (hR.trans (hR.reuse hc n) (hR.mul_left _ hk))⟩

end Compatible

namespace IsPrice

variable {v : A → ℝ} (hv : IsPrice R v)

include hv

lemma one : v 1 = 0 := by
  simpa using (hv.mul 1 1).symm

lemma nonneg (hR : Compatible R) (x) : 0 ≤ v x :=
  hv.one ▸ hv.mono (hR.one_le x)

lemma pow (x) (n : ℕ) : v (x ^ n) = n * v x := by
  induction n with
  | zero => simp [hv.one]
  | succ n ih => rw [pow_succ, hv.mul, ih, Nat.cast_succ, add_mul, one_mul]

lemma prod {ι : Type*} (s : Finset ι) (f : ι → A) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hv.one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, hv.mul, ih]

lemma weaken {S : A → A → Prop} (h : S ≤ R) : IsPrice S v :=
  ⟨fun g => hv.mono (h _ _ g), hv.mul, hv.sup⟩

lemma scale {c : ℝ} (hc : 0 ≤ c) : IsPrice R (fun x => c * v x) where
  mono h := mul_le_mul_of_nonneg_left (hv.mono h) hc
  mul x y := by rw [hv.mul, mul_add]
  sup x y := by rw [hv.sup, mul_max_of_nonneg _ _ hc]

end IsPrice

lemma isPrice_zero : IsPrice R (fun _ => 0) where
  mono _ := le_rfl
  mul _ _ := (add_zero _).symm
  sup _ _ := (max_self _).symm

lemma isClosed_price (R : A → A → Prop) : IsClosed {v | IsPrice R v} := by
  refine isClosed_of_closure_subset fun v hv => ?_
  have c (x : A) : Continuous (fun v : A → ℝ => v x) := continuous_apply x
  constructor
  · intro x y h
    exact closure_minimal (fun _ hw => IsPrice.mono hw h) (isClosed_le (c x) (c y)) hv
  · intro x y
    exact closure_minimal (fun _ hw => IsPrice.mul hw x y)
      (isClosed_eq (c (x * y)) ((c x).add (c y))) hv
  · intro x y
    exact closure_minimal (fun _ hw => IsPrice.sup hw x y)
      (isClosed_eq (c (x ⊔ y)) ((c x).max (c y))) hv

lemma Compatible.isCompact_price (hR : Compatible R) (hu : IsPowerUnit R u) (B : ℝ) :
    IsCompact {v | IsPrice R v ∧ v u ≤ B} := by
  choose n hn using hu
  have h : IsCompact {v : A → ℝ | ∀ x, v x ∈ Set.Icc 0 (n x * B)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine h.of_isClosed_subset ?_ ?_
  · exact (isClosed_price R).inter (isClosed_le (continuous_apply _) continuous_const)
  rintro v ⟨hv, hB⟩ x
  refine ⟨hv.nonneg hR x, (hv.mono (hn x)).trans ?_⟩
  rw [hv.pow]
  exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)

structure CancelOrder (R : A → A → Prop) : Prop extends Compatible R where
  cancel {x y c : A} : R (x * c) (y * c) → R x y

structure TotalOrder (R : A → A → Prop) : Prop extends CancelOrder R where
  total (x y : A) : R x y ∨ R y x

omit [SemilatticeSup A] in
lemma le_catalytic : R ≤ catalytic R :=
  fun _ _ h => ⟨1, by simpa⟩

lemma Compatible.catalytic_cancelOrder [SupDistrib A] (hR : Compatible R) :
    CancelOrder (catalytic R) where
  of_le h := le_catalytic _ _ (hR.of_le h)
  one_le x := le_catalytic _ _ (hR.one_le x)
  mul_right z := by
    rintro ⟨c, hc⟩
    exact ⟨c, by rw [mul_right_comm, mul_right_comm _ z c]; exact hR.mul_right z hc⟩
  cancel := by
    rintro x y c ⟨d, hd⟩
    exact ⟨c * d, by simpa only [mul_assoc] using hd⟩
  trans := by
    rintro x y z ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [← mul_assoc]
    refine hR.trans (hR.mul_right d hc) ?_
    rw [mul_right_comm, mul_comm c d, ← mul_assoc z]
    exact hR.mul_right c hd
  sup_le := by
    rintro x y z ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [SupDistrib.sup_mul]
    apply hR.sup_le
    · rw [← mul_assoc, ← mul_assoc]; exact hR.mul_right d hc
    · rw [mul_comm c d, ← mul_assoc, ← mul_assoc]; exact hR.mul_right c hd

/-- Impose comparison `a ≤ b`. -/
def impose (R : A → A → Prop) (a b x y : A) : Prop :=
  ∃ n : ℕ, R (x * b ^ n) (y * (a ⊔ b) ^ n)

lemma le_impose : R ≤ impose R a b :=
  fun _ _ h => ⟨0, by simpa⟩

lemma Compatible.impose_self (hR : Compatible R) (a b) : impose R a b a b := by
  refine ⟨1, ?_⟩
  rw [pow_one, pow_one, mul_comm]
  exact hR.mul_left _ (hR.of_le le_sup_left)

lemma Compatible.expand_impose (hR : Compatible R) {n : ℕ}
    (h : R (x * b ^ n) (y * (a ⊔ b) ^ n)) (m : ℕ) :
    R (x * b ^ (n + m)) (y * (a ⊔ b) ^ (n + m)) := by
  rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
  exact hR.mul h (hR.pow _ (hR.of_le le_sup_right))

section Impose

variable [SupDistrib A]

lemma CancelOrder.imposed (hR : CancelOrder R) (a b) : CancelOrder (impose R a b) where
  of_le h := le_impose _ _ (hR.of_le h)
  one_le x := le_impose _ _ (hR.one_le x)
  cancel := by
    rintro x y c ⟨n, hn⟩
    rw [mul_right_comm, mul_right_comm _ c] at hn
    exact ⟨n, hR.cancel hn⟩
  mul_right z := by
    rintro ⟨n, hn⟩
    exact ⟨n, by rw [mul_right_comm, mul_right_comm _ z]; exact hR.mul_right z hn⟩
  trans := by
    rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [pow_add, ← mul_assoc]
    refine hR.trans (hR.mul_right _ hn) ?_
    rw [mul_right_comm, add_comm, pow_add, ← mul_assoc z]
    exact hR.mul_right _ hm
  sup_le := by
    rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [SupDistrib.sup_mul]
    refine hR.sup_le (hR.expand_impose hn _) ?_
    rw [add_comm]
    exact hR.expand_impose hm _

lemma Compatible.sup_pow_le (hR : Compatible R) {k : ℕ}
    (h : ∀ i j : ℕ, i + j = k → R (x * a ^ i * b ^ j) z) :
    R (x * (a ⊔ b) ^ k) z := by
  induction k generalizing x with
  | zero => simpa using h 0 0 rfl
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, SupDistrib.mul_sup, SupDistrib.sup_mul]
    apply hR.sup_le
    · refine ih fun i j hij => ?_
      rw [mul_assoc x, ← pow_succ']
      exact h _ _ (by omega)
    · refine ih fun i j hij => ?_
      rw [mul_right_comm x, mul_assoc _ b, ← pow_succ']
      exact h _ _ (by omega)

/-- If a comparison follows from imposing in either direction, then it already holds,
assuming cancellation. -/
lemma CancelOrder.of_both (hR : CancelOrder R)
    (h : impose R a b x y) (g : impose R b a x y) : R x y := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := g
  refine hR.cancel (c := (a ⊔ b) ^ (n + m)) ?_
  -- Expand the join power on the left; each piece uses one or the other comparison.
  refine hR.sup_pow_le fun i j hij => ?_
  by_cases hj : n ≤ j
  · rw [mul_right_comm, ← hij, add_comm, pow_add, ← mul_assoc y]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact hR.mul (hR.expand_impose hn k) (hR.pow _ (hR.of_le le_sup_left))
  · rw [sup_comm, ← hij, pow_add, ← mul_assoc y]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
    exact hR.mul (hR.expand_impose hm k) (hR.pow _ (hR.of_le le_sup_left))

end Impose

/-- Forbidden comparisons are directed in the following sense: for any two there
is a third one implied by either, in any compatible preorder. -/
def BadDirected (bad : A → A → Prop) : Prop :=
  ∀ ⦃x y a b⦄, bad x y → bad a b → ∃ p q, bad p q ∧
    ∀ S, Compatible S → (S x y ∨ S a b) → S p q

lemma CancelOrder.directedUnion {c : Set (A → A → Prop)}
    (hs : ∀ s ∈ c, CancelOrder s) (hne : c.Nonempty) (hd : DirectedOn (· ≤ ·) c) :
    CancelOrder (fun x y => ∃ s ∈ c, s x y) where
  of_le h :=
    let ⟨s, hsc⟩ := hne
    ⟨s, hsc, (hs s hsc).of_le h⟩
  one_le x :=
    let ⟨s, hsc⟩ := hne
    ⟨s, hsc, (hs s hsc).one_le x⟩
  cancel := by
    rintro x y z ⟨s, hsc, h⟩
    exact ⟨s, hsc, (hs s hsc).cancel h⟩
  mul_right z := by
    rintro ⟨s, hsc, h⟩
    exact ⟨s, hsc, (hs s hsc).mul_right z h⟩
  trans := by
    rintro x y z ⟨s, hsc, h⟩ ⟨t, htc, g⟩
    obtain ⟨r, hrc, hsr, htr⟩ := hd s hsc t htc
    exact ⟨r, hrc, (hs r hrc).trans (hsr _ _ h) (htr _ _ g)⟩
  sup_le := by
    rintro x y z ⟨s, hsc, h⟩ ⟨t, htc, g⟩
    obtain ⟨r, hrc, hsr, htr⟩ := hd s hsc t htc
    exact ⟨r, hrc, (hs r hrc).sup_le (hsr _ _ h) (htr _ _ g)⟩

lemma Compatible.exists_total [SupDistrib A] (hR : Compatible R)
    {bad : A → A → Prop} (hd : BadDirected bad)
    (ha : ∀ x y, bad x y → ¬ catalytic R x y) :
    ∃ S, TotalOrder S ∧ R ≤ S ∧ ∀ x y, bad x y → ¬ S x y := by
  let good := {S | CancelOrder S ∧ ∀ x y, bad x y → ¬ S x y}
  obtain ⟨S, hRS, ⟨hS, hs⟩, hmax⟩ := zorn_le_nonempty₀ good (by
    intro c hc hchain t ht
    refine ⟨_, ⟨CancelOrder.directedUnion (fun s h => (hc h).1) ⟨t, ht⟩ hchain.directedOn,
      ?_⟩, fun s h _ _ p => ⟨s, h, p⟩⟩
    rintro x y h ⟨s, hsc, g⟩
    exact (hc hsc).2 _ _ h g) (catalytic R) ⟨hR.catalytic_cancelOrder, ha⟩
  have violation (a b) (hn : ¬ S a b) : ∃ x y, bad x y ∧ impose S a b x y := by
    by_contra! h
    exact hn (hmax ⟨hS.imposed a b, h⟩ le_impose _ _ (hS.impose_self a b))
  refine ⟨S, ⟨hS, fun a b => ?_⟩, le_catalytic.trans hRS, hs⟩
  by_contra! h
  obtain ⟨_, _, p, f⟩ := violation _ _ h.1
  obtain ⟨_, _, q, g⟩ := violation _ _ h.2
  obtain ⟨x, y, r, hu⟩ := hd p q
  refine hs _ _ r (hS.of_both (a := a) (b := b) ?_ ?_)
  · exact hu _ (hS.imposed a b).toCompatible (.inl f)
  · exact hu _ (hS.imposed b a).toCompatible (.inr g)

/-- Pass Archimedean estimates to a bare inequality. -/
lemma le_of_amortized {x y : ℝ} (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → n * x ≤ n * y + c) : x ≤ y := by
  by_contra! hy
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c / (x - y)))
  have hpos : 0 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
  have hlt : c < n * (x - y) :=
    (div_lt_iff₀ (sub_pos.mpr hy)).mp ((le_max_right _ _).trans_lt hn)
  rw [mul_sub] at hlt
  exact (not_le.mpr (lt_sub_iff_add_lt'.mp hlt)) (h n hpos)

omit [SemilatticeSup A] in
lemma IsPowerUnit.mono {S} (hu : IsPowerUnit R u) (h : R ≤ S) : IsPowerUnit S u :=
  fun x =>
    let ⟨n, hn⟩ := hu x
    ⟨n, h _ _ hn⟩

namespace TotalOrder

variable (hR : TotalOrder R) (hu : IsPowerUnit R u) (hn : ¬ R u 1)

include hR

lemma bracket (hu : IsPowerUnit R u) (x) :
    ∃ m : ℕ, R (u ^ m) x ∧ R x (u ^ (m + 1)) := by
  obtain ⟨k, hk⟩ := hu x
  induction k with
  | zero =>
    exact ⟨0, by rw [pow_zero]; exact hR.one_le _, hR.trans hk (hR.pow_mono _ (Nat.zero_le _))⟩
  | succ k ih =>
    rcases hR.total x (u ^ k) with h | h
    · exact ih h
    · exact ⟨k, h, hk⟩

include hn

lemma pow_reflect {m n : ℕ} (h : R (u ^ m) (u ^ n)) : m ≤ n := by
  by_contra! hnm
  have g := hR.trans (hR.pow_mono _ (show n + 1 ≤ m from hnm)) h
  refine hn (hR.cancel (c := u ^ n) ?_)
  rw [one_mul, ← pow_succ']
  exact g

include hu

lemma slope (x) : ∃ p : ℝ, ∀ n : ℕ, 0 < n → ∀ m : ℕ,
    (R (u ^ m) (x ^ n) → m ≤ n * p) ∧ (R (x ^ n) (u ^ m) → n * p ≤ m) := by
  let s := {a : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ m : ℕ, R (u ^ m) (x ^ n) ∧ a = m / (n:ℝ)}
  have upper {n m : ℕ} (hn' : 0 < n) (h : R (x ^ n) (u ^ m)) : (m / (n:ℝ)) ∈ upperBounds s := by
    rintro _ ⟨k, hk, i, g, rfl⟩
    refine (div_le_div_iff₀ (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hn')).mpr ?_
    norm_cast
    apply hR.pow_reflect hn
    rw [pow_mul, pow_mul]
    refine hR.trans (hR.pow n g) ?_
    rw [← pow_mul, mul_comm k, pow_mul]
    exact hR.pow k h
  obtain ⟨i, hlo, hhi⟩ := hR.bracket hu (x ^ 1)
  have hs : s.Nonempty := ⟨_, 1, Nat.one_pos, i, hlo, rfl⟩
  have hb : BddAbove s := ⟨_, upper Nat.one_pos hhi⟩
  refine ⟨sSup s, fun n hpos m => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (div_le_iff₀' (Nat.cast_pos.mpr hpos)).mp (le_csSup hb ⟨n, hpos, m, h, rfl⟩)
  · exact (le_div_iff₀' (Nat.cast_pos.mpr hpos)).mp (csSup_le hs (upper hpos h))

lemma normalize : ∃ v, IsPrice R v ∧ v u = 1 := by
  choose v hv using hR.slope hu hn
  have mono {x y} (h : R x y) : v x ≤ v y := by
    refine le_of_amortized 1 fun n hpos => ?_
    obtain ⟨m, hl, hr⟩ := hR.bracket hu (x ^ n)
    refine ((hv x n hpos _).2 hr).trans ?_
    rw [Nat.cast_succ]
    exact add_le_add_left ((hv y n hpos m).1 (hR.trans hl (hR.pow n h))) _
  refine ⟨v, ⟨mono, ?_, ?_⟩, ?_⟩
  · intro x y
    apply le_antisymm
    all_goals
      refine le_of_amortized (1 + 1) fun n hp => ?_
      obtain ⟨i, hil, hir⟩ := hR.bracket hu (x ^ n)
      obtain ⟨j, hjl, hjr⟩ := hR.bracket hu (y ^ n)
      rw [mul_add]
    · refine ((hv (x * y) n hp ((i + 1) + (j + 1))).2 ?_).trans ?_
      · rw [mul_pow, pow_add]; exact hR.mul hir hjr
      · rw [add_add_add_comm i, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        exact add_le_add_left (add_le_add ((hv x n hp i).1 hil) ((hv y n hp j).1 hjl)) _
    · refine (add_le_add ((hv x n hp _).2 hir) ((hv y n hp _).2 hjr)).trans ?_
      rw [Nat.cast_succ, Nat.cast_succ, add_add_add_comm, ← Nat.cast_add]
      refine add_le_add_left ((hv (x * y) n hp _).1 ?_) _
      rw [pow_add, mul_pow]
      exact hR.mul hil hjl
  · intro x y
    refine le_antisymm ?_
      (max_le (mono (hR.of_le le_sup_left)) (mono (hR.of_le le_sup_right)))
    rcases hR.total x y with h|h
    · exact le_max_of_le_right (mono (hR.sup_le h (hR.refl _)))
    · exact le_max_of_le_left (mono (hR.sup_le (hR.refl _) h))
  · obtain ⟨l, r⟩ := hv u 1 Nat.one_pos 1
    simpa using le_antisymm (r (hR.refl _)) (l (hR.refl _))

end TotalOrder

lemma Compatible.weak_separate [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ¬ catalytic R x y) : ∃ v, IsPrice R v ∧ v u = 1 ∧ v y ≤ v x := by
  let bad a b := a = x ∧ b = y
  have hd : BadDirected bad := by
    rintro a b c d ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨_, _, ⟨rfl, rfl⟩, fun _ _ => or_self_iff.mp⟩
  obtain ⟨S, hs, hRS, hbad⟩ := hR.exists_total hd (by rintro _ _ ⟨rfl, rfl⟩; exact h)
  have hn := hbad x y ⟨rfl, rfl⟩
  have hns : ¬ S u 1 := by
    intro he
    obtain ⟨m, hm⟩ := hu x
    have g := hs.pow m he
    rw [one_pow] at g
    exact hn (hs.trans (hRS _ _ hm) (hs.trans g (hs.one_le _)))
  obtain ⟨v, hv, hvu⟩ := hs.normalize (hu.mono hRS) hns
  exact ⟨v, hv.weaken hRS, hvu, hv.mono ((hs.total x y).resolve_left hn)⟩

lemma Compatible.catalytic_comparison [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ∀ v, IsPrice R v → v x ≤ v y) (m : ℕ) : catalytic R (x ^ m) (y ^ m * u) := by
  by_contra hn
  obtain ⟨v, hv, hvu, hle⟩ := hR.weak_separate hu hn
  rw [hv.mul, hvu, hv.pow, hv.pow] at hle
  exact not_lt_of_ge hle (lt_add_of_le_of_pos
    (mul_le_mul_of_nonneg_left (h v hv) (Nat.cast_nonneg _)) zero_lt_one)

/-- Tropical comparison principle. -/
theorem Compatible.iterates [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ∀ v, IsPrice R v → v x ≤ v y) (m : ℕ) :
    ∃ j : ℕ, 0 < j ∧ R (x ^ (m * j)) (y ^ (m * j) * u ^ j) := by
  obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu (hR.catalytic_comparison hu h (m * 2))
  have hi := hk (k + 1)
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc m, mul_assoc, ← pow_add] at hi
  exact ⟨2 * (k + 1), by omega, hR.trans hi (hR.mul_left _ (hR.pow_mono _ (by omega)))⟩

/-- Multiplicative closure conditions on assignments `L` and upper bounds `U`. -/
structure Constraints (L U : A → ℝ → Prop) : Prop where
  one : L 1 0
  upper {x : A} {p} : L x p → U x p
  mul {x y : A} {p q} : L x p → L y q → L (x * y) (p + q)
  mul_upper {x y : A} {p q} : U x p → U y q → U (x * y) (p + q)
  sup {x y : A} {p q} : U x p → U y q → U (x ⊔ y) (max p q)

def Consistent (R : A → A → Prop) (L U : A → ℝ → Prop) : Prop :=
  ∀ ⦃x y p q⦄, L x p → U y q → R x y → p ≤ q

variable {L U : A → ℝ → Prop} {c p : ℝ}

lemma Constraints.pow (hC : Constraints L U) (h : L x p) (n : ℕ) : L (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using hC.one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact hC.mul ih h

lemma Constraints.pow_upper (hC : Constraints L U) (h : U x p) (n : ℕ) : U (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using (hC.upper hC.one)
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact hC.mul_upper ih h

lemma Compatible.total_consistent [SupDistrib A] (hR : Compatible R)
    (hu : IsPowerUnit R u) (hc : U u c) (hC : Constraints L U) (h : Consistent R L U) :
    ∃ S, TotalOrder S ∧ R ≤ S ∧ Consistent S L U := by
  let bad x y := ∃ p q, L x p ∧ U y q ∧ q < p
  have hd : BadDirected bad := by
    rintro x y a b ⟨p, q, hx, hy, hqp⟩ ⟨r, s, ha, hb, hsr⟩
    refine ⟨x * a, y * a ⊔ x * b, ⟨_, _, hC.mul hx ha, hC.sup (hC.mul_upper hy (hC.upper ha))
      (hC.mul_upper (hC.upper hx) hb), max_lt (by gcongr) (by gcongr)⟩, ?_⟩
    rintro S hs (g|g)
    · exact hs.trans (hs.mul_right _ g) (hs.of_le le_sup_left)
    · exact hs.trans (hs.mul_left _ g) (hs.of_le le_sup_right)
  have hn : ∀ x y, bad x y → ¬ catalytic R x y := by
    rintro x y ⟨p, q, hx, hy, hqp⟩ hxy
    obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu hxy
    refine not_le_of_gt hqp (le_of_amortized (k * c) fun n _ => ?_)
    exact h (hC.pow hx n) (hC.mul_upper (hC.pow_upper hy n) (hC.pow_upper hc k)) (hk n)
  obtain ⟨S, hs, hRS, hall⟩ := hR.exists_total hd hn
  exact ⟨S, hs, hRS, fun _ _ _ _ hx hy hxy => le_of_not_gt fun g =>
    hall _ _ ⟨_, _, hx, hy, g⟩ hxy⟩

/-- Tropical price extension principle. -/
theorem Compatible.extend [SupDistrib A] (hR : Compatible R)
    (hu : IsPowerUnit R u) (hc : U u c) (hC : Constraints L U) (h : Consistent R L U) :
    ∃ v, IsPrice R v ∧ (∀ x p, L x p → v x = p) ∧ (∀ x p, U x p → v x ≤ p) := by
  by_cases hex : ∃ w d, L w d ∧ 0 < d
  swap
  · have hn {x p} (hx : U x p) : 0 ≤ p := h hC.one hx (hR.one_le _)
    exact ⟨_, isPrice_zero, fun _ _ hx => le_antisymm (hn (hC.upper hx))
      (le_of_not_gt fun hp => hex ⟨_, _, hx, hp⟩), fun _ _ => hn⟩
  obtain ⟨w, d, hw, hd⟩ := hex
  obtain ⟨S, hs, hRS, g⟩ := hR.total_consistent hu hc hC h
  -- w can serve as an order unit; normalize there.
  have hwu : IsPowerUnit S w := by
    obtain ⟨k, hk⟩ := exists_nat_gt (c / d)
    have huv := (hs.total u (w ^ k)).resolve_right fun huv =>
      not_lt_of_ge (g (hC.pow hw k) hc huv) ((div_lt_iff₀ hd).mp hk)
    intro x
    obtain ⟨n, hn⟩ := hu x
    exact ⟨k * n, by rw [pow_mul]; exact hs.trans (hRS _ _ hn) (hs.pow n huv)⟩
  have hpos : ¬ S w 1 := fun hw1 => not_lt_of_ge (g hw (hC.upper hC.one) hw1) hd
  obtain ⟨v, hv, hvw⟩ : ∃ v, IsPrice S v ∧ v w = d := by
    obtain ⟨v, hv, hvw⟩ := hs.normalize hwu hpos
    exact ⟨_, hv.scale hd.le, by rw [hvw, mul_one]⟩
  -- The bounds follow by consistency on powers.
  have upper (x p) (hx : U x p) : v x ≤ p := by
    refine le_of_amortized d fun n _ => ?_
    obtain ⟨m, hl, hr⟩ := hs.bracket hwu (x ^ n)
    rw [← hv.pow]
    refine (hv.mono hr).trans ?_
    rw [hv.pow, hvw, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left (g (hC.pow hw m) (hC.pow_upper hx n) hl) _
  refine ⟨v, hv.weaken hRS, ?_, upper⟩
  intro x p hx
  refine le_antisymm (upper _ _ (hC.upper hx)) (le_of_amortized d fun n _ => ?_)
  obtain ⟨m, hl, hr⟩ := hs.bracket hwu (x ^ n)
  refine (g (hC.pow hx n) (hC.upper (hC.pow hw _)) hr).trans ?_
  rw [Nat.cast_succ, add_mul, one_mul, ← hvw, ← hv.pow, ← hv.pow]
  exact add_le_add_left (hv.mono hl) _

variable {B : Type*} [CommMonoid B] [SemilatticeSup B]
  {S : B → B → Prop} {v : B → ℝ}

/-- If f preserves product, 1 and join, and reflects preorder, prices extend along f,
provided the image contains an order unit. -/
theorem Compatible.extend_image [SupDistrib A] (hR : Compatible R)
    (hv : IsPrice S v) (f : B →* A)
    (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (href : ∀ x y, R (f x) (f y) → S x y)
    {u : B} (hu : IsPowerUnit R (f u)) :
    ∃ w, IsPrice R w ∧ ∀ x, w (f x) = v x := by
  let L x p := ∃ b, f b = x ∧ v b = p
  have hm {x y p q} : L x p → L y q → L (x * y) (p + q) := by
    rintro ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
    exact ⟨b * c, map_mul .., hv.mul ..⟩
  have hc : Constraints L L :=
    ⟨⟨1, map_one _, hv.one⟩, fun h => h, hm, hm, by
      rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
      exact ⟨b ⊔ c, hf .., hv.sup ..⟩⟩
  have h : Consistent R L L := by
    rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩ g
    exact hv.mono (href b c g)
  obtain ⟨w, hw, he, _⟩ := hR.extend hu ⟨u, rfl, rfl⟩ hc h
  exact ⟨w, hw, fun x => he _ _ ⟨x, rfl, rfl⟩⟩

/-- Close upper bounds under joins. -/
inductive UpperJoin (r : A → ℝ) : A → ℝ → Prop
  | single (x : A) : UpperJoin r x (r x)
  | join {x y : A} {p q : ℝ} : UpperJoin r x p → UpperJoin r y q →
      UpperJoin r (x ⊔ y) (max p q)

lemma UpperJoin.mul [SupDistrib A] {r : A → ℝ} (hr : ∀ x y, r (x * y) = r x + r y)
    {q} (h : UpperJoin r x p) (g : UpperJoin r y q) : UpperJoin r (x * y) (p + q) := by
  induction h with
  | single x =>
    induction g with
    | single y => rw [← hr]; exact .single _
    | join _ _ ih ig => rw [SupDistrib.mul_sup, add_max]; exact .join ih ig
  | join _ _ ih ig => rw [SupDistrib.sup_mul, ← max_add_add_right]; exact .join ih ig

/-- Suppose `r` is multiplicative (but needn't respect joins) and agrees with an old price
on old resources. We want to extend this price and stay bounded above by `r`. The key
assumption is "relocation": a way `M` of moving new resources to old ones, closed under
joins, with

* transfer: if an old resource is dominated by a new one, and the latter is moved to an old
  resource, it still dominates (for the old preorder);
* each new resource can be moved cheaply: at old price at most the `r`-value.

We use this for `r` a convex combination of two prices (taking the cheaper of two movements). -/
theorem Compatible.extend_move [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (hv : IsPrice S v) (f : B →* A)
    (r : A → ℝ) (hr : ∀ x y, r (x * y) = r x + r y) (he : ∀ b, r (f b) = v b)
    (M : A → B → Prop)
    (join : ∀ x y b c, M x b → M y c → M (x ⊔ y) (b ⊔ c))
    (transfer : ∀ b x c, R (f b) x → M x c → S b c)
    (cheap : ∀ x, ∃ b, M x b ∧ v b ≤ r x) :
    ∃ w, IsPrice R w ∧ (∀ b, w (f b) = v b) ∧ ∀ x, w x ≤ r x := by
  let L x p := ∃ b, f b = x ∧ v b = p
  have hc : Constraints L (UpperJoin r) := by
    refine ⟨⟨1, map_one _, hv.one⟩, ?_, ?_, UpperJoin.mul hr, .join⟩
    · rintro _ _ ⟨b, rfl, rfl⟩
      rw [← he]
      exact .single _
    · rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
      exact ⟨b * c, map_mul .., hv.mul ..⟩
  have move {x p} (h : UpperJoin r x p) : ∃ b, M x b ∧ v b ≤ p := by
    induction h with
    | single x => exact cheap x
    | join _ _ ih ig =>
      obtain ⟨b, hb, hvb⟩ := ih
      obtain ⟨c, hc, hvc⟩ := ig
      exact ⟨_, join _ _ _ _ hb hc, by rw [hv.sup]; exact max_le_max hvb hvc⟩
  have h : Consistent R L (UpperJoin r) := by
    rintro _ y _ _ ⟨b, rfl, rfl⟩ g h
    obtain ⟨c, hc, hvc⟩ := move g
    exact (hv.mono (transfer b y c h hc)).trans hvc
  obtain ⟨w, hw, hl, hr⟩ := hR.extend hu (.single _) hc h
  exact ⟨w, hw, fun b => hl _ _ ⟨b, rfl, rfl⟩, fun x => hr _ _ (.single _)⟩

end Tropical
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Tropical/Object.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {S S' S'' I X Y : Type}

variable {r s t : Raw S}

namespace Raw

end Raw

namespace Raw

abbrev pi [Fintype I] (R : I → Raw S) : Raw S :=
  .of (.pi fun i => (R i).lay) (tpi fun i => (R i).val) fun h => by
    choose x hx using fun i => (R i).exists_ne
    have g : ∏ i, (R i).val (x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
    exact g (congrFun h x)

@[simp] lemma pi_obj [Fintype I] (R : I → Raw S) :
    (pi R).obj = ∏ i, (R i).obj := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    · rw [Fintype.prod_empty, ← one_obj, obj_eq]
      exact ⟨Equiv.ofUnique _ _, fun _ _ _ _ => trivial,
        fun x => Fintype.prod_empty (f := fun i => (R i).val (x i))⟩
    · let T (j : {j // j ≠ i}) := R j
      have ht : (pi T).obj = ∏ j : {j // j ≠ i}, (R j).obj :=
        ih _ (hn ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (not_not.mpr rfl)) T rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, ← ht, ← prod_obj, obj_eq]
      exact ⟨Equiv.piSplitAt i (fun j => (R j).X), fun _ _ _ h => ⟨h i, fun _ => h _⟩,
        fun x => Fintype.prod_eq_mul_prod_subtype_ne (fun j => (R j).val (x j)) i⟩

abbrev power (r : Raw S) (n : ℕ) := pi (fun _ : Fin n => r)

@[simp] lemma power_obj (r : Raw S) (n : ℕ) : (r.power n).obj = r.obj ^ n := by
  simp only [power, pi_obj, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

abbrev map (f : S → S') (r : Raw S) : Raw S' :=
  .of (r.lay.map f) r.val r.ne_zero

lemma map_prod (f : S → S') (r s : Raw S) :
    map f (r.prod s) = (r.map f).prod (s.map f) :=
  congrArg (fun L => of L _ (r.prod s).ne_zero) (Layout.map_prod ..)

lemma map_one (f : S → S') : map f (one S) = one S' := by
  refine congrArg (fun L => of L _ (one S).ne_zero)
    (show (Layout.subsingle S Unit).map f = .subsingle S' Unit from ?_)
  ext
  simp

lemma map_map (f : S → S') (g : S' → S'') (r : Raw S) :
    (r.map f).map g = r.map (g ∘ f) :=
  congrArg (fun L => of L _ r.ne_zero) (Layout.map_comp ..).symm

lemma map_id (r : Raw S) : r.map id = r :=
  congrArg (fun L => of L _ r.ne_zero) (Layout.map_id _)

lemma Iso.map (h : Iso r s) (f : S → S') : Iso (r.map f) (s.map f) :=
  let ⟨e, he, hv⟩ := h
  ⟨e, he.map f, hv⟩

end Raw

def Obj.map (f : S → S') : Obj S →* Obj S' where
  toFun := Quotient.lift (fun r => (r.map f).obj)
    (fun _ _ h => Raw.obj_eq.mpr (Raw.Iso.map h f))
  map_one' := congrArg Raw.obj (Raw.map_one f)
  map_mul' x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    exact congrArg Raw.obj (Raw.map_prod f r s)

@[simp] lemma Raw.map_obj (f : S → S') (r : Raw S) :
    (r.map f).obj = Obj.map f r.obj := rfl

lemma Obj.map_map (f : S → S') (g : S' → S'') (x : Obj S) :
    map g (map f x) = map (g ∘ f) x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_map f g r)

lemma Obj.map_id (x : Obj S) : map id x = x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_id r)

@[simp] lemma B_zero : B 0 = 1 := pow_zero _

lemma one_le_B (k : ℕ) : 1 ≤ B k := B_zero ▸ B_mono (Nat.zero_le k)

lemma B_mul (k l : ℕ) : B (k * l) = B k ^ l := pow_mul ..

variable {k l : ℕ}

namespace Raw

lemma bounded_one : (one S).Bounded 0 :=
  ⟨by change Nat.card Unit ≤ _; simp,
   fun _ => (norm_one.trans B_zero.symm).le,
   (), by change _ ≤ ‖(1:ℂ)‖; simp⟩

lemma Bounded.map (h : r.Bounded k) (f : S → S') : (r.map f).Bounded k :=
  ⟨h.card, h.norm_le, h.lower⟩

lemma lower_factor (h : r.Bounded k) (g : (r.prod s).Bounded l) :
    ∃ y, (B (k + l))⁻¹ ≤ ‖s.val y‖ := by
  obtain ⟨⟨x, y⟩, hg⟩ := g.lower
  change _ ≤ ‖r.val x * s.val y‖ at hg
  rw [norm_mul] at hg
  refine ⟨y, ?_⟩
  rw [B_add, mul_inv, inv_mul_le_iff₀ (B_pos _)]
  exact hg.trans (mul_le_mul_of_nonneg_right (h.norm_le _) (norm_nonneg _))

end Raw

variable {x y : Obj S}

namespace Obj

lemma bounded_one : (1 : Obj S).Bounded 0 := Raw.bounded_one

lemma Bounded.pow (h : x.Bounded k) (n : ℕ) : (x ^ n).Bounded (k * n) := by
  induction n with
  | zero => rw [pow_zero, mul_zero]; exact bounded_one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul h

lemma bounded_prod {a : I → Obj S} {b : I → ℕ} (s : Finset I)
    (h : ∀ i, (a i).Bounded (b i)) :
    (∏ i ∈ s, a i).Bounded (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact bounded_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

lemma Bounded.map (h : x.Bounded k) (f : S → S') : (map f x).Bounded k := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact (bounded_obj.mp h).map f

end Obj

variable {m : Mode}

namespace Obj

@[simp] lemma allowed_strict (x : Obj S) : x.Allowed .strict := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact allowed_obj.mpr fun h => by cases h

lemma Allowed.pow (h : x.Allowed m) (n : ℕ) : (x ^ n).Allowed m := by
  induction n with
  | zero => rw [pow_zero]; exact allowed_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma allowed_prod {a : I → Obj S} (s : Finset I)
    (h : ∀ i, (a i).Allowed m) : (∏ i ∈ s, a i).Allowed m := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact allowed_one
  | insert i s hi ih => rw [Finset.prod_insert hi]; exact (h i).mul ih

lemma Allowed.map (h : x.Allowed m) (f : S → S') : (map f x).Allowed m := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  rw [allowed_obj] at h; rw [← Raw.map_obj, allowed_obj]
  exact h

end Obj

open Classical

namespace Raw

abbrev edge (a b : S) (X : Type) [Finite X] [Nonempty X] : Raw S :=
  .of (.wire a b X) (wire X ℂ) (by
    intro h
    have := congrFun h (Classical.arbitrary X, Classical.arbitrary X)
    simp [wire] at this)

variable (a b : S) [Finite X] [Nonempty X]

lemma edge_allowed : (edge a b X).obj.Allowed m := by
  rw [Obj.allowed_obj]
  intro _ x
  change wire X ℂ x = _ ∨ wire X ℂ x = _
  unfold wire
  split
  · exact .inr rfl
  · exact .inl rfl

lemma map_edge (f : S → S') : (edge a b X).map f = edge (f a) (f b) X := by
  refine congrArg (fun L => of L _ (edge a b X).ne_zero)
    (show (Layout.wire a b X).map f = .wire (f a) (f b) X from ?_)
  simp [Layout.wire]

lemma edge_equiv [Finite Y] [Nonempty Y] (e : X ≃ Y) :
    (edge a b X).obj = (edge a b Y).obj := by
  refine obj_eq.mpr ⟨e.prodCongr e,
    fun _ _ _ h => ⟨fun g => congrArg e (h.1 g), fun g => congrArg e (h.2 g)⟩, ?_⟩
  intro p
  change wire X ℂ p = wire Y ℂ (e p.1, e p.2)
  simp [wire]

lemma edge_pow (n : ℕ) :
    (edge a b X).obj ^ n = (edge a b (Fin n → X)).obj := by
  rw [← power_obj, obj_eq]
  refine ⟨Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => X),
    fun _ _ _ h => ⟨fun g => funext (fun i => (h i).1 g),
      fun g => funext (fun i => (h i).2 g)⟩, ?_⟩
  intro p
  change ∏ i, wire X ℂ (p i) = wire _ ℂ (fun i => (p i).1, fun i => (p i).2)
  simp [wire, Finset.prod_boole, funext_iff]

variable [Fintype S]

/-- Star of wires sharing one endpoint. -/
abbrev star (a : S) (X : Type) [Finite X] [Nonempty X] :=
  pi (fun b => edge a b X)

lemma star_obj : (star a X).obj = ∏ b, (edge a b X).obj := pi_obj _

lemma star_allowed : (star a X).obj.Allowed m := by
  rw [star_obj]
  exact Obj.allowed_prod _ (fun _ => edge_allowed _ _)

lemma star_pow (n : ℕ) :
    (star a X).obj ^ n = (star a (Fin n → X)).obj := by
  simp_rw [star_obj, ← Finset.prod_pow, edge_pow]

end Raw

/-- `Realizes r L k T`: `T` in layout `L` is realized from `r` by local restriction
with all kernel entries bounded in norm by `2^k`. Cf. `Layout.Res`. -/
def Realizes (r : Raw S) (L : Layout S X) (k : ℕ) (T : X → ℂ) : Prop :=
  ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
    (∀ p, ‖F p‖ ≤ B k) ∧ ∀ x, T x = ∑ᶠ i, r.val i * F (i, x)

lemma norm_total_le {J : Type*} [Fintype J] {f : J → ℂ} {a : ℝ}
    (hc : Nat.card J ≤ 2 ^ k) (ha : 0 ≤ a) (h : ∀ j, ‖f j‖ ≤ a) :
    ‖∑ j, f j‖ ≤ B k * a := by
  refine (norm_sum_le_of_le _ (fun j _ => h j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, B]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ha

namespace Realizes

variable {L : Layout S X} {M : Layout S Y} {T : X → ℂ}

lemma iff_sum [Fintype r.X] : Realizes r L k T ↔
    ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
      (∀ p, ‖F p‖ ≤ B k) ∧ ∀ x, T x = ∑ i, r.val i * F (i, x) := by
  simp only [Realizes, finsum_eq_sum_of_fintype]

lemma congr (h : Realizes r L k T) {T'} (e : ∀ x, T x = T' x) :
    Realizes r L k T' := funext e ▸ h

lemma mono (h : Realizes r L k T) (hkl : k ≤ l) : Realizes r L l T :=
  let ⟨F, hp, hb, he⟩ := h
  ⟨F, hp, fun p => (hb p).trans (B_mono hkl), he⟩

lemma map (h : Realizes r L k T) (f : S → S') :
    Realizes (r.map f) (L.map f) k T :=
  let ⟨F, hp, hb, he⟩ := h
  ⟨F, Layout.map_prod .. ▸ hp.map f, hb, he⟩

lemma pull (h : Realizes r L k T) {f : Y → X} (hf : M.Local L f) :
    Realizes r M k (fun y => T (f y)) := by
  obtain ⟨F, hp, hb, he⟩ := h
  have a : (r.lay.prod M).Local (r.lay.prod L) (fun p => (p.1, f p.2)) :=
    fun i _ _ g => ⟨g.1, hf i g.2⟩
  exact ⟨_, hp.pull a, fun _ => hb _, fun _ => he _⟩

lemma source (h : Realizes r L k T) (e : r.obj = s.obj) : Realizes s L k T := by
  obtain ⟨F, hp, hb, he⟩ := h
  obtain ⟨f, hf, hv⟩ := Raw.obj_eq.mp e.symm
  have a : (s.lay.prod L).Local (r.lay.prod L) (fun p => (f p.1, p.2)) :=
    fun i _ _ g => ⟨hf i g.1, g.2⟩
  refine ⟨_, hp.pull a, fun _ => hb _, fun x => ?_⟩
  rw [he]
  exact (finsum_eq_of_bijective f f.bijective (fun i => by rw [hv])).symm

lemma local_mul {f : X → r.X} (hf : L.Local r.lay f)
    {g : X → ℂ} (hg : L.Pure g) (hb : ∀ x, ‖g x‖ ≤ B k) :
    Realizes r L k (fun x => r.val (f x) * g x) := by
  let := Fintype.ofFinite r.X
  let a := r.lay.local_snd L
  refine iff_sum.mpr ⟨_,
    (hg.pull a).mul (Layout.pure_eq (r.lay.local_fst L) (hf.comp a)), ?_, ?_⟩
  · intro p
    split
    · rw [mul_one]; exact hb _
    · rw [mul_zero, norm_zero]; exact B_nn _
  · intro x
    simp

lemma refl (r : Raw S) (k : ℕ) : Realizes r r.lay k r.val := by
  simpa using local_mul (r := r) (k := k) r.lay.local_id
    (r.lay.pure_const (1:ℂ)) (by intro; rw [norm_one]; exact one_le_B _)

lemma factor (h : r.Bounded k) (g : (r.prod s).Bounded l) :
    Realizes (r.prod s) r.lay (k + l) r.val := by
  obtain ⟨y, hy⟩ := Raw.lower_factor h g
  have hn := inv_pos.mpr (B_pos (k + l))
  have hne := norm_pos_iff.mp (hn.trans_le hy)
  have hf : r.lay.Local (r.prod s).lay (fun x => (x, y)) :=
    r.lay.local_id.prod (r.lay.local_const s.lay y)
  refine (local_mul hf (r.lay.pure_const (s.val y)⁻¹) ?_).congr (fun x => ?_)
  · intro x
    rw [norm_inv]
    simpa using inv_anti₀ hn hy
  · exact mul_inv_cancel_right₀ hne _

lemma of_dvd (h : r.Bounded k) (g : s.Bounded l) (d : r.obj ∣ s.obj) :
    Realizes s r.lay (k + l) r.val := by
  obtain ⟨x, e⟩ := d
  obtain ⟨t, rfl⟩ := x.exists_rep
  rw [← Raw.prod_obj] at e
  exact (factor h (g.iso (Raw.obj_eq.mp e))).source e.symm

lemma prod (h : Realizes r L k T) {U} (g : Realizes s M l U) :
    Realizes (r.prod s) (L.prod M) (k + l) (tmul T U) := by
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  obtain ⟨G, gp, gb, ge⟩ := iff_sum.mp g
  let D := (r.lay.prod s.lay).prod (L.prod M)
  have a : D.Local (r.lay.prod L) (fun p => (p.1.1, p.2.1)) :=
    fun _ _ _ h => ⟨h.1.1, h.2.1⟩
  have b : D.Local (s.lay.prod M) (fun p => (p.1.2, p.2.2)) :=
    fun _ _ _ h => ⟨h.1.2, h.2.2⟩
  refine iff_sum.mpr ⟨_, (hp.pull a).mul (gp.pull b), ?_, ?_⟩
  · intro p
    rw [norm_mul, B_add]
    exact mul_le_mul (hb _) (gb _) (norm_nonneg _) (B_nn _)
  · intro p
    rw [tmul_apply, he, ge, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => mul_mul_mul_comm (r.val i) _ (s.val j) _

lemma change_target (h : Realizes r s.lay k s.val) (e : s.obj = t.obj) :
    Realizes r t.lay k t.val :=
  let ⟨_, hf, hv⟩ := Raw.obj_eq.mp e.symm
  (h.pull hf).congr (fun _ => (hv _).symm)

lemma power (h : Realizes r s.lay k s.val) (n : ℕ) :
    Realizes (r.power n) (s.power n).lay (k * n) (s.power n).val := by
  induction n with
  | zero =>
    exact change_target (refl _ _) (by simp)
  | succ n ih =>
    rw [Nat.mul_succ]
    have g : Realizes _ ((s.power n).prod s).lay _ ((s.power n).prod s).val := ih.prod h
    exact change_target (g.source (by simp [pow_succ])) (by simp [pow_succ])

lemma exists_of_res [Finite X] (h : r.lay.Res r.val L T) : ∃ k, Realizes r L k T := by
  obtain ⟨F, hp, he⟩ := h
  obtain ⟨k, hk⟩ := exists_forall_le_B (fun p => ‖F p‖)
  exact ⟨k, F, hp, hk, he⟩

/-- Compose another pure kernel, paying for its size and the intermediate dimension. -/
lemma post [Fintype X] (h : Realizes r L k T) {G : X × Y → ℂ}
    (gp : (L.prod M).Pure G) (gb : ∀ p, ‖G p‖ ≤ B l)
    {d : ℕ} (hc : Nat.card X ≤ 2 ^ d) :
    Realizes r M (d + (k + l)) (fun y => ∑ x, T x * G (x, y)) := by
  let := Fintype.ofFinite r.X
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  let D := (r.lay.prod M).prod L
  have a : D.Local (r.lay.prod L) (fun p => (p.1.1, p.2)) :=
    fun _ _ _ h => ⟨h.1.1, h.2⟩
  have b : D.Local (L.prod M) (fun p => (p.2, p.1.2)) :=
    fun _ _ _ h => ⟨h.2, h.1.2⟩
  refine iff_sum.mpr ⟨_, ((hp.pull a).mul (gp.pull b)).contract, ?_, ?_⟩
  · intro p
    rw [B_add]
    refine norm_total_le hc (B_nn _) (fun x => ?_)
    rw [norm_mul, B_add]
    exact mul_le_mul (hb _) (gb _) (norm_nonneg _) (B_nn _)
  · intro y
    simp_rw [he, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

/-- Multiplexing using wires. For each label i, push r forward by an i-dependent
local map and multiply by a scalar. Add these using one restriction, consuming only
one r (and a star of label wires). -/
lemma mux [Fintype S] [Fintype r.X] [Fintype I] [Nonempty I] [DecidableEq X]
    (a : S) (f : I → r.X → X) (hf : ∀ i, r.lay.Local L (f i))
    (c : I → ℂ) (hc : ∀ i, ‖c i‖ ≤ B k) :
    Realizes (r.prod (Raw.star a I)) L k
      (fun x => ∑ i, ∑ u, if f i u = x then r.val u * c i else 0) := by
  let D : Layout S ((r.X × (S → I × I)) × X) := (r.lay.prod (Raw.star a I).lay).prod L
  -- Center reads first endpoints; select only constant labels and apply the scalar.
  let weight (g : S → I) : ℂ := if ∀ b, g b = g a then c (g a) else 0
  let w (l : S → I × I) := weight (fun b => (l b).1)
  have hw : D.At a (fun p => w p.1.2) :=
    fun _ _ h => congrArg weight (funext (fun b => (h.1.2 b).1 rfl))
  -- Each site reads its label at second endpoint and applies the local function.
  let gate (b : S) (p : ((r.X × (S → I × I)) × X)) : ℂ :=
    if L.coord b (f (p.1.2 b).2 p.1.1) = L.coord b p.2 then 1 else 0
  have hg (b : S) : D.At b (gate b) := by
    intro p q h
    dsimp only [gate]
    simp only [(h.1.2 b).2 rfl,
      (L.coord_eq_iff ..).mpr h.2,
      (L.coord_eq_iff ..).mpr (hf (q.1.2 b).2 b h.1.1)]
  let F (p : ((r.X × (S → I × I)) × X)) := w p.1.2 * ∏ b, gate b p
  refine iff_sum.mpr ⟨F, hw.pure.mul (Layout.pure_prod (fun b _ => (hg b).pure)), ?_, ?_⟩
  · intro p
    have hw : ‖w p.1.2‖ ≤ B k := by
      dsimp only [w, weight]
      split
      · exact hc _
      · rw [norm_zero]; exact B_nn _
    simp only [F, gate, Finset.prod_boole]
    split
    · rw [mul_one]; exact hw
    · rw [mul_zero, norm_zero]; exact B_nn _
  intro x
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  let d (i : I) (_ : S) := (i, i)
  refine Fintype.sum_of_injective d
    (fun _ _ h => congrArg Prod.fst (congrFun h a)) _ _ ?_ ?_
  · intro l hl
    change r.val u * (∏ b, wire I ℂ (l b)) * _ = 0
    by_cases he : ∀ b, (l b).1 = (l b).2
    · have hn : ¬ ∀ b, (l b).1 = (l a).1 := fun h =>
        hl ⟨(l a).1, funext fun b => Prod.ext (h b).symm ((h b).symm.trans (he b))⟩
      simp [F, w, weight, hn]
    · simp [wire, Finset.prod_boole, he]
  · intro i
    have eq : (∀ b, L.rel b (f i u) x) ↔ f i u = x :=
      ⟨L.separate, fun h => h ▸ fun _ => L.refl ..⟩
    change _ = r.val u * (∏ b, wire I ℂ (d i b)) * _
    simp [d, wire, F, w, weight, gate, Finset.prod_boole, eq]

lemma from_star [Fintype S] [Finite I] [Nonempty I]
    (a : S) (hc : Nat.card r.X ≤ Nat.card I) (h : ∀ x, ‖r.val x‖ ≤ B k) :
    Realizes (Raw.star a I) r.lay k r.val := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite r.X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨g, hg⟩ := e.injective.hasLeftInverse
  let c (i : I) := if e (g i) = i then r.val (g i) else 0
  have hb (i) : ‖c i‖ ≤ B k := by
    dsimp only [c]
    split
    · exact h _
    · rw [norm_zero]; exact B_nn _
  have hm := mux (L := r.lay) (r := Raw.one S) a
    (fun i _ => g i) (fun _ => Layout.local_const _ _ _) c hb
  refine (hm.source (by simp)).congr ?_
  intro x
  change ∑ i, ∑ _ : Unit, (if g i = x then 1 * c i else 0) = _
  simp only [Fintype.sum_unique, one_mul]
  rw [Finset.sum_eq_single_of_mem (e x) (Finset.mem_univ _)]
  · simp [c, hg x]
  · intro i _ hne
    split
    · rename_i hi; simp [c, hi, Ne.symm hne]
    · rfl

end Realizes
end Tropical
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Tropical/Simulation.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

local notation "gi" => GaussianInt.toComplex

variable {S S' X Y I : Type} {m : Mode}

variable {p q d k l : ℕ}

def Dyadic (k : ℕ) (z : ℂ) : Prop :=
  ∃ a : GaussianInt, 2 ^ k * z = gi a

/-- Approximate agreement in the given mode and precision. -/
def Close : Mode → ℕ → ℂ → ℂ → Prop
  | .strict, _, x, y => x = y
  | .mod, p, x, y => ∃ a, ‖x - y - 2 ^ p * gi a‖ ≤ (B p)⁻¹

lemma inv_B_nn (k : ℕ) : 0 ≤ (B k)⁻¹ := inv_nonneg.mpr (B_nn k)

lemma B_mul_inv (k l : ℕ) : B k * (B (l + k))⁻¹ = (B l)⁻¹ := by
  rw [add_comm, B_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (B_pos k).ne', one_mul]

lemma half_B (k : ℕ) : (B (k + 1))⁻¹ + (B (k + 1))⁻¹ = (B k)⁻¹ := by
  rw [← two_mul, show (2 : ℝ) = B 1 from (pow_one _).symm, B_mul_inv]

section Close

variable {x y z : ℂ}

lemma Close.of_norm (h : ‖x - y‖ ≤ (B p)⁻¹) : Close .mod p x y :=
  ⟨0, by simpa using h⟩

lemma Close.refl (x : ℂ) : Close m p x x := by
  cases m with
  | strict => rfl
  | mod => exact .of_norm (by rw [sub_self, norm_zero]; exact inv_B_nn _)

lemma Close.mono (h : Close m q x y) (hp : p ≤ q) : Close m p x y := by
  cases m with
  | strict => exact h
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
    refine ⟨2 ^ k * a, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← mul_assoc, ← pow_add]
    exact ha.trans (B_inv_mono hp)

lemma Close.sum [Fintype I] {f g : I → ℂ} (hc : Nat.card I ≤ 2 ^ k)
    (h : ∀ i, Close m (p + k) (f i) (g i)) :
    Close m p (∑ i, f i) (∑ i, g i) := by
  cases m with
  | strict => exact Finset.sum_congr rfl fun i _ => h i
  | mod =>
    simp only [Close] at h
    choose a ha using h
    refine ⟨2 ^ k * ∑ i, a i, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← mul_assoc, ← pow_add, map_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact (norm_total_le hc (inv_B_nn _) ha).trans_eq (B_mul_inv ..)

lemma Close.trans (h : Close m (p + 1) x y) (g : Close m (p + 1) y z) :
    Close m p x z := by
  cases m with
  | strict => exact Eq.trans h g
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := g
    refine ⟨2 * (a + b), ?_⟩
    rw [map_mul, map_ofNat, ← mul_assoc, ← pow_succ, map_add, mul_add,
      ← sub_add_sub_cancel x y z, add_sub_add_comm]
    exact (norm_add_le ..).trans ((add_le_add ha hb).trans_eq (half_B _))

lemma Close.mul (h : Close m (p + k) x y)
    (hz : m = .mod → Dyadic k z ∧ ‖z‖ ≤ B k) :
    Close m p (x * z) (y * z) := by
  cases m with
  | strict => exact congrArg (· * z) h
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨⟨b, hb⟩, hn⟩ := hz rfl
    refine ⟨b * a, ?_⟩
    rw [map_mul, ← hb, mul_right_comm (2 ^ k), ← mul_assoc, ← mul_assoc,
      ← pow_add, ← sub_mul, ← sub_mul, norm_mul, mul_comm]
    exact (mul_le_mul hn ha (norm_nonneg _) (B_nn _)).trans_eq (B_mul_inv ..)

lemma Close.mul_bit (h : Close m p x y) (hz : m = .mod → z = 0 ∨ z = 1) :
    Close m p (x * z) (y * z) := by
  cases m with
  | strict => exact congrArg (· * z) h
  | mod =>
    rcases hz rfl with rfl | rfl
    · rw [mul_zero, mul_zero]
      exact .refl _
    · rwa [mul_one, mul_one]

end Close

lemma bounded_factors [Fintype S] [Nonempty S] [Finite X]
    {L : Layout S X} {F : X → ℂ} (hp : L.Pure F) (hb : ∀ x, ‖F x‖ ≤ B k) :
    ∃ f : S → X → ℂ, (∀ s, L.At s (f s)) ∧
      (∀ s x, ‖f s x‖ ≤ B k) ∧ ∀ x, F x = ∏ s, f s x := by
  classical
  by_cases h : ∀ x, F x = 0
  · refine ⟨fun _ _ => 0, fun _ _ _ _ => rfl, ?_, ?_⟩
    · intro _ _; rw [norm_zero]; exact B_nn _
    · intro x; simp [h]
  obtain ⟨y, hy⟩ := not_forall.mp h
  have : Nonempty X := ⟨y⟩
  obtain ⟨g, hg, he⟩ := hp.factor_all
  choose p hmax using fun s => Finite.exists_max (fun x => ‖g s x‖)
  obtain ⟨z, hz⟩ := L.glue y p
  have hm (s x) : ‖g s x‖ ≤ ‖g s z‖ := by
    rw [hg s _ _ (hz s)]
    exact hmax s x
  have hn (s) : 0 < ‖g s z‖ := by
    change F y ≠ 0 at hy
    rw [he, Finset.prod_ne_zero_iff] at hy
    exact (norm_pos_iff.mpr (hy _ (Finset.mem_univ s))).trans_le (hm s y)
  have hz0 : F z ≠ 0 := by
    rw [he, Finset.prod_ne_zero_iff]
    exact fun s _ => norm_pos_iff.mp (hn s)
  let a := Classical.arbitrary S
  let c (s : S) := if s = a then F z else 1
  refine ⟨fun s x => c s * (g s x / g s z), ?_, ?_, ?_⟩
  · exact fun s => (hg s).then_apply (fun w => c s * (w / g s z))
  · intro s x
    rw [norm_mul, norm_div]
    refine (mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (hn s)).mpr (hm s x))).trans ?_
    dsimp only [c]
    split
    · exact hb z
    · rw [norm_one]; exact one_le_B _
  · intro x
    have hc : ∏ s, c s = F z := by simp [c]
    rw [Finset.prod_mul_distrib, hc, Finset.prod_div_distrib, ← he x, ← he z,
      mul_div_cancel₀ _ hz0]

lemma norm_prod_B (s : Finset I) {f : I → ℂ} (hf : ∀ i, ‖f i‖ ≤ B k) :
    ‖∏ i ∈ s, f i‖ ≤ B (k * s.card) := by
  rw [norm_prod, B_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hf i)

lemma perturb_prod (s : Finset I) {f g : I → ℂ} {ε : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ B k) (hg : ∀ i, ‖g i‖ ≤ B k)
    (hε : 0 ≤ ε) (he : ∀ i, ‖f i - g i‖ ≤ ε) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ B ((k + 1) * s.card) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hε
  | insert i s hi ih =>
    let l := (k + 1) * s.card
    have ew : B ((k + 1) * (insert i s).card) * ε =
        B k * (B l * ε) + B (l + k) * ε := by
      rw [Finset.card_insert_of_notMem hi, mul_add, mul_one,
        ← add_assoc, B_add _ 1, show B 1 = 2 from pow_one _]
      change B (l + k) * 2 * ε = _
      rw [mul_two, add_mul, B_add, mul_comm (B l), mul_assoc]
    rw [ew, Finset.prod_insert hi, Finset.prod_insert hi]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f i * ∏ j ∈ s, g j) _).trans ?_
    rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, mul_comm ‖f i - g i‖]
    refine add_le_add (mul_le_mul (hf i) ih (norm_nonneg _) (B_nn _))
      (mul_le_mul ?_ (he i) (norm_nonneg _) (B_nn _))
    refine (norm_prod_B s hg).trans (B_mono ?_)
    unfold l
    rw [Nat.add_mul]
    omega

lemma exists_dyadic (p : ℕ) (z : ℂ) :
    ∃ w, Dyadic p w ∧ ‖z - w‖ ≤ (B p)⁻¹ := by
  let y := 2 ^ p * z
  let a : GaussianInt := ⟨round y.re, round y.im⟩
  let w := gi a / 2 ^ p
  have e : 2 ^ p * w = gi a := mul_div_cancel₀ _ (by simp)
  refine ⟨w, ⟨a, e⟩, ?_⟩
  rw [← one_div, le_div_iff₀' (B_pos p)]
  rw [show B p = ‖(2:ℂ) ^ p‖ by simp [B], ← norm_mul, mul_sub, e]
  refine (Complex.norm_le_abs_re_add_abs_im (y - gi a)).trans ?_
  rw [Complex.sub_re, Complex.sub_im, GaussianInt.re_toComplex, GaussianInt.im_toComplex]
  exact (add_le_add (abs_sub_round _) (abs_sub_round _)).trans (by norm_num)

section Round

variable [Fintype S] [Nonempty S]
  {r : Raw S} {L : Layout S X} {T : X → ℂ}

/-- Bit budget multiplier to round a restriction kernel. -/
def roundCost (S : Type) := 3 + 3 * Nat.card S

lemma Realizes.round_factors [Fintype r.X] [Finite X]
    (hk : 1 ≤ k) (hr : r.Bounded k) (h : Realizes r L k T) :
    ∃ g : S → r.X × X → ℂ,
      (∀ s, (r.lay.prod L).At s (g s)) ∧
      (∀ s p, Dyadic (roundCost S * k) (g s p)) ∧
      (∀ s p, ‖g s p‖ ≤ B (roundCost S * k)) ∧
      ∀ x, Close .mod k (T x) (∑ i, r.val i * ∏ s, g s (i, x)) := by
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  obtain ⟨f, hf, hfb, hfe⟩ := bounded_factors hp hb
  let q := roundCost S * k
  choose d hd de using exists_dyadic q
  let g s p := d (f s p)
  have gb (s p) : ‖g s p‖ ≤ B (k + 1) := by
    refine (norm_le_insert' (g s p) (f s p)).trans ?_
    rw [B_add, show B 1 = 2 from pow_one _, mul_two]
    rw [norm_sub_rev]
    exact add_le_add (hfb s p) ((de _).trans ((inv_le_one_of_one_le₀ (one_le_B _)).trans (one_le_B _)))
  have hq : q = 3 * k + (3 * k) * Fintype.card S := by
    rw [← Nat.card_eq_fintype_card, mul_right_comm, ← add_mul]
    rfl
  refine ⟨g, fun s => (hf s).then_apply d, fun _ _ => hd _,
    fun s p => (gb s p).trans (B_mono (show k + 1 ≤ q by omega)), fun x => ?_⟩
  rw [he]
  refine Close.sum hr.card fun i => Close.of_norm ?_
  rw [← mul_sub, norm_mul, ← B_mul_inv k]
  refine mul_le_mul (hr.norm_le i) ?_ (norm_nonneg _) (B_nn _)
  rw [hfe]
  refine (perturb_prod Finset.univ
    (fun s => (hfb s _).trans (B_mono (Nat.le_succ k)))
    (fun s => gb s _) (inv_B_nn q) (fun _ => de _)).trans ?_
  rw [Finset.card_univ, hq, show k + k + k = 3 * k by omega, ← B_mul_inv (3 * k * Fintype.card S) (3 * k)]
  exact mul_le_mul_of_nonneg_right (B_mono (Nat.mul_le_mul_right _ (by omega))) (inv_B_nn _)

lemma Realizes.round_kernel [Fintype r.X] [Finite X] (m : Mode)
    (hk : 1 ≤ k) (hr : r.Bounded k) (h : Realizes r L k T) :
    let d := roundCost S * k * Fintype.card S
    ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
      (∀ p, ‖F p‖ ≤ B d) ∧ (∀ p, m = .mod → Dyadic d (F p)) ∧
      ∀ x, Close m k (T x) (∑ i, r.val i * F (i, x)) := by
  cases m with
  | strict =>
    obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
    refine ⟨F, hp, fun p => (hb p).trans (B_mono ?_), by simp, he⟩
    exact le_trans (Nat.le_mul_of_pos_left k (by unfold roundCost; omega))
      (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  | mod =>
    obtain ⟨g, hg, hd, hb, he⟩ := h.round_factors hk hr
    refine ⟨_, Layout.pure_prod (fun s _ => (hg s).pure), ?_, ?_, he⟩
    · intro p
      simpa using norm_prod_B Finset.univ (fun s => hb s p)
    · intro p _
      choose a ha using fun s => hd s p
      exact ⟨∏ s, a s, by
        rw [map_prod]
        simp_rw [← ha, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        rw [pow_mul]⟩

end Round

/-- One piece is available from a supply. -/
def Avail (A : Set (Obj S)) (L : Layout S X) (k : ℕ) (T : X → ℂ) : Prop :=
  ∃ r : Raw S, r.obj ∈ A ∧ Realizes r L k T

/-- Simulate `T` from resources `A`, in mode `m` at precision `p`, with entropy budget `h`
and kernel bound parameter `k`. -/
def Sim (m : Mode) (A : Set (Obj S)) (p h k : ℕ) (L : Layout S X) (T : X → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (G : I → X → ℂ), Nat.card I ≤ 2 ^ h ∧
    (∀ i, Avail A L k (G i)) ∧ ∀ x, Close m p (T x) (∑ i, G i x)

variable {A D : Set (Obj S)} {L : Layout S X} {M : Layout S Y}

variable {T U : X → ℂ} {r s t : Raw S} {h e : ℕ}

lemma Avail.sim (ha : Avail A L k T) : Sim m A p h k L T :=
  ⟨Unit, inferInstance, fun _ => T, by rw [Nat.card_unique]; exact Nat.one_le_pow _ _ (by decide),
    fun _ => ha, fun x => by rw [Fintype.sum_unique]; exact Close.refl _⟩

lemma Realizes.sim (hr : r.obj ∈ A) (hg : Realizes r L k T) : Sim m A p h k L T :=
  Avail.sim ⟨_, hr, hg⟩

namespace Sim

lemma congr (hs : Sim m A p h k L T) (he : ∀ x, T x = U x) :
    Sim m A p h k L U :=
  funext he ▸ hs

lemma mono (hs : Sim m A p h k L T) (hp : q ≤ p) (hh : h ≤ e) (hk : k ≤ l) :
    Sim m A q e l L T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, G, hc.trans (Nat.pow_le_pow_right (by decide) hh), fun i => ?_,
    fun x => (he x).mono hp⟩
  obtain ⟨r, hr, h⟩ := hg i
  exact ⟨r, hr, h.mono hk⟩

lemma of_strict (hs : Sim .strict A q h k L T) : Sim m A p h k L T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  exact ⟨I, inst, G, hc, hg, fun x => by
    rw [show T x = _ from he x]; exact Close.refl _⟩

lemma of_close (hs : Sim m A (p + 1) h k L T) (hu : ∀ x, Close m (p + 1) (U x) (T x)) :
    Sim m A p h k L U :=
  let ⟨I, inst, G, hc, hg, he⟩ := hs
  ⟨I, inst, G, hc, hg, fun x => (hu x).trans (he x)⟩

lemma pull (hs : Sim m A p h k L T) {f : Y → X} (hf : M.Local L f) :
    Sim m A p h k M (fun y => T (f y)) := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, fun i y => G i (f y), hc, fun i => ?_, fun _ => he _⟩
  obtain ⟨r, hr, g⟩ := hg i
  exact ⟨r, hr, g.pull hf⟩

lemma iso (hs : Sim m A p h k r.lay r.val) (eq : r.obj = t.obj) :
    Sim m A p h k t.lay t.val :=
  let ⟨_, hf, hv⟩ := Raw.obj_eq.mp eq.symm
  (hs.pull hf).congr (fun _ => (hv _).symm)

/-- A site mapping chosen independently on each supplying object. -/
lemma relocate (hs : Sim m A p h k L T) {L' : Layout S' X} {A' : Set (Obj S')}
    (hf : ∀ x ∈ A, ∃ f : S → S', L.map f = L' ∧ Obj.map f x ∈ A') :
    Sim m A' p h k L' T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, G, hc, fun i => ?_, he⟩
  obtain ⟨r, hr, g⟩ := hg i
  obtain ⟨f, rfl, h⟩ := hf _ hr
  exact ⟨r.map f, h, g.map f⟩

lemma prod (hs : Sim m A p h k L T) (r : Raw S) (hr : r.obj.Allowed m)
    (hD : ∀ x ∈ A, x * r.obj ∈ D) :
    Sim m D p h k (L.prod r.lay) (tmul T r.val) := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, fun i => tmul (G i) r.val, hc, fun i => ?_, ?_⟩
  · obtain ⟨s, hs, g⟩ := hg i
    exact ⟨s.prod r, hD _ hs, g.prod (Realizes.refl r 0)⟩
  · intro x
    simp only [tmul_apply, ← Finset.sum_mul]
    exact (he x.1).mul_bit (fun hm => Obj.allowed_obj.mp hr hm _)

lemma sum [Fintype I] {G : I → X → ℂ} (hc : Nat.card I ≤ 2 ^ e)
    (hs : ∀ i, Sim m A (p + e) h k L (G i)) :
    Sim m A p (e + h) k L (fun x => ∑ i, G i x) := by
  unfold Sim at hs
  choose J inst G' hcard hg he using hs
  refine ⟨Sigma J, inferInstance, fun ij => G' ij.1 ij.2, ?_, fun ij => hg _ _, ?_⟩
  · simp only [Nat.card_eq_fintype_card] at *
    rw [Fintype.card_sigma, pow_add]
    exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hcard i)).trans (by
      rw [Finset.card_univ, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hc)
  · intro x
    rw [Fintype.sum_sigma]
    exact Close.sum hc fun i => he i x

lemma post [Fintype X] (hs : Sim m A (p + d + l) h k L T)
    (hc : Nat.card X ≤ 2 ^ d) {F : X × Y → ℂ} (hp : (L.prod M).Pure F)
    (hb : ∀ p, ‖F p‖ ≤ B l) (hd : ∀ p, m = .mod → Dyadic l (F p)) :
    Sim m A p h (d + (k + l)) M (fun y => ∑ x, T x * F (x, y)) := by
  obtain ⟨I, inst, G, hcard, hg, he⟩ := hs
  refine ⟨I, inst, fun i y => ∑ x, G i x * F (x, y), hcard, fun i => ?_, ?_⟩
  · obtain ⟨r, hr, g⟩ := hg i
    exact ⟨r, hr, g.post hp hb hc⟩
  · intro y
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    exact Close.sum hc (fun x => (he x).mul (fun hm => ⟨hd _ hm, hb _⟩))

lemma realize [Fintype S] [Nonempty S] [Finite Y] (hq : p + 1 ≤ q)
    (hr : r.Bounded q)
    (hs : Sim m A (q + q + roundCost S * q * Fintype.card S) h k r.lay r.val)
    {G : Y → ℂ} (hg : Realizes r M q G) :
    Sim m A p h (q + (k + roundCost S * q * Fintype.card S)) M G := by
  let := Fintype.ofFinite r.X
  obtain ⟨F, hp, hb, hd, he⟩ := hg.round_kernel m (by omega) hr
  exact ((hs.post hr.card hp hb hd).mono hq le_rfl le_rfl).of_close
    (fun y => (he y).mono hq)

/-- Precision multiplier to request from an inner simulation. -/
def inner (S : Type) := 2 + roundCost S * Nat.card S

lemma compose [Fintype S] [Nonempty S] [Finite X]
    (hs : Sim m A (p + 1) e q L T) (hq : p + 1 + e + 1 ≤ q)
    (hb : ∀ x ∈ A, x.Bounded q)
    (hi : ∀ r : Raw S, r.obj ∈ A → Sim m D (inner S * q) h k r.lay r.val) :
    Sim m D p (e + h) (inner S * q + k) L T := by
  have eq : inner S * q = q + q + roundCost S * q * Fintype.card S := by
    rw [inner, Nat.card_eq_fintype_card, add_mul, two_mul, mul_right_comm]
  rw [eq] at hi
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine (sum hc (fun i => ?_)).of_close he
  obtain ⟨r, hr, g⟩ := hg i
  exact ((hi r hr).realize hq (Obj.bounded_obj.mp (hb _ hr)) g).mono le_rfl le_rfl (by omega)

lemma expand (hr : r.Bounded k) (ha : 1 ∈ A) : Sim m A p k k r.lay r.val := by
  classical
  let := Fintype.ofFinite r.X
  let g (i x : r.X) : ℂ := (if x = i then 1 else 0) * r.val i
  refine ⟨r.X, inferInstance, g, hr.card, fun i => ?_, fun x => ?_⟩
  · have hg : r.lay.Pure (g i) :=
      (Layout.pure_eq r.lay.local_id (r.lay.local_const r.lay i)).mul (Layout.pure_const _ _)
    have hb (x) : ‖g i x‖ ≤ B k := by
      dsimp only [g]
      split
      · rw [one_mul]; exact hr.norm_le _
      · rw [zero_mul, norm_zero]; exact B_nn _
    refine ⟨Raw.one S, ha, (Realizes.local_mul
      (r.lay.local_const (Raw.one S).lay ()) hg hb).congr ?_⟩
    exact fun x => one_mul _
  · rw [show ∑ i, g i x = r.val x by simp [g]]
    exact Close.refl _

end Sim

open scoped Pointwise

/-- At one length (precision, entropy and kernel-bound bits are parameters). -/
def Play (m : Mode) (p h k : ℕ) (A D : Set (Obj S)) : Prop :=
  ∀ r : Raw S, r.obj ∈ A → Sim m D p h k r.lay r.val

namespace Play

lemma mk (hs : ∀ x ∈ A, ∃ r : Raw S, r.obj = x ∧ Sim m D p h k r.lay r.val) :
    Play m p h k A D :=
  fun _ hx =>
    let ⟨_, eq, hs⟩ := hs _ hx
    hs.iso eq

lemma singleton (hs : Sim m D p h k r.lay r.val) : Play m p h k {r.obj} D :=
  mk (by rintro _ rfl; exact ⟨_, rfl, hs⟩)

lemma mono (hs : Play m p h k A D) (hp : q ≤ p) (hh : h ≤ e) (hk : k ≤ l) :
    Play m q e l A D :=
  fun _ hx => (hs _ hx).mono hp hh hk

lemma of_subset (hs : A ⊆ D) : Play m p h k A D :=
  fun _ hx => Realizes.sim (hs hx) (Realizes.refl _ _)

lemma of_dvd (ha : ∀ x ∈ A, x.Bounded k) (hd : ∀ y ∈ D, y.Bounded l)
    (g : ∀ x ∈ A, ∃ y ∈ D, x ∣ y) :
    Play m p h (k + l) A D := by
  intro r hr
  obtain ⟨y, hy, d⟩ := g _ hr
  obtain ⟨s, rfl⟩ := y.exists_rep
  exact Realizes.sim hy (.of_dvd (ha _ hr) (hd _ hy) d)

lemma mul (hs : Play m p h k A D)
    (C : Set (Obj S)) (hc : ∀ z ∈ C, z.Allowed m) :
    Play m p h k (A * C) (D * C) := by
  apply mk
  intro _ hw
  obtain ⟨x, hx, z, hz, rfl⟩ := Set.mem_mul.mp hw
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨t, rfl⟩ := z.exists_rep
  exact ⟨r.prod t, rfl,
    (hs r hx).prod t (hc _ hz) (fun _ hy => Set.mul_mem_mul hy hz)⟩

lemma map (hs : Play m p h k A D) (f : S → S') :
    Play m p h k (Obj.map f '' A) (Obj.map f '' D) := by
  apply mk
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact ⟨r.map f, rfl, (hs r hx).relocate
    (fun _ hy => ⟨f, rfl, Set.mem_image_of_mem _ hy⟩)⟩

lemma retract (f : S → S') {C : Set (Obj S')} (hs : Play m p h k (Obj.map f '' A) C)
    (move : ∀ z ∈ C, ∃ g, g ∘ f = id ∧ Obj.map g z ∈ D) :
    Play m p h k A D := by
  intro r hr
  refine (hs (r.map f) (Set.mem_image_of_mem _ hr)).relocate ?_
  intro z hz
  obtain ⟨g, he, hm⟩ := move z hz
  exact ⟨g, by change (r.lay.map f).map g = _; rw [← Layout.map_comp, he, Layout.map_id], hm⟩

end Play

open Filter

/-- An asymptotic comparison at precision rate p (bits per length)
and entropy budget 1/d (we will quantify over positive d). -/
def Run (m : Mode) (p d : ℕ) (a b : ℕ → Set (Obj S)) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, Play m (p * n) (n / d) (k * n) (a n) (b n)

variable {a b c : ℕ → Set (Obj S)}

namespace Run

lemma of_subset (hs : ∀ n, a n ⊆ b n) : Run m p d a b :=
  ⟨0, Eventually.of_forall fun n => Play.of_subset (hs n)⟩

lemma of_strict (hs : Run .strict q d a b) : Run m p d a b :=
  let ⟨k, hk⟩ := hs
  ⟨k, hk.mono (fun _ g _ hx => (g _ hx).of_strict)⟩

lemma union (hs : Run m p d a c) (ht : Run m p d b c) :
    Run m p d (fun n => a n ∪ b n) c := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := ht
  refine ⟨max k l, ?_⟩
  filter_upwards [hk, hl]
  rintro n g g' r (hr | hr)
  · exact (g r hr).mono le_rfl le_rfl (Nat.mul_le_mul_right n (le_max_left ..))
  · exact (g' r hr).mono le_rfl le_rfl (Nat.mul_le_mul_right n (le_max_right ..))

lemma mul (hs : Run m p d a b) (c : ℕ → Set (Obj S)) (hc : ∀ n, ∀ z ∈ c n, Obj.Allowed z m) :
    Run m p d (fun n => a n * c n) (fun n => b n * c n) :=
  let ⟨k, hk⟩ := hs
  ⟨k, hk.mono fun n g => g.mul _ (hc n)⟩

lemma of_dvd (ha : ExpBound a) (hb : ExpBound b)
    (g : ∀ᶠ n in atTop, ∀ x ∈ a n, ∃ y ∈ b n, x ∣ y) :
    Run m p d a b := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨k + l, ?_⟩
  filter_upwards [hk, hl, g] with n hk hl hg
  rw [add_mul]
  exact Play.of_dvd hk hl hg

lemma expand (hb : ∀ᶠ n in atTop, ∀ x ∈ a n, x.Bounded (n / d)) :
    Run m p d a (fun _ => 1) := by
  refine ⟨1, ?_⟩
  filter_upwards [hb] with n hn
  rw [one_mul]
  intro r hr
  exact (Sim.expand (hn _ hr) (Set.mem_one.mpr rfl)).mono le_rfl le_rfl (Nat.div_le_self ..)

lemma compose [Fintype S] [Nonempty S] (hs : Run m (p + 1) (d * 2) a b)
    (hb : ExpBound b)
    (hi : ∀ q, Run m q (d * 2) b c) : Run m p d a c := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := hb
  let q := k + l + (p + 3)
  obtain ⟨u, hu⟩ := hi (Sim.inner S * q)
  refine ⟨Sim.inner S * q + u, ?_⟩
  filter_upwards [hk, hl, hu, eventually_ge_atTop 1] with n g hl gu hn
  rw [add_mul, mul_assoc]
  rw [mul_assoc] at gu
  intro r hr
  have g' := (g r hr).mono (q := p * n + 1) (by rw [add_mul]; omega) le_rfl
    (Nat.mul_le_mul_right n (show k ≤ q by dsimp [q]; omega))
  have cost : n / (d * 2) + n / (d * 2) ≤ n / d := by rw [← Nat.div_div_eq_div_mul]; omega
  refine (g'.compose ?_ ?_ gu).mono le_rfl cost le_rfl
  · have := Nat.div_le_self n (d * 2)
    unfold q
    rw [add_mul, add_mul p]
    omega
  · exact fun _ hx => (hl _ hx).mono (Nat.mul_le_mul_right _ (by dsimp [q]; omega))

end Run

lemma tendsto_divide (hk : 0 < k) : Tendsto (fun n => n / k) atTop atTop :=
  (map_div_atTop_eq_nat k hk).le

lemma Run.sample (hs : Run m (p * (2 * k)) d a b) (hk : 0 < k) :
    Run m p d (fun n => a (n / k)) (fun n => b (n / k)) := by
  obtain ⟨u, hu⟩ := hs
  refine ⟨u, ?_⟩
  filter_upwards [(tendsto_divide hk).eventually hu, eventually_ge_atTop k] with n g hn
  have le := Nat.div_le_self n k
  refine g.mono ?_ (Nat.div_le_div_right le) (Nat.mul_le_mul_left u le)
  rw [mul_assoc, mul_assoc]
  apply Nat.mul_le_mul_left
  have := Nat.le_mul_of_pos_right k (Nat.div_pos hn hk)
  have := Nat.div_add_mod n k
  have := Nat.mod_lt n hk
  omega

lemma ExpBound.sample (ha : ExpBound a) (hk : 0 < k) : ExpBound (fun n => a (n / k)) := by
  obtain ⟨u, hu⟩ := ha
  refine ⟨u, ?_⟩
  filter_upwards [(tendsto_divide hk).eventually hu] with n h
  exact fun _ hx => (h _ hx).mono (Nat.mul_le_mul_left u (Nat.div_le_self ..))

lemma expBound_ray (x : Obj S) : ExpBound (fun n => {x ^ n}) := by
  obtain ⟨k, hk⟩ := x.exists_bounded
  exact ⟨k, Eventually.of_forall (by rintro n _ rfl; exact hk.pow n)⟩

lemma ExpBound.map (ha : ExpBound a) (f : S → S') :
    ExpBound (fun n => Obj.map f '' a n) :=
  let ⟨k, hk⟩ := ha
  ⟨k, hk.mono (by rintro n g _ ⟨x, hx, rfl⟩; exact (g x hx).map f)⟩

lemma Run.power_res (hrs : r.lay.Res r.val s.lay s.val) :
    Run m p d (fun n => {s.obj ^ n}) (fun n => {r.obj ^ n}) := by
  obtain ⟨k, hk⟩ := Realizes.exists_of_res hrs
  refine ⟨k, Eventually.of_forall (fun n => ?_)⟩
  dsimp only
  rw [← Raw.power_obj, ← Raw.power_obj]
  exact Play.singleton ((hk.power n).sim (Set.mem_singleton _))

lemma ExpBound.from_star [Fintype S] (ha : ExpBound a) (s : S) (m : Mode) :
    ∃ k : ℕ, ∀ p d, Run m p d a (fun n => {(Raw.star s (Fin 2)).obj ^ (k * n)}) := by
  obtain ⟨k, hk⟩ := ha
  refine ⟨k, fun p d => ⟨k, hk.mono (fun n g r hr => ?_)⟩⟩
  have hb := Obj.bounded_obj.mp (g _ hr)
  dsimp only
  rw [Raw.star_pow]
  refine Realizes.sim (Set.mem_singleton _) (.from_star s ?_ hb.norm_le)
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
  exact hb.card

end Tropical
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Tropical/Trajectory.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open scoped Pointwise

open Filter

variable {S S' S'' : Type} {m : Mode}

namespace Traj

def eval (n : ℕ) : Traj S m →* Set (Obj S) where
  toFun x := x.atN n
  map_mul' _ _ := rfl
  map_one' := rfl

@[simp] lemma mul_atN (x y : Traj S m) (n) :
    (x * y).atN n = x.atN n * y.atN n := rfl

@[simp] lemma pow_atN (x : Traj S m) (k n : ℕ) :
    (x ^ k).atN n = x.atN n ^ k := map_pow (eval n) x k

lemma le_iff {x y : Traj S m} : x ≤ y ↔ ∀ n, x.atN n ⊆ y.atN n := Iff.rfl

def map (f : S → S') : Traj S m →* Traj S' m where
  toFun x := {
    atN n := Obj.map f '' x.atN n
    nonempty n := (x.nonempty n).image _
    allowed := by
      rintro n _ ⟨a, ha, rfl⟩
      exact (x.allowed _ a ha).map _
    bound := x.bound.map _
  }
  map_one' := extn fun _ => show Obj.map f '' {1} = {1} by rw [Set.image_singleton, map_one]
  map_mul' _ _ := extn fun _ => Set.image_mul _

@[simp] lemma map_atN (f : S → S') (x : Traj S m) (n) :
    (map f x).atN n = Obj.map f '' x.atN n := rfl

lemma map_sup (f : S → S') (x y : Traj S m) : map f (x ⊔ y) = map f x ⊔ map f y :=
  extn fun _ => Set.image_union ..

lemma map_map (f : S → S') (g : S' → S'') (x : Traj S m) :
    map g (map f x) = map (g ∘ f) x := by
  refine extn (fun n => ?_)
  rw [map_atN, map_atN, map_atN, Set.image_image, funext (Obj.map_map f g)]

@[simp] lemma map_id (x : Traj S m) : map id x = x := by
  refine extn (fun n => ?_)
  rw [map_atN, show (Obj.map id : Obj S → Obj S) = id from funext Obj.map_id, Set.image_id]

def sample {k : ℕ} (hk : 0 < k) : Traj S m →* Traj S m where
  toFun x := {
    atN n := x.atN (n / k)
    nonempty _ := x.nonempty _
    allowed _ := x.allowed _
    bound := x.bound.sample hk
  }
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma sample_atN {k : ℕ} (hk : 0 < k) (x : Traj S m) (n) :
    (sample hk x).atN n = x.atN (n / k) := rfl

/-- Change mode of trajectory from modular to strict (more objects allowed). -/
def lift : Traj S .mod →* Traj S .strict where
  toFun x := {
    atN := x.atN
    nonempty := x.nonempty
    allowed := fun _ _ _ => Obj.allowed_strict _
    bound := x.bound
  }
  map_one' := rfl
  map_mul' _ _ := rfl

end Traj

/-- Transaction (simulation) preorder: arbitrarily high precision rate
and low entropy rate. -/
def Tx (x y : Traj S m) : Prop :=
  ∀ p d, 0 < d → Run m p d x.atN y.atN

variable {x y z : Traj S m}

lemma Tx.of_le (h : x ≤ y) : Tx x y := fun _ _ _ => Run.of_subset h

lemma Tx.of_dvd (h : ∀ᶠ n in atTop, ∀ a ∈ x.atN n, ∃ b ∈ y.atN n, a ∣ b) : Tx x y :=
  fun _ _ _ => Run.of_dvd x.bound y.bound h

lemma Tx.trans [Fintype S] [Nonempty S] (h : Tx x y) (g : Tx y z) : Tx x z :=
  fun p d hd =>
    have hpos : 0 < d * 2 := by omega
    (h (p + 1) _ hpos).compose y.bound (fun q => g q _ hpos)

lemma tx_compatible [Fintype S] [Nonempty S] : Compatible (Tx (S := S) (m := m)) where
  of_le := Tx.of_le
  trans := Tx.trans
  mul_right z h p d hd := (h p d hd).mul _ z.allowed
  sup_le h g p d hd := (h p d hd).union (g p d hd)
  one_le x := by
    refine Tx.of_dvd (Eventually.of_forall (fun n a ha => ?_))
    obtain ⟨b, hb⟩ := x.nonempty n
    exact ⟨b, hb, by rw [Set.mem_one.mp ha]; exact one_dvd _⟩

lemma Tx.map (h : Tx x y) (f : S → S') : Tx (Traj.map f x) (Traj.map f y) :=
  fun p d hd =>
    let ⟨k, hk⟩ := h p d hd
    ⟨k, hk.mono (fun _ g => g.map f)⟩

lemma Tx.sample (h : Tx x y) {k : ℕ} (hk : 0 < k) :
    Tx (Traj.sample hk x) (Traj.sample hk y) :=
  fun _ d hd => (h _ d hd).sample hk

lemma Tx.konst (a : Obj S) (ha : a.Allowed m) : Tx (Traj.konst a ha) 1 := by
  intro p d hd
  obtain ⟨k, hk⟩ := a.exists_bounded
  exact Run.expand ((tendsto_divide hd).eventually (eventually_ge_atTop k) |>.mono (by
    intro n hn b hb
    rw [show b = a from hb]
    exact hk.mono hn))

lemma Tx.drop [Fintype S] [Nonempty S]
    (h : ∀ d : ℕ, 0 < d → ∃ z : Traj S m, Tx x (y * z) ∧
      ∀ᶠ n in atTop, ∀ a ∈ z.atN n, a.Bounded (n / d)) : Tx x y := by
  intro p d hd
  have hd' : 0 < d * 2 := by omega
  obtain ⟨z, htx, hb⟩ := h _ hd'
  rw [mul_comm] at htx
  refine (htx (p + 1) _ hd').compose (z * y).bound (fun q => ?_)
  simpa only [one_mul] using! (Run.expand (p := q) hb).mul _ y.allowed

open Classical in
/-- Powers trajectory. Defaults to one for disallowed objects. -/
def ray (m : Mode) (a : Obj S) : Traj S m :=
  if ha : a.Allowed m then
    ⟨(fun n => {a ^ n}), (fun _ => Set.singleton_nonempty _),
      (by rintro n _ rfl; exact ha.pow n), expBound_ray _⟩
  else 1

variable {a b : Obj S}

lemma ray_atN (ha : a.Allowed m) (n) : (ray m a).atN n = {a ^ n} := by
  rw [ray, dif_pos ha]

lemma ray_one : ray m (1 : Obj S) = 1 :=
  Traj.extn fun n => by rw [ray_atN Obj.allowed_one, one_pow]; rfl

lemma ray_mul (ha : a.Allowed m) (hb : b.Allowed m) :
    ray m (a * b) = ray m a * ray m b :=
  Traj.extn fun n => by
    rw [ray_atN (ha.mul hb), Traj.mul_atN, ray_atN ha, ray_atN hb,
      Set.singleton_mul_singleton, mul_pow]

lemma ray_pow (ha : a.Allowed m) (k : ℕ) :
    ray m (a ^ k) = ray m a ^ k :=
  Traj.extn fun n => by
    rw [ray_atN (ha.pow k), Traj.pow_atN, ray_atN ha, Set.singleton_pow,
      ← pow_mul, ← pow_mul, mul_comm]

lemma ray_prod {I : Type} (s : Finset I) {f : I → Obj S} (hf : ∀ i, (f i).Allowed m) :
    ray m (∏ i ∈ s, f i) = ∏ i ∈ s, ray m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ray_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ray_mul (hf i) (Obj.allowed_prod _ hf), ih]

lemma map_ray (ha : a.Allowed m) (f : S → S') :
    Traj.map f (ray m a) = ray m (Obj.map f a) :=
  Traj.extn fun n => by
    rw [Traj.map_atN, ray_atN ha, ray_atN (ha.map f), Set.image_singleton, map_pow]

lemma lift_ray (ha : a.Allowed .mod) :
    Traj.lift (ray .mod a) = ray .strict a :=
  Traj.extn fun n => (ray_atN ha n).trans (ray_atN (Obj.allowed_strict a) n).symm

lemma Tx.ray_res {r s : Raw S} (hr : r.obj.Allowed m) (hs : s.obj.Allowed m)
    (h : r.lay.Res r.val s.lay s.val) :
    Tx (ray m s.obj) (ray m r.obj) := by
  intro p d _
  rw [funext (ray_atN hr), funext (ray_atN hs)]
  exact Run.power_res h

lemma star_unit [Fintype S] (s : S) :
    IsPowerUnit Tx (ray m (Raw.star s (Fin 2)).obj) := by
  intro x
  obtain ⟨k, hk⟩ := x.bound.from_star s m
  refine ⟨k, ?_⟩
  have ha : (Raw.star s (Fin 2)).obj.Allowed m := Raw.star_allowed _
  rw [← ray_pow ha]
  intro p d _
  rw [funext (ray_atN (ha.pow k))]
  simp_rw [← pow_mul]
  exact hk p d

section Finite

variable [Fintype S] [Nonempty S]

/-- The two directions of stability under sampling at n/k and taking kth power.
We need one direction for each side of the desired comparison. -/
structure Stable (x : Traj S m) : Prop where
  entry {k : ℕ} (hk : 0 < k) : Tx x (Traj.sample hk (x ^ k))
  exit {k : ℕ} (hk : 0 < k) : Tx (Traj.sample hk (x ^ k)) x

theorem Stable.compare (hx : Stable x) (hy : Stable y)
    (hv : ∀ v, IsPrice Tx v → v x ≤ v y) : Tx x y := by
  let s := Classical.arbitrary S
  let a := (Raw.star s (Fin 2)).obj
  have ha : a.Allowed m := Raw.star_allowed _
  obtain ⟨k, hk⟩ := a.exists_bounded
  refine Tx.drop (fun d hd => ?_)
  let M := k * d + 1
  obtain ⟨j, hj, hr⟩ := tx_compatible.iterates (star_unit s) hv M
  have hpos : 0 < M * j := Nat.mul_pos (Nat.succ_pos _) hj
  have hs := hr.sample hpos
  rw [map_mul] at hs
  refine ⟨Traj.sample hpos (ray m a ^ j),
    (hx.entry hpos).trans (hs.trans (tx_compatible.mul_right _ (hy.exit hpos))),
    Eventually.of_forall (fun n => ?_)⟩
  rw [← ray_pow ha, Traj.sample_atN, ray_atN (ha.pow j)]
  intro b hb
  rw [Set.mem_singleton_iff.mp hb]
  refine ((hk.pow j).pow _).mono ((Nat.le_div_iff_mul_le hd).mpr ?_)
  rw [mul_right_comm, mul_right_comm k j d]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans
    (Nat.mul_div_le n (M * j))

lemma IsPrice.extend_strict {v : Traj S .mod → ℝ} (hv : IsPrice Tx v) :
    ∃ w, IsPrice Tx w ∧ ∀ x, w (Traj.lift x) = v x := by
  let s := Classical.arbitrary S
  refine tx_compatible.extend_image hv Traj.lift (fun _ _ => rfl)
    (fun _ _ h p d hd => (h p d hd).of_strict) (u := ray .mod (Raw.star s (Fin 2)).obj) ?_
  rw [lift_ray (Raw.star_allowed _)]
  exact star_unit s

end Finite

/-- Relocate sites; choice of where they go can depend on the object in the menu. -/
def Moves (f : S → S') (u : Traj S' m) (x : Traj S m) : Prop :=
  ∀ n a, a ∈ u.atN n → ∃ g, g ∘ f = id ∧ Obj.map g a ∈ x.atN n

variable {f : S → S'} {u w : Traj S' m}

lemma Moves.retract {g : S' → S} (hg : g ∘ f = id) (u : Traj S' m) :
    Moves f u (Traj.map g u) :=
  fun _ _ ha => ⟨g, hg, Set.mem_image_of_mem _ ha⟩

lemma Moves.sup (h : Moves f u x) (h' : Moves f w y) : Moves f (u ⊔ w) (x ⊔ y) := by
  rintro n a (ha|ha)
  · obtain ⟨g, e, hg⟩ := h _ _ ha; exact ⟨g, e, .inl hg⟩
  · obtain ⟨g, e, hg⟩ := h' _ _ ha; exact ⟨g, e, .inr hg⟩

lemma Moves.transfer (h : Moves f u y) (g : Tx (Traj.map f x) u) : Tx x y :=
  fun p d hd =>
    let ⟨k, hk⟩ := g p d hd
    ⟨k, hk.mono (fun n hn => Play.retract f hn (h n))⟩

lemma IsPrice.site_extend [Fintype S'] [Nonempty S']
    {v : Traj S m → ℝ} (hv : IsPrice Tx v)
    (f : S → S') (g h : S' → S) (hg : g ∘ f = id) (hh : h ∘ f = id)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ v', IsPrice Tx v' ∧ (∀ x, v' (Traj.map f x) = v x) ∧
      (∀ u, v' u ≤ (1-t) * v (Traj.map g u) + t * v (Traj.map h u)) := by
  refine tx_compatible.extend_move (star_unit (Classical.arbitrary S')) hv (Traj.map f)
    (fun u => (1-t) * v (Traj.map g u) + t * v (Traj.map h u)) ?_ ?_ (Moves f)
    (fun _ _ _ _ => Moves.sup) (fun _ _ _ h hm => hm.transfer h) ?_
  · intro u w
    rw [map_mul, map_mul, hv.mul, hv.mul, mul_add, mul_add, add_add_add_comm]
  · intro x
    rw [Traj.map_map, Traj.map_map, hg, hh, Traj.map_id, ← add_mul, sub_add_cancel, one_mul]
  · intro u
    have e (r : ℝ) : r ≤ (1-t) * r + t * r := by rw [← add_mul, sub_add_cancel, one_mul]
    rcases le_total (v (Traj.map g u)) (v (Traj.map h u)) with le | le
    · exact ⟨_, Moves.retract hg u,
        (e _).trans (add_le_add_right (mul_le_mul_of_nonneg_left le ht.1) _)⟩
    · exact ⟨_, Moves.retract hh u, (e _).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr ht.2)) _)⟩

lemma IsPrice.comap {v : Traj S' m → ℝ} (hv : IsPrice Tx v) (f : S → S') :
    IsPrice Tx (fun x => v (Traj.map f x)) where
  mono h := hv.mono (h.map f)
  mul x y := by rw [map_mul, hv.mul]
  sup x y := by rw [Traj.map_sup, hv.sup]

structure Basket (S : Type) (m : Mode) (I : Type) where
  letter : I → Obj S
  allowed (i) : (letter i).Allowed m
  weight : I → ℝ
  pos (i) : 0 < weight i

namespace Basket

variable {I : Type} [Fintype I] (b : Basket S m I)

def cost (p : I → ℕ) : ℝ := ∑ i, (p i : ℝ) * b.weight i

def pack (p : I → ℕ) : Obj S := ∏ i, b.letter i ^ p i

lemma pack_zero : b.pack 0 = 1 := by simp [pack]

lemma cost_zero : b.cost 0 = 0 := by simp [cost]

lemma pack_add (p q) : b.pack (p + q) = b.pack p * b.pack q := by
  simp only [pack, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

lemma cost_add (p q) : b.cost (p + q) = b.cost p + b.cost q := by
  simp only [cost, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

lemma pack_scale (p : I → ℕ) (k : ℕ) :
    b.pack (fun i => p i * k) = b.pack p ^ k := by
  simp only [pack, pow_mul, Finset.prod_pow]

lemma cost_scale (p : I → ℕ) (k : ℕ) :
    b.cost (fun i => p i * k) = b.cost p * k := by
  simp only [cost, Nat.cast_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..

lemma pack_allowed (p) : (b.pack p).Allowed m :=
  Obj.allowed_prod _ fun i => (b.allowed i).pow _

lemma cost_mono : Monotone b.cost :=
  fun _ _ h => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h i)) (b.pos i).le

lemma le_cost (p : I → ℕ) (i) : p i * b.weight i ≤ b.cost p :=
  Finset.single_le_sum (f := fun i => (p i : ℝ) * b.weight i)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (b.pos i).le) (Finset.mem_univ i)

lemma pack_dvd {p q} (h : p ≤ q) : b.pack p ∣ b.pack q :=
  Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (h i)

def menu (c : ℝ) : Set (Obj S) :=
  {x | ∃ p, b.cost p ≤ c ∧ b.pack p = x}

/-- One kind of letter. -/
lemma pow_mem (i) (k : ℕ) {c : ℝ} (h : k * b.weight i ≤ c) :
    b.letter i ^ k ∈ b.menu c := by
  classical
  refine ⟨fun j => if j = i then k else 0, ?_, ?_⟩
  · simpa [cost, apply_ite] using h
  · simp [pack, apply_ite]

lemma one_mem {c : ℝ} (hc : 0 ≤ c) : 1 ∈ b.menu c :=
  ⟨0, by simpa [b.cost_zero], b.pack_zero⟩

lemma menu_mono {c d} (h : c ≤ d) : b.menu c ⊆ b.menu d := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp.trans h, rfl⟩

lemma mul_mem {c d x y} (hx : x ∈ b.menu c) (hy : y ∈ b.menu d) :
    x * y ∈ b.menu (c + d) := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  exact ⟨p + q, by rw [b.cost_add]; exact add_le_add hp hq, b.pack_add ..⟩

lemma menu_pow (c : ℝ) (k : ℕ) : b.menu c ^ k ⊆ b.menu (k * c) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact Set.singleton_subset_iff.mpr (b.one_mem le_rfl)
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    intro _ h
    obtain ⟨_, hx, _, hy, rfl⟩ := Set.mem_mul.mp h
    exact b.mul_mem (ih hx) hy

lemma word_mem {J : Type} (s : Finset J) (f : J → I) :
    (∏ j ∈ s, b.letter (f j)) ∈ b.menu (∑ j ∈ s, b.weight (f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact b.one_mem le_rfl
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    refine b.mul_mem ?_ ih
    rw [← pow_one (b.letter (f j))]
    exact b.pow_mem _ _ (by simp)

/-- Each multiplicity is linear in the budget. -/
lemma counts_bounded : ∃ C : I → ℕ, ∀ (n : ℕ) (p : I → ℕ), b.cost p ≤ n →
    ∀ i, p i ≤ C i * n := by
  choose C hC using fun i => exists_nat_gt (b.weight i)⁻¹
  refine ⟨C, ?_⟩
  intro n p hp i
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hC i).le (Nat.cast_nonneg n))
  rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ (b.pos i)]
  exact (b.le_cost p i).trans hp

lemma finite_cost (c : ℝ) : Set.Finite {p | b.cost p ≤ c} := by
  obtain ⟨C, hC⟩ := b.counts_bounded
  obtain ⟨n, hn⟩ := exists_nat_gt c
  exact (Set.Finite.pi' (fun i => Set.finite_Iic (C i * n))).subset
    (fun p hp => hC n p ((show b.cost p ≤ c from hp).trans hn.le))

def traj : Traj S m where
  atN n := b.menu n
  nonempty n := ⟨_, b.one_mem (Nat.cast_nonneg n)⟩
  allowed := by rintro _ _ ⟨p, _, rfl⟩; exact b.pack_allowed p
  bound := by
    obtain ⟨C, hC⟩ := b.counts_bounded
    choose k hk using fun i => (b.letter i).exists_bounded
    refine ⟨∑ i, k i * C i, Eventually.of_forall ?_⟩
    rintro n _ ⟨p, hp, rfl⟩
    rw [Finset.sum_mul]
    exact Obj.bounded_prod _ fun i => ((hk i).pow _).mono (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (hC n p hp i))

lemma traj_atN (n) : b.traj.atN n = b.menu n := rfl

def asStrict (b : Basket S .mod I) : Basket S .strict I where
  letter := b.letter
  allowed _ := Obj.allowed_strict _
  weight := b.weight
  pos := b.pos

/-- Pack a larger budget from k copies of a smaller budget, plus fixed overhead.
We first cut to the k-fold budget and then divide each multiplicity by k. -/
lemma split_budget (k : ℕ) (hk : 0 < k) (r : ℝ) :
    ∃ z : Obj S, z.Allowed m ∧ ∀ c : ℝ, 0 ≤ c →
      ∀ x ∈ b.menu (k * c + r), ∃ y ∈ b.menu c ^ k, x ∣ y * z := by
  choose C hC using fun i => exists_nat_gt (r / b.weight i)
  let D i := C i + k
  refine ⟨_, b.pack_allowed D, ?_⟩
  rintro c hc x ⟨p, hp, rfl⟩
  let u i := p i - C i
  have hu : b.cost u ≤ k * c := by
    by_cases h : ∀ i, p i ≤ C i
    · rw [show u = 0 from funext (fun i => Nat.sub_eq_zero_of_le (h i)), b.cost_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hc
    obtain ⟨i, hi⟩ := not_forall.mp h
    let w j := p j - u j
    have hw : r ≤ b.cost w := by
      refine le_trans ?_ (b.le_cost w i)
      rw [show w i = C i by dsimp [w, u]; omega]
      exact ((div_lt_iff₀ (b.pos i)).mp (hC i)).le
    apply le_of_add_le_add_right (a := r)
    have eq : u + w=p := by
      funext j
      exact Nat.add_sub_of_le (Nat.sub_le _ _)
    refine (add_le_add_right hw _).trans ?_
    rwa [← b.cost_add, eq]
  let q i := u i / k
  have hq : b.cost q ≤ c := by
    rw [← mul_le_mul_iff_right₀ (Nat.cast_pos (α := ℝ) |>.mpr hk)]
    refine le_trans ?_ hu
    rw [mul_comm, ← b.cost_scale]
    exact b.cost_mono (fun i => Nat.div_mul_le_self _ _)
  have hmem : b.pack q ∈ b.menu c := ⟨q, hq, rfl⟩
  refine ⟨_, Set.pow_mem_pow hmem, ?_⟩
  rw [← b.pack_scale, ← b.pack_add]
  refine b.pack_dvd (fun i => ?_)
  change p i ≤ u i / k * k + (C i + k)
  have := Nat.div_add_mod (u i) k
  have := Nat.mod_lt (u i) hk
  have he : u i = p i - C i := rfl
  rw [mul_comm]
  omega

variable [Fintype S] [Nonempty S]

lemma tx_split (x y : Traj S m) (k : ℕ) (hk : 0 < k) (r : ℝ)
    (h : ∀ n, ∃ c : ℝ, 0 ≤ c ∧ x.atN n ⊆ b.menu (k * c + r) ∧ b.menu c ^ k ⊆ y.atN n) :
    Tx x y := by
  obtain ⟨z, hz, hs⟩ := b.split_budget k hk r
  have g : Tx x (y * Traj.konst z hz) := by
    refine Tx.of_dvd (Eventually.of_forall (fun n a ha => ?_))
    obtain ⟨c, hc, hx, hy⟩ := h n
    obtain ⟨w, hw, d⟩ := hs c hc a (hx ha)
    exact ⟨w * z, Set.mul_mem_mul (hy hw) (Set.mem_singleton _), d⟩
  simpa using g.trans (tx_compatible.mul_left y (Tx.konst z hz))

theorem stable : Stable b.traj where
  entry {k} hk := by
    refine b.tx_split _ _ k hk k (fun n => ?_)
    rw [Traj.sample_atN, Traj.pow_atN, traj_atN, traj_atN]
    refine ⟨_, Nat.cast_nonneg (n / k), b.menu_mono ?_, Set.Subset.rfl⟩
    norm_cast
    have := Nat.div_add_mod n k
    have := Nat.mod_lt n hk
    omega
  exit {k} hk := by
    refine Tx.of_le (Traj.le_iff.mpr (fun n => ?_))
    rw [Traj.sample_atN, Traj.pow_atN, traj_atN, traj_atN]
    refine (b.menu_pow _ k).trans (b.menu_mono ?_)
    exact_mod_cast Nat.mul_div_le n k

variable {v : Traj S m → ℝ}

/-- Individual letter prices are controlled by basket price.
Taking powered rays and splitting from a powered basket avoids rounding losses. -/
lemma price_letter_le (hv : IsPrice Tx v) (i) :
    v (ray m (b.letter i)) ≤ b.weight i * v b.traj := by
  refine le_of_amortized (v b.traj) (fun l hl => ?_)
  let k := ⌈l * b.weight i⌉₊
  have hpos : 0 < l * b.weight i := mul_pos (Nat.cast_pos.mpr hl) (b.pos i)
  have hk : 0 < k := Nat.ceil_pos.mpr hpos
  have g : Tx (ray m (b.letter i) ^ l) (b.traj ^ k) := by
    refine b.tx_split _ _ k hk 0 (fun n => ?_)
    rw [Traj.pow_atN b.traj, traj_atN]
    refine ⟨n, Nat.cast_nonneg _, ?_, Set.Subset.rfl⟩
    rw [add_zero, ← ray_pow (b.allowed i), ray_atN ((b.allowed i).pow l),
      ← pow_mul, Set.singleton_subset_iff]
    refine b.pow_mem i _ ?_
    rw [Nat.cast_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg n)
  rw [← hv.pow]
  refine (hv.mono g).trans ?_
  rw [hv.pow]
  refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hpos.le).le
    (hv.nonneg tx_compatible _)).trans ?_
  rw [add_mul, mul_assoc, one_mul]

omit [Fintype S] [Nonempty S] in
lemma price_pack_le (hv : IsPrice Tx v) {L : ℝ}
    (h : ∀ i, v (ray m (b.letter i)) ≤ b.weight i * L) (p : I → ℕ) :
    v (ray m (b.pack p)) ≤ b.cost p * L := by
  rw [pack, ray_prod _ (fun i => (b.allowed i).pow (p i)), hv.prod, cost, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [ray_pow (b.allowed i), hv.pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)

omit [Fintype S] [Nonempty S] in
lemma rounded_pack (n : ℕ) (hn : 0 < n) (c : ℝ)
    {x} (hx : x ∈ b.menu (c * n)) :
    ∃ q, b.cost q ≤ c + b.cost 1 ∧ x ∣ b.pack q ^ n := by
  obtain ⟨p, hp, rfl⟩ := hx
  let u i := p i / n
  refine ⟨u + 1, ?_, ?_⟩
  · rw [cost_add]
    refine add_le_add_left ?_ _
    rw [← mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr hn), ← b.cost_scale]
    exact (b.cost_mono (fun i => Nat.div_mul_le_self (p i) n)).trans hp
  · rw [← b.pack_scale]
    refine b.pack_dvd (fun i => ?_)
    change p i ≤ (p i / n + 1) * n
    rw [add_mul, one_mul]
    exact (Nat.lt_div_mul_add hn).le

omit [Fintype S] [Nonempty S] in
/-- Basket price is at most a nonnegative bound on the price-to-weight ratio of
each letter.

We compare basket powers with a *finite* join of rays: at length n we round up to
multiplicities that are multiples of n; with k copies of the basket to start with,
the relative cost overhead can be made arbitrarily small. -/
lemma price_le (hv : IsPrice Tx v) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, v (ray m (b.letter i)) ≤ b.weight i * L) :
    v b.traj ≤ L := by
  refine le_of_amortized (b.cost 1 * L) (fun k _ => ?_)
  let s := (b.finite_cost (k + b.cost 1)).toFinset
  have hs {q} : q ∈ s ↔ b.cost q ≤ k + b.cost 1 := Set.Finite.mem_toFinset _
  have hne : s.Nonempty :=
    ⟨1, hs.mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
  let R q := ray m (b.pack q)
  have g : Tx (b.traj ^ k) (s.sup' hne R) := by
    apply Tx.of_dvd
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Traj.pow_atN, traj_atN]
    intro x hx
    obtain ⟨q, hq, hd⟩ := b.rounded_pack n hn _ (b.menu_pow _ k hx)
    refine ⟨_, Traj.le_iff.mp (Finset.le_sup' R (hs.mpr hq)) n ?_, hd⟩
    change _ ∈ (ray m (b.pack q)).atN n
    rw [ray_atN (b.pack_allowed q)]
    exact Set.mem_singleton _
  rw [← hv.pow, ← add_mul]
  refine (hv.mono g).trans ?_
  rw [Finset.apply_sup'_eq_sup'_comp hne v hv.sup]
  exact Finset.sup'_le _ _ fun q hq =>
    (b.price_pack_le hv h q).trans (mul_le_mul_of_nonneg_right (hs.mp hq) hL)

end Basket

theorem stable_ray [Fintype S] [Nonempty S] (ha : a.Allowed m) : Stable (ray m a) where
  entry {k} hk := by
    let z := Traj.konst (a ^ k) (ha.pow k)
    let y := Traj.sample hk (ray m a ^ k)
    have g : Tx (ray m a) (y * z) := by
      refine Tx.of_dvd (Eventually.of_forall (fun n => ?_))
      rw [ray_atN ha]
      rintro _ rfl
      change ∃ _ ∈ (ray m a ^ k).atN (n / k) * ({a ^ k} : Set (Obj S)), _
      rw [Traj.pow_atN, ray_atN ha, Set.singleton_pow, Set.singleton_mul_singleton,
        ← pow_mul, ← pow_add]
      exact ⟨_, Set.mem_singleton _, pow_dvd_pow _ (Nat.lt_div_mul_add hk).le⟩
    have h : Tx z 1 := Tx.konst _ _
    exact g.trans (by simpa only [mul_one] using tx_compatible.mul_left y h)
  exit {k} hk := by
    refine Tx.of_dvd (Eventually.of_forall (fun n => ?_))
    rw [Traj.sample_atN, Traj.pow_atN, ray_atN ha, ray_atN ha, Set.singleton_pow, ← pow_mul]
    rintro _ rfl
    exact ⟨_, Set.mem_singleton _, pow_dvd_pow _ (Nat.div_mul_le_self ..)⟩

end Tropical
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Tropical/Laws.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open WireGeometry Filter

variable {S S' X Y I : Type} {m : Mode}

/-- The price of a binary wire. -/
def distOf (v : Traj S m → ℝ) : Distance S := fun a b =>
  v (ray m (Raw.edge a b (Fin 2)).obj)

variable {v : Traj S m → ℝ}

lemma distOf_pull (f : S' → S) :
    distOf (fun x => v (Traj.map f x)) = (distOf v : Distance S).pull f := by
  funext a b
  dsimp only [distOf, Distance.pull]
  rw [map_ray (Raw.edge_allowed a b), ← Raw.map_obj, Raw.map_edge]

lemma bits_fin_two : bits (Fin 2) = 1 := by norm_num [bits_eq]

lemma bits_le_bits [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] :
    bits X ≤ bits Y ↔ Fintype.card X ≤ Fintype.card Y := by
  rw [bits_le_iff, rpow_bits, Nat.cast_le]

lemma Tx.edge_mono [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (a b : S) (h : bits X ≤ bits Y) :
    Tx (ray m (Raw.edge a b X).obj) (ray m (Raw.edge a b Y).obj) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (bits_le_bits.mp h)
  apply Tx.ray_res (Raw.edge_allowed _ _) (Raw.edge_allowed _ _)
  have hf : (Layout.wire a b X).Local (.wire a b Y) (fun p => (e p.1, e p.2)) :=
    fun _ _ _ h => ⟨fun g => congrArg e (h.1 g), fun g => congrArg e (h.2 g)⟩
  have eq : (fun p => wire Y ℂ (e p.1, e p.2)) = wire X ℂ :=
    funext fun _ => if_congr e.injective.eq_iff rfl rfl
  change (Layout.wire a b Y).Res (wire Y ℂ) (.wire a b X) (wire X ℂ)
  exact eq ▸ Layout.res_pull (wire Y ℂ) hf

lemma IsPrice.edge_compare (hv : IsPrice Tx v)
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (a b : S) (n k : ℕ) (h : n * bits X ≤ k * bits Y) :
    n * v (ray m (Raw.edge a b X).obj) ≤ k * v (ray m (Raw.edge a b Y).obj) := by
  simp only [← hv.pow, ← ray_pow (Raw.edge_allowed a b), Raw.edge_pow]
  exact hv.mono (.edge_mono _ _ (by simpa only [bits_fun, Nat.card_fin]))

variable [Fintype S] [Nonempty S]

lemma IsPrice.edge (hv : IsPrice Tx v) (a b : S) (X : Type) [Finite X] [Nonempty X] :
    v (ray m (Raw.edge a b X).obj) = distOf v a b * bits X := by
  unfold distOf
  rw [mul_comm]
  apply le_antisymm <;> apply le_of_amortized (v (ray m (Raw.edge a b (Fin 2)).obj)) <;>
    intro n hn
  · refine (hv.edge_compare a b n ⌈n * bits X⌉₊ (Y := Fin 2) ?_).trans ?_
    · rw [bits_fin_two, mul_one]
      exact Nat.le_ceil _
    rw [← mul_assoc, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))).le
      (hv.nonneg tx_compatible _)
  · rw [← mul_assoc]
    refine le_trans ?_ (add_le_add_left (hv.edge_compare a b ⌊n * bits X⌋₊ n
      (X := Fin 2) (by
        rw [bits_fin_two, mul_one]
        exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _)))) _)
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (hv.nonneg tx_compatible _)

lemma IsPrice.star_price (hv : IsPrice Tx v) (a : S) (X : Type) [Finite X] [Nonempty X] :
    v (ray m (Raw.star a X).obj) = (∑ b, distOf v a b) * bits X := by
  rw [Raw.star_obj, ray_prod _ (fun _ => Raw.edge_allowed _ _), hv.prod]
  simp only [hv.edge, Finset.sum_mul]

lemma card_small_of_rate (d n : ℕ) (hd : 0 < d) (hn : 2 * d ≤ n) (X : Type) [Fintype X]
    (h : (Fintype.card X : ℝ) ≤ (2:ℝ) ^ ((2 * d : ℝ)⁻¹ * n)) : Nat.card X ≤ 2 ^ (n / d) := by
  rw [Nat.card_eq_fintype_card, ← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast]
  refine h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [inv_mul_le_iff₀ (by positivity)]
  norm_cast
  rw [mul_assoc]
  have := Nat.div_add_mod n d
  have := Nat.mod_lt n hd
  omega

omit [Nonempty S] in
/-- Sum labels differing by permutations or more generally layout isomorphisms.
The representative index i need not satisfy P; P may even be empty. -/
lemma Realizes.sum_mux (a : S)
    [Finite X] (L : Layout S X) [Fintype I] [Nonempty I]
    (U : I → X → ℂ) (hU : ∀ i, U i ≠ 0)
    (P : I → Prop) [DecidablePred P] (i : I)
    (h : ∀ j, P j →
     (Raw.of L _ (hU i)).obj = (Raw.of L _ (hU j)).obj) :
    Realizes ((Raw.of L _ (hU i)).prod (Raw.star a I)) L 0
      (fun x => ∑ j, if P j then U j x else 0) := by
  classical
  let := Fintype.ofFinite X
  have hex (j) : ∃ e : X ≃ X, L.Local L e ∧ (P j → ∀ x, U i x = U j (e x)) := by
    by_cases hj : P j
    · obtain ⟨e, hl, he⟩ := Raw.obj_eq.mp (h _ hj)
      exact ⟨e, hl, fun _ => he⟩
    exact ⟨Equiv.refl _, L.local_id, fun g => (hj g).elim⟩
  choose e hl he using hex
  refine (mux a _ hl (fun j => if P j then 1 else 0) (by intro; split <;> simp)).congr ?_
  intro x
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : P j
  · rw [Finset.sum_eq_single ((e j).symm x)]
    · simpa only [Equiv.apply_symm_apply, hj, ite_true, mul_one, eq_self_iff_true] using
        he j hj ((e j).symm x)
    · intro b _ hb
      apply if_neg
      intro hb'
      exact hb ((e j).injective (hb'.trans ((e j).apply_symm_apply x).symm))
    · simp
  · simp [hj]

def summands [Finite X] (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0) :
    Basket S .strict I where
  letter i := (Raw.of L _ (hT i)).obj
  allowed _ := Obj.allowed_strict _
  weight _ := 1
  pos _ := one_pos

omit [Nonempty S] in
lemma Tx.ordinary_sum [Finite X] [Fintype I] [Nonempty I]
    (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0)
    (hs : ∑ i, T i ≠ 0) (a : S) :
    Tx (ray .strict (Raw.of L _ hs).obj)
      ((summands L T hT).traj * ray .strict (Raw.star a I).obj) := by
  classical
  intro p d hd
  refine ⟨0, ?_⟩
  have hpos : 0 < (2 * (d:ℝ))⁻¹ := by positivity
  filter_upwards [eventually_ge_atTop (2 * d), eventually_bits_types I hpos] with n hn hbits
  rw [zero_mul, ray_atN (Obj.allowed_strict _), ← Raw.power_obj]
  apply Play.singleton
  let r i := Raw.of L _ (hT i)
  let R (f : Fin n → I) := Raw.pi (fun j => r (f j))
  let U (f : Fin n → I) : (Fin n → X) → ℂ := (R f).val
  refine ⟨I → Fin (n + 1), inferInstance,
    (fun c x => ∑ f, if wordType f = c then U f x else 0),
    card_small_of_rate d n hd hn _ ((bits_le_iff _ _).mp hbits), fun c => ?_, ?_⟩

  · let f := Classical.epsilon (fun f => wordType f = c)
    refine ⟨(R f).prod (Raw.star a (Fin n → I)), ?_, Realizes.sum_mux a (L.pow n) U
      (fun g => (R g).ne_zero) (fun g => wordType g = c) f ?_⟩
    · rw [Raw.prod_obj, Traj.mul_atN, ray_atN (Obj.allowed_strict _), Raw.star_pow]
      refine Set.mul_mem_mul ?_ (Set.mem_singleton _)
      unfold R
      rw [Raw.pi_obj]
      apply (summands L T hT).menu_mono _ ((summands L T hT).word_mem Finset.univ f)
      simp [summands]
    · intro g hg
      have hf : wordType f = c := Classical.epsilon_spec (p := fun f => wordType f = c) ⟨g, hg⟩
      obtain ⟨e, he⟩ := perm_of_wordType_eq (hf.trans hg.symm)
      change (R f).obj = (R g).obj
      simp only [R, Raw.pi_obj]
      exact Fintype.prod_equiv e _ _ (fun j => by rw [he])
  · intro x
    change ∏ j, (∑ i, T i) (x j) = _
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_ite_eq]
    exact Fintype.prod_sum _

def charge (v : Traj S m → ℝ) : ℝ :=
  ∑ b, distOf v (Classical.arbitrary S) b

lemma IsPrice.charge_nonneg (hv : IsPrice Tx v) : 0 ≤ charge v :=
  Finset.sum_nonneg (fun _ _ => hv.nonneg tx_compatible _)

section Strict

variable {w : Traj S .strict → ℝ}

open Classical in
def valOf (w : Traj S .strict → ℝ) [Finite X] (L : Layout S X) (T : X → ℂ) : ℝ :=
  if h : T ≠ 0 then w (ray .strict (Raw.of L T h).obj) else 0

omit [Fintype S] [Nonempty S] in
lemma valOf_ne [Finite X] (L : Layout S X) {T : X → ℂ} (h : T ≠ 0) :
    valOf w L T = w (ray .strict (Raw.of L T h).obj) :=
  dif_pos h

omit [Fintype S] [Nonempty S] in
lemma valOf_raw (r : Raw S) :
    valOf w r.lay r.val = w (ray .strict r.obj) :=
  valOf_ne _ r.ne_zero

lemma IsPrice.sum_nonzero [Finite X] [Fintype I] [Nonempty I] (hw : IsPrice Tx w)
    (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0)
    (hs : ∑ i, T i ≠ 0) {p : ℝ}
    (h : ∀ i, valOf w L (T i) ≤ p) :
    valOf w L (∑ i, T i) ≤ p + charge w * bits I := by
  simp only [valOf_ne _ (hT _)] at h
  rw [valOf_ne _ hs]
  refine (hw.mono (.ordinary_sum L T hT hs (Classical.arbitrary _))).trans ?_
  rw [hw.mul, hw.star_price]

  refine add_le_add ((summands L T hT).price_le hw ?_ ?_) le_rfl
  · exact (hw.nonneg tx_compatible _).trans (h (Classical.arbitrary I))
  · intro i
    change _ ≤ 1 * p
    rw [one_mul]
    exact h i

lemma IsPrice.sum_val [Finite X] [Fintype I] (hw : IsPrice Tx w)
    (L : Layout S X) (T : I → X → ℂ) (hs : ∑ i, T i ≠ 0) {p e : ℝ}
    (hc : (Fintype.card I : ℝ) ≤ (2:ℝ) ^ e)
    (h : ∀ i, T i ≠ 0 → valOf w L (T i) ≤ p) :
    valOf w L (∑ i, T i) ≤ p + charge w * e := by
  classical
  let J := {i // T i ≠ 0}
  have eq : ∑ i : J, T i = ∑ i, T i :=
    Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
      (fun i hi => not_not.mp (fun g => hi ⟨⟨i, g⟩, rfl⟩)) (fun _ => rfl)
  rw [← eq] at hs ⊢
  have : Nonempty J := not_isEmpty_iff.mp (fun _ => hs (Fintype.sum_empty _))
  refine (hw.sum_nonzero L _ (fun i => i.property) hs
    (fun i => h i i.property)).trans (add_le_add_right ?_ _)
  refine mul_le_mul_of_nonneg_left ((bits_le_iff _ _).mpr ?_) hw.charge_nonneg
  exact (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hc

omit [Fintype S] [Nonempty S] in
lemma IsPrice.val_res [Finite X] [Finite Y]
    {L : Layout S X} {T} {M : Layout S Y} {U}
    (hw : IsPrice Tx w) (hU : U ≠ 0) (h : L.Res T M U) :
    valOf w M U ≤ valOf w L T := by
  have hT : T ≠ 0 := by
    rintro rfl
    obtain ⟨F, _, he⟩ := h
    exact hU (funext (fun y => by simp [he]))
  rw [valOf_ne _ hU, valOf_ne _ hT]
  exact hw.mono (.ray_res (Obj.allowed_strict _) (Obj.allowed_strict _) h)

omit [Fintype S] [Nonempty S] in
lemma IsPrice.val_pow [Finite X] (hw : IsPrice Tx w)
    (L : Layout S X) {T : X → ℂ} (hT : T ≠ 0) (n : ℕ) :
    valOf w (L.pow n) (tpow T n) = n * valOf w L T :=
  (valOf_raw ((Raw.of L T hT).power n)).trans (by
    rw [Raw.power_obj, ray_pow (Obj.allowed_strict _), hw.pow, valOf_ne _ hT])

def logPrice (hw : IsPrice Tx w) : LogPrice S where
  val := valOf w
  d := distOf w
  penalty := charge w
  penalty_nonneg := hw.charge_nonneg
  restriction := hw.val_res
  prod L M _ _ hT hU :=
    (valOf_raw ((Raw.of L _ hT).prod (Raw.of M _ hU))).trans (by
      rw [Raw.prod_obj, ray_mul (Obj.allowed_strict _) (Obj.allowed_strict _), hw.mul,
        valOf_ne _ hT, valOf_ne _ hU])
  pow := hw.val_pow
  wire a b X _ _ := (valOf_raw (Raw.edge a b X)).trans (hw.edge a b X)
  add L T U hT hU h := by
    let V (i : Bool) := if i then T else U
    have hv : ∀ i, V i ≠ 0 := by
      rintro (_|_)
      · exact hU
      · exact hT
    have he : ∑ i, V i = T + U := by simp [V]
    rw [← he] at h ⊢
    rw [← mul_one (charge _), ← bits_bool]
    apply hw.sum_nonzero L V hv h
    rintro (_|_)
    · exact le_max_right _ _
    · exact le_max_left _ _

end Strict

lemma IsPrice.wireLaws [PriceGeometry] (hv : IsPrice Tx v) : WireLaws (distOf v) := by
  cases m with
  | strict => exact PriceGeometry.laws (logPrice hv)
  | mod =>
    obtain ⟨w, hw, he⟩ := hv.extend_strict
    have eq : distOf v = distOf w := by
      funext a b
      dsimp only [distOf]
      rw [← he, lift_ray (Raw.edge_allowed a b)]
    rw [eq]
    exact PriceGeometry.laws (logPrice hw)

lemma closed_distOf (P : (Traj S m → ℝ) → Prop) (hP : IsClosed {v|P v}) :
    IsClosed {d | ∃ v, IsPrice Tx v ∧ P v ∧ distOf v = d} := by
  refine isClosed_of_closure_subset fun d hd => ?_
  let a := Classical.arbitrary S
  let g (d : Distance S) := ∑ b, d a b
  let R := g d + 1
  have ho : IsOpen {d' | g d' < R} :=
    isOpen_lt (continuous_finsetSum _ fun b _ => (continuous_apply b).comp
      (continuous_apply a)) continuous_const
  let K := {v | IsPrice Tx v ∧ v (ray m (Raw.star a (Fin 2)).obj) ≤ R} ∩ {v | P v}
  have hk : IsCompact K := (tx_compatible.isCompact_price (star_unit a) R).inter_right hP
  have hc : IsClosed (distOf '' K) := (hk.image (continuous_pi fun _ =>
    continuous_pi fun _ => continuous_apply _)).isClosed
  have hi : d ∈ distOf '' K := by
    refine closure_minimal ?_ hc (ho.inter_closure ⟨lt_add_one (g d), hd⟩)
    rintro _ ⟨h, v, hv, hp, rfl⟩
    refine ⟨v, ⟨⟨hv, ?_⟩, hp⟩, rfl⟩
    rw [hv.star_price, bits_fin_two, mul_one]
    exact le_of_lt h
  obtain ⟨v, ⟨⟨hv, _⟩, hp⟩, eq⟩ := hi
  exact ⟨v, hv, hp, eq⟩

section Geometry

variable [PriceGeometry]

lemma IsPrice.insert (hv : IsPrice Tx v) (a b : S) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map some x) = v x) ∧
      (distOf w).pull some = distOf v ∧ Between (distOf w) (some a) (some b) none t := by
  obtain ⟨w, hw, he, h⟩ := hv.site_extend some (fun x => x.getD a) (fun x => x.getD b)
    rfl rfl ht
  have eq : (distOf w).pull some = distOf v := by rw [← distOf_pull, funext he]
  refine ⟨w, hw, he, eq, ?_⟩
  have hd (x y) : distOf w x y ≤
      (1-t) * distOf v (x.getD a) (y.getD a) + t * distOf v (x.getD b) (y.getD b) := by
    apply (h _).trans
    rw [map_ray (Raw.edge_allowed x y), ← Raw.map_obj, Raw.map_edge,
      map_ray (Raw.edge_allowed x y), ← Raw.map_obj, Raw.map_edge]
    exact le_rfl
  have l := hd (some a) none
  have r := hd none (some b)
  simp only [Option.getD_some, Option.getD_none, hv.wireLaws.self, mul_zero,
    add_zero, zero_add] at l r
  have he' : distOf v a b = distOf w (some a) (some b) := congrFun (congrFun eq.symm a) b
  rw [he'] at l r
  have tri := hw.wireLaws.triangle (some a) none (some b)
  constructor <;> linarith only [l, r, tri]

def wireFamily (m : Mode) : Family where
  good {S} _ _ d := ∃ v : Traj S m → ℝ, IsPrice Tx v ∧ distOf v = d
  closed S _ _ := by
    simpa only [true_and] using closed_distOf
      (fun _ : Traj S m → ℝ => True) isClosed_univ
  pull := by
    rintro _ _ _ _ _ _ _ ⟨v, hv, rfl⟩ f
    exact ⟨_, hv.comap f, distOf_pull f⟩
  smul := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩ _ hs
    exact ⟨_, hv.scale hs.le, rfl⟩
  insert := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩ a b _ ht
    obtain ⟨w, hw, _, he, hb⟩ := hv.insert a b ht
    exact ⟨_, ⟨w, hw, rfl⟩, he, hb⟩
  laws := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩
    exact hv.wireLaws

def pin (v : Traj S m → ℝ) : Constraint (wireFamily m) S where
  holds f d := ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map f x) = v x) ∧ distOf w = d
  closed f := closed_distOf (fun w => ∀ x, w (Traj.map f x) = v x) (by
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun x => isClosed_eq (continuous_apply _) continuous_const))
  good := by
    rintro _ _ _ _ _ ⟨w, hw, _, rfl⟩
    exact ⟨w, hw, rfl⟩
  pull := by
    rintro _ _ _ _ _ _ _ f _ ⟨w, hw, he, rfl⟩
    exact ⟨_, hw.comap f, (fun x => by rw [Traj.map_map, he]), distOf_pull f⟩
  insert := by
    rintro _ _ _ _ _ ⟨w, hw, he, rfl⟩ a b _ ht
    obtain ⟨w', hw', he', hr, hb⟩ := hw.insert a b ht
    exact ⟨_, ⟨w', hw', (fun x => by rw [← Traj.map_map, he', he]), rfl⟩, hr, hb⟩

variable [MetricResults]

lemma IsPrice.extend_plane (hv : IsPrice Tx v) [Fintype S'] [Nonempty S']
    (f : S → S') (hf : Function.Injective f) (p : S' → Plane)
    {s : ℝ} (hs : 0 ≤ s) (hd : ∀ a b, distOf v a b ≤ s * dist (p (f a)) (p (f b))) :
    ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map f x) = v x) ∧
      ∀ a b, distOf w a b ≤ s * dist (p a) (p b) := by
  have h : (pin v).holds id (distOf v) := ⟨v, hv, (fun x => by rw [Traj.map_id]), rfl⟩
  obtain ⟨_, ⟨w, hw, he, rfl⟩, _, hg⟩ := MetricResults.extend _ (pin v) h f hf p hs hd
  exact ⟨w, hw, he, hg⟩

end Geometry

abbrev Raw.wires (W : Wires S') : Raw S' :=
  .pi fun i => .edge (W.src i) (W.dst i) (W.alphabet i)

lemma Raw.wires_allowed (W : Wires S') : (Raw.wires W).obj.Allowed m := by
  rw [Raw.wires, Raw.pi_obj]
  exact Obj.allowed_prod _ (fun _ => Raw.edge_allowed _ _)

lemma IsPrice.wires_map (hv : IsPrice Tx v) (W : Wires S') (f : S' → S) :
    v (ray m ((Raw.wires W).map f).obj) =
      ∑ i, distOf v (f (W.src i)) (f (W.dst i)) * bits (W.alphabet i) := by
  rw [Raw.map_obj, Raw.wires, Raw.pi_obj, map_prod]
  simp only [← Raw.map_obj, Raw.map_edge]
  rw [ray_prod _ (fun _ => Raw.edge_allowed _ _), hv.prod]
  simp only [hv.edge]

/-- A set of all the endpoints. -/
def endpoints (W : Wires S') : Set S' :=
  Set.range W.src ∪ Set.range W.dst

lemma endpoints_finite (W : Wires S') : (endpoints W).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

lemma src_mem (W : Wires S') (i) : W.src i ∈ endpoints W := .inl ⟨_, rfl⟩

lemma dst_mem (W : Wires S') (i) : W.dst i ∈ endpoints W := .inr ⟨_, rfl⟩

/-- Model a finite subset of sites by a finite type, with a retraction onto it. -/
lemma finite_sites (A : Set Plane) (h : A.Finite) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (q : J → Plane) (r : Plane → J),
      Function.Injective q ∧ ∀ x ∈ A, q (r x) = x := by
  let D := insert (0 : Plane) A
  let q : D → Plane := Subtype.val
  have : Nonempty D := ⟨⟨_, Set.mem_insert _ _⟩⟩
  obtain ⟨r, hr⟩ := (Subtype.val_injective (p := (· ∈ D))).hasLeftInverse
  exact ⟨D, (h.insert 0).fintype, inferInstance, q, r, Subtype.val_injective,
    fun x hx => congrArg q (hr ⟨x, Set.mem_insert_of_mem _ hx⟩)⟩

variable [PriceGeometry] [MetricResults] {w : Traj S .strict → ℝ} {p : S → Plane}

variable {s : ℝ} (hw : IsPrice Tx w) (hp : Function.Injective p) (hs : 0 ≤ s)
  (hd : ∀ a b, distOf w a b ≤ s * dist (p a) (p b))

include hw hp hs hd

variable [Finite X] {L : Layout S X} {T : X → ℂ} {c : ℝ}

/-- One wire network, possibly using sites outside the terminals.
Extend the price to all sites used, keeping the Lipschitz bound. -/
lemma IsPrice.val_supply (hT : T ≠ 0) (h : Supply (L.map p) T c) :
    valOf w L T ≤ s * c := by
  obtain ⟨W, hcost, hres⟩ := h
  obtain ⟨J, _, _, q, r, _, hr⟩ := finite_sites _ ((endpoints_finite W).union (Set.finite_range p))
  let f := r ∘ p
  have hf (x) : q (f x) = p x := hr _ (.inr ⟨_, rfl⟩)
  have hi : Function.Injective f :=
    fun _ _ g => hp (by rw [← hf, ← hf, g])
  obtain ⟨u, hu, he, hg⟩ := hw.extend_plane f hi q hs (by simp_rw [hf]; exact hd)
  have hx : Tx (ray .strict ((Raw.of L _ hT).map f).obj)
      (ray .strict ((Raw.wires W).map r).obj) := by
    apply Tx.ray_res (Obj.allowed_strict _) (Obj.allowed_strict _)
    have hk := hres.map r
    rw [← Layout.map_comp] at hk
    exact hk
  rw [valOf_ne _ hT, ← he, map_ray (Obj.allowed_strict _), ← Raw.map_obj]
  refine (hu.mono hx).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hcost hs))
  rw [hu.wires_map, Wires.cost, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((hg _ _).trans ?_) (bits_nonneg _)
  rw [hr _ (.inl (src_mem W i)), hr _ (.inl (dst_mem W i))]

theorem IsPrice.val_tp (hT : T ≠ 0) (h : TP (L.map p) T c) :
    valOf w L T ≤ s * c := by
  have step (ε : ℝ) (hε : 0 < ε) : valOf w L T ≤ s * (c+ε) + charge w * ε := by
    obtain ⟨n, ⟨I, _, U, hc, hU, he⟩, hn⟩ := ((h ε hε).and (eventually_gt_atTop 0)).exists
    have hne : ∑ i, U i ≠ 0 := he ▸ ((Raw.of L _ hT).power n).ne_zero
    rw [← mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr hn), mul_comm,
      ← hw.val_pow L hT, he, add_mul, mul_assoc, mul_assoc]
    refine hw.sum_val (L.pow n) U hne hc (fun i hi => hw.val_supply hp hs hd hi ?_)
    rw [Layout.pow, Layout.map_pi]
    exact hU i
  refine le_of_amortized (s + charge w) (fun k hk => ?_)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  refine (mul_le_mul_of_nonneg_left (step _ (inv_pos.mpr hk')) hk'.le).trans ?_
  exact le_of_eq (by field_simp; ring)

end Tropical
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Tropical/Block.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open WireGeometry Filter

variable {S : Type}

/-- A wire basket, at Euclidean budget P. -/
def budget {p : S → Plane} (hp : Function.Injective p) {P : ℝ} (hP : 0 < P) :
    Basket S .mod {x : S × S // x.1 ≠ x.2} where
  letter x := (Raw.edge x.val.1 x.val.2 (Fin 2)).obj
  allowed _ := Raw.edge_allowed _ _
  weight x := dist (p x.val.1) (p x.val.2) / P
  pos x := div_pos (dist_pos.mpr (hp.ne x.property)) hP

open Classical

section Budget

variable {p : S → Plane} (hp : Function.Injective p) {P : ℝ} (hP : 0 < P)

variable [Fintype S]

lemma budget_price {v} (hv : IsPrice Tx v)
    (hd : ∀ a b, distOf v a b = dist (p a) (p b)) :
    v (budget hp hP).traj ≤ P := by
  refine (budget hp hP).price_le hv hP.le ?_
  rintro ⟨⟨a, b⟩, _⟩
  change distOf v a b ≤ dist (p a) (p b) / P * P
  rw [div_mul_cancel₀ _ hP.ne', hd]

variable [Nonempty S] [PriceGeometry]

lemma dist_le_budget {w : Traj S .strict → ℝ} (hw : IsPrice Tx w) (a b : S) :
    distOf w a b ≤
      w (budget hp hP).asStrict.traj / P * dist (p a) (p b) := by
  by_cases e : a = b
  · subst b
    rw [hw.wireLaws.self, dist_self, mul_zero]
  rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
  exact (budget hp hP).asStrict.price_letter_le hw ⟨⟨a, b⟩, e⟩

variable [MetricResults]

lemma budget_tx {I : Type} [Fintype I] (b : Basket S .strict I)
    (h : ∀ i, ∃ (r : Raw S) (c : ℝ), r.obj = b.letter i ∧
      TP (r.lay.map p) r.val c ∧ c / P ≤ b.weight i) :
    Tx b.traj (budget hp hP).asStrict.traj := by
  apply b.stable.compare (Basket.stable _)
  intro w hw
  refine b.price_le hw (hw.nonneg tx_compatible _) (fun i => ?_)
  obtain ⟨r, c, he, ht, hc⟩ := h i
  rw [← he, ← valOf_raw (w := w)]
  refine (hw.val_tp hp (div_nonneg (hw.nonneg tx_compatible _) hP.le)
    (dist_le_budget hp hP hw) r.ne_zero ht).trans ?_
  rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hc (hw.nonneg tx_compatible _)

include hp in
lemma nonneg_of_tp {r : Raw S} {c : ℝ} (h : TP (r.lay.map p) r.val c) : 0 ≤ c := by
  have g := isPrice_zero.val_tp hp zero_le_one (fun _ _ => by
    rw [one_mul]; exact dist_nonneg) r.ne_zero h
  rw [one_mul, valOf_raw] at g
  exact g

end Budget

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

-- Tensor/Flat/Complete.lean
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open WireGeometry Tropical Filter Topology
open scoped Classical

variable {S : Type} [Fintype S] [Nonempty S]

section Budget

variable {f : S → Plane} (hf : Function.Injective f) {p : ℝ} (hp : 0 < p)

omit [Nonempty S] in
/-- Any resource made available from a word of the wire-budget
basket admits an exact wire supply. -/
lemma avail {X : Type} {L : Layout S X} {T : X → ℂ} {k n : ℕ}
    (h : Avail ((budget hf hp).asStrict.traj.atN n) L k T) :
    Supply (L.map f) T (p * n) := by
  obtain ⟨r, ⟨w, hc, e⟩, hr⟩ := h
  let I := {x : S × S // x.1 ≠ x.2}
  let v (i : I) := Raw.edge i.val.1 i.val.2 (Fin 2)
  let d (i : I) := dist (f i.val.1) (f i.val.2)
  let s (i : I) := (v i).power (w i)
  have eq : r.obj = (Raw.pi s).obj := by
    rw [← e, Raw.pi_obj]
    simp only [s, Raw.power_obj]
    rfl
  have hv (i) : Supply ((v i).lay.map f) (v i).val (d i) := by
    change Supply ((Layout.wire _ _ (Fin 2)).map f) (wire _ _) _
    simpa [Layout.wire, bits_fin_two, d] using supply_wire (f i.val.1) (f i.val.2) (Fin 2)
  have hs (i) : Supply ((s i).lay.map f) (s i).val (w i * d i) := by
    change Supply ((Layout.pi _).map f) _ _
    rw [Layout.map_pi]
    exact (hv i).tpow _

  have hw : Supply ((Raw.pi s).lay.map f) (Raw.pi s).val (p * n) := by
    change Supply ((Layout.pi _).map f) _ _
    rw [Layout.map_pi]
    refine (supply_tpi hs).mono ?_
    change ∑ i, w i * (d i / p) ≤ ↑n at hc
    simp only [← mul_div_assoc, ← Finset.sum_div, div_le_iff₀ hp] at hc
    rwa [mul_comm p]
  obtain ⟨F, hF, _, he⟩ := (hr.source eq).map f
  exact hw.res ⟨F, hF, he⟩

omit [Nonempty S] in
lemma tp_budget (r : Raw S)
    (h : Tx (ray .strict r.obj) (budget hf hp).asStrict.traj) :
    TP (r.lay.map f) r.val p := by
  intro ε he
  obtain ⟨d, hd⟩ := exists_nat_gt (1/ε)
  have hd0 : 0 < (d:ℝ) := lt_trans (by positivity) hd
  obtain ⟨k, hk⟩ := h 0 d (by exact_mod_cast hd0)
  filter_upwards [hk] with n hn
  obtain ⟨I, _, G, hI, hG, hg⟩ := hn (r.power n) (by
    rw [ray_atN (Obj.allowed_strict _), Raw.power_obj]
    exact Set.mem_singleton _)
  refine ⟨I, inferInstance, G, ?_, fun i => ?_, funext (fun x => ?_)⟩
  · have hle : (↑(n / d):ℝ) ≤ ε*n := by
      rw [← mul_le_mul_iff_left₀ hd0]
      refine le_trans (b := (n:ℝ)) ?_ ?_
      · exact_mod_cast Nat.div_mul_le_self n d
      · linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hd).le (Nat.cast_nonneg n)]

    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle)
    rw [Real.rpow_natCast, ← Nat.card_eq_fintype_card]
    exact_mod_cast hI
  · have e := Layout.map_pi (fun _ : Fin n => r.lay) f
    rw [Layout.pow, ← e]
    exact (avail hf hp (hG i)).mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  · rw [Finset.sum_apply]
    exact hg x

include hf in
lemma separate [PriceGeometry] (r : Raw S) (h : ¬ TP (r.lay.map f) r.val p) :
    ∃ v : Traj S .strict → ℝ, IsPrice Tx v ∧ p ≤ v (ray .strict r.obj) ∧
      ∀ a b, distOf v a b ≤ dist (f a) (f b) := by
  rcases le_or_gt p 0 with hp|hp
  · exact ⟨_, isPrice_zero, hp, fun _ _ => dist_nonneg⟩
  let x := ray .strict r.obj
  let y := (budget hf hp).asStrict.traj
  obtain ⟨v, hv, g⟩ : ∃ v, IsPrice Tx v ∧ v y < v x := by
    by_contra! g
    exact h (tp_budget hf hp r
      ((stable_ray (Obj.allowed_strict _)).compare (Basket.stable _) g))
  have hx := (hv.nonneg tx_compatible _).trans_lt g
  have hs : 0 ≤ p / v x := by positivity
  refine ⟨_, hv.scale hs, (div_mul_cancel₀ _ hx.ne').symm.le, fun a b => ?_⟩

  refine (dist_le_budget hf hp (hv.scale hs) a b).trans
    (mul_le_of_le_one_left dist_nonneg ((div_le_one hp).mpr ?_))
  exact (mul_le_mul_of_nonneg_left g.le hs).trans_eq (div_mul_cancel₀ _ hx.ne')

end Budget

section Lift

variable (f : Plane → S) {v : Traj S .strict → ℝ}

def rho (v : Traj S .strict → ℝ) {X : Type} (L : Layout Plane X) (T : X → ℂ) : ℝ :=
  if _ : Finite X then
    if T = 0 then 0 else 2 ^ valOf v (L.map f) T
  else 0

omit [Fintype S] [Nonempty S] in
lemma rho_nn {X : Type} (L : Layout Plane X) (T : X → ℂ) : 0 ≤ rho f v L T := by
  unfold rho
  split
  · split <;> positivity
  · exact le_rfl

omit [Fintype S] [Nonempty S] in
lemma rho_zero {X : Type} (L : Layout Plane X) : rho f v L 0 = 0 := by simp [rho]

omit [Fintype S] [Nonempty S] in
lemma rho_ne {X : Type} [Finite X] (L : Layout Plane X) {T : X → ℂ} (h : T ≠ 0) :
    rho f v L T = 2 ^ valOf v (L.map f) T := by
  rw [rho, dif_pos (inferInstance : Finite X), if_neg h]

def fromPrice (hv : IsPrice Tx v) : Profile where
  ρ := rho f v
  nonneg := rho_nn f
  zero := rho_zero f
  mono := by
    intro X Y _ _ _ _ L M T U h
    by_cases hu : U = 0
    · rw [hu, rho_zero]
      exact rho_nn ..
    have ht : T ≠ 0 := by
      rintro rfl
      obtain ⟨_, _, e⟩ := h
      exact hu (funext (fun y => by simp [e]))
    rw [rho_ne _ _ hu, rho_ne _ _ ht]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hv.val_res hu (h.map f))
  prod := by
    intro I _ X _ _ L T
    by_cases h : ∃ i, T i = 0
    · obtain ⟨i, hi⟩ := h
      have he : tpi T = 0 := funext (fun _ =>
        Finset.prod_eq_zero (Finset.mem_univ i) (congrFun hi _))
      rw [he, rho_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, rho_zero])).symm
    push Not at h
    let r (i) := Raw.of ((L i).map f) (T i) (h i)
    have hn : tpi T ≠ 0 := (Raw.pi r).ne_zero
    simp only [rho_ne _ _ hn, Layout.map_pi, rho_ne _ _ (h _),
      ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    change valOf v (Raw.pi r).lay (Raw.pi r).val = ∑ i, valOf v (r i).lay (r i).val
    rw [valOf_raw (Raw.pi r)]
    simp only [valOf_raw, Raw.pi_obj, ray_prod _ (fun _ => Obj.allowed_strict _), hv.prod]
  weak := by
    intro _
    refine ⟨_, hv.charge_nonneg, ?_⟩
    intro X _ _ L _ I _ _ T
    by_cases hs : ∑ i, T i = 0
    · refine ⟨Classical.arbitrary I, ?_⟩
      rw [hs, rho_zero]
      exact mul_nonneg (rho_nn ..) (by positivity)
    let J := Finset.univ.filter (fun i => T i ≠ 0)
    have mem (i) : i ∈ J ↔ T i ≠ 0 := by simp [J]
    have jne : J.Nonempty := by
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
      exact ⟨i, (mem i).mpr hi⟩
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image J (fun i => valOf v (L.map f) (T i)) jne
    refine ⟨i, ?_⟩
    rw [rho_ne _ _ hs, rho_ne _ _ ((mem i).mp hi), ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (hv.sum_val _ T hs (card_le_rpow_bits _) (fun j hj => hmax j ((mem j).mpr hj)))

end Lift

variable [PriceGeometry] [MetricResults]

lemma local_profile {X : Type} [Finite X] {L : Layout Plane X} {T : X → ℂ}
    {p : ℝ} (h : ¬ TP L T p) (s : Finset Plane) :
    ∃ v : Profile, 2 ^ p ≤ v.ρ L T ∧
      ∀ {Y : Type} [Finite Y] {M : Layout Plane Y} {U : Y → ℂ} {q : ℝ},
        M.supp ⊆ s → TP M U q → v.ρ M U ≤ 2 ^ q := by
  obtain ⟨J, _, _, f, g, hf, e⟩ := finite_sites _ (L.finite_supp.union s.finite_toSet)
  have he {Y : Type} (M : Layout Plane Y) (hM : M.supp ⊆ L.supp ∪ (s : Set Plane)) :
      (M.map g).map f = M := by
    rw [← Layout.map_comp]
    exact (M.map_congr (g := id) (fun x hx => e x (hM hx))).trans M.map_id
  have ht : T ≠ 0 := by rintro rfl; exact h (TP.zero _ _)
  let r := Raw.of (L.map g) T ht
  obtain ⟨w, hw, hp, hd⟩ := separate hf r (p := p)
    (show ¬ TP ((L.map g).map f) T p by rwa [he L Set.subset_union_left])
  refine ⟨fromPrice g hw, ?_, ?_⟩
  · change _ ≤ rho _ _ _ _
    rw [rho_ne _ _ ht]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    exact hp.trans_eq (valOf_raw r).symm
  intro Y _ M U q hM hU
  change rho _ _ _ _ ≤ _

  by_cases hu : U = 0
  · rw [hu, rho_zero]
    positivity
  rw [rho_ne _ _ hu]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [← one_mul q]
  refine hw.val_tp hf zero_le_one (by simpa) hu ?_
  rwa [he M (hM.trans Set.subset_union_right)]

theorem assemblyStepComplete : TPComplete where
  of_profiles := by
    intro X _ _ L T p h
    refine TP.of_forall_lt fun q hq => ?_
    by_contra hn
    choose w h1 h2 using local_profile hn
    obtain ⟨v, hv, lim⟩ := Profile.compact (Ultrafilter.of atTop) w (by
      intro Y _ _ M U c hU
      apply Ultrafilter.of_le
      filter_upwards [eventually_ge_atTop M.finite_supp.toFinset] with s hs
      exact h2 s (fun x hx => hs (by simpa)) hU)
    exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hq).not_ge
      ((ge_of_tendsto (lim L T) (.of_forall h1)).trans (h v hv))

end OAI.NumberTheory.Transcendence.Tensor.Flat
end

-- Shared/GaussianAbsolute.lean
section

namespace OAI.NumberTheory.Transcendence

open MeasureTheory ProbabilityTheory Real Set

section

/-- The Gaussian normalization used for the mean width gives a segment of length two
when its endpoints are the two unit vectors on the real line. -/
theorem normalized_integral_abs_gaussianReal :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have hpos : (∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have hfull : (∫ x : ℝ, |x| * exp (-(1 / 2) * x ^ 2)) = 2 := by
    have h := integral_comp_abs (f := fun x : ℝ ↦ x * exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * exp (-(1 / 2) * |x| ^ 2)) =
      2 * ∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2) at h
    simpa only [sq_abs, hpos, mul_one] using h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert hfull using 1
  congr 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  congr 2
  ring

end

end OAI.NumberTheory.Transcendence
end

-- Tensor/Flat/Mask.lean
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter
open scoped Classical

namespace Cap

lemma tp_zero_sum {X G : Type} [AddCommGroup G] [Fintype G]
    {L : Layout Plane X} {a b c : Plane} {f g h : X → G}
    (ha : L.At a f) (hb : L.At b g) (hc : L.At c h) :
    TP L (fun x => if f x + g x + h x = 0 then 1 else 0) (perim3 a b c * bits G) := by
  let M := Layout.triple a b c G
  have sub : M.supp ⊆ ({a, b, c} : Set Plane) :=
    (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_prod _ _).trans (Set.union_subset
        ((Layout.supp_atom _ _).trans (by simp))
        ((Layout.supp_atom _ _).trans (by simp)))))
  let t (ψ : AddChar G ℂ) (x : G × G × G) := ψ (x.1 + x.2.1 + x.2.2)
  have ht (ψ) : TP M (t ψ) 0 := by
    have h₁ : M.At a (fun x => ψ x.1) := fun _ _ r => congrArg ψ (r.1 rfl)
    have h₂ : M.At b (fun x => ψ x.2.1) := fun _ _ r => congrArg ψ (r.2.1 rfl)
    have h₃ : M.At c (fun x => ψ x.2.2) := fun _ _ r => congrArg ψ (r.2.2 rfl)
    exact (((h₁.pure.mul h₂.pure).mul h₃.pure).congr (fun x => by
      simp only [t, AddChar.map_add_eq_mul])).tp

  have wt := (TP.sum ((Tensor.width_triangle a b c).subset sub) ht).smul (Fintype.card G : ℂ)⁻¹
  rw [zero_add, show bits (AddChar G ℂ) = bits G by rw [bits_eq, bits_eq, AddChar.card_eq]] at wt
  have hl : L.Local M (fun x => (f x, g x, h x)) :=
    ha.local_atom.prod (hb.local_atom.prod hc.local_atom)
  refine (wt.pull hl).congr (fun x => ?_)
  simp [t, AddChar.sum_apply_eq_ite]

/-- A Boolean mask priced at `p` when applied in any ambient format. -/
structure Mask (a b c : Plane) (I : Type) (p : ℝ) where
  test : I → I → I → I → I → Prop
  diag (h u v g) : test h u h v g ↔ g = h ∧ u = v
  tp {X : Type} {L : Layout Plane X} {h₁ u h₂ v g : X → I}
      (hh₁ : L.At a h₁) (hu : L.At a u)
      (hh₂ : L.At b h₂) (hv : L.At b v)
      (hg : L.At c g) :
    TP L (fun x => if test (h₁ x) (u x) (h₂ x) (v x) (g x) then 1 else 0) p

namespace Code

abbrev Vec (k m : ℕ) := Fin k → Fin m
abbrev Group' (k m : ℕ) :=
  (Fin k → ZMod (4 * m)) × ZMod (k * m ^ 2 + 1)

variable {k m : ℕ}

def entry (x : Vec k m) (i : Fin k) : ℤ := x i

lemma bounds (x : Vec k m) (i : Fin k) :
    0 ≤ entry x i ∧ entry x i < m := by
  unfold entry
  omega

def left (h u : Vec k m) : Group' k m :=
  (fun i => ↑(-entry h i - entry u i),
    ↑(∑ i, (-(entry h i) ^ 2 - 2 * entry h i * entry u i) : ℤ))

def right (h v : Vec k m) : Group' k m :=
  (fun i => ↑(entry v i), ↑(∑ i, 2 * entry h i * entry v i))

def top (g : Vec k m) : Group' k m :=
  (fun i => ↑(entry g i), ↑(∑ i, (entry g i) ^ 2))

lemma diag (h u v g : Vec k m) :
    left h u + right h v + top g = 0 ↔ g = h ∧ u = v := by
  unfold left right top
  rw [Prod.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    funext_iff, Pi.add_apply, Pi.zero_apply, ← Int.cast_add,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ← Finset.sum_add_distrib]

  constructor
  · rintro ⟨lin, quad⟩
    have e (i) : -entry h i - entry u i + entry v i + entry g i = 0 := by
      apply abs_eq_zero.mp
      refine Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) ?_ ((dvd_abs _ _).mpr (lin i))
      have := bounds h i
      have := bounds u i
      have := bounds v i
      have := bounds g i
      rw [abs_lt]
      omega
    have eq (i) : -(entry h i) ^ 2 - 2 * entry h i * entry u i +
        2 * entry h i * entry v i + (entry g i) ^ 2 = (entry g i - entry h i) ^ 2 := by
      linear_combination 2 * entry h i * e i
    simp only [eq] at quad
    have eq0 : ∑ i, (entry g i - entry h i) ^ 2 = 0 := by
      refine Int.eq_zero_of_dvd_of_nonneg_of_lt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ?_ quad
      have b (i) : (entry g i - entry h i) ^ 2 ≤ (m:ℤ) ^ 2 := by
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        have := bounds g i
        have := bounds h i
        rw [abs_le]
        omega
      refine (Finset.sum_le_sum (fun i _ => b i)).trans_lt ?_
      simp

    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at eq0
    constructor <;> intro i
    all_goals
      have hg := eq0 _ (Finset.mem_univ i)
      rw [sq_eq_zero_iff] at hg
      have hl := e i
      unfold entry at hg hl
      omega
  · rintro ⟨h1, h2⟩
    rw [funext h1, funext h2]
    ring_nf
    simp

lemma exists_mask (a b c : Plane) [NeZero m] {I : Type} (e : I ↪ Vec k m)
    {p : ℝ} (hp : perim3 a b c * bits (Group' k m) ≤ p) :
    Nonempty (Mask a b c I p) := by
  refine ⟨{ test := fun h u h' v g => left (e h) (e u) + right (e h') (e v) + top (e g) = 0
            diag := fun h u v g => by simp [diag]
            tp := ?_ }⟩
  intro X L h u h' v g hh hu hh' hv hg
  have hl : L.At a (fun x => left (e (h x)) (e (u x))) :=
    fun x y r => by dsimp; rw [hh x y r, hu x y r]
  have hr : L.At b (fun x => right (e (h' x)) (e (v x))) :=
    fun x y r => by dsimp; rw [hh' x y r, hv x y r]
  exact (tp_zero_sum hl hr (hg.then_apply (fun z => top (e z)))).mono hp

lemma bits_group [NeZero m] : bits (Group' k m) ≤
    Real.logb 2 (4 ^ k * (k + 1 : ℝ)) + ((k:ℝ) + 2) * Real.logb 2 m := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hmp : (0:ℝ) < m := by positivity
  rw [bits_eq, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ZMod.card,
    ← show ↑(k + 2 : ℕ) = (k : ℝ) + 2 by simp, ← Real.logb_pow]

  push_cast
  rw [← Real.logb_mul (by positivity) (by positivity)]
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  rw [pow_add, mul_pow]
  have h := one_le_pow₀ hm (n := 2)
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right h _) (by positivity)) ?_
  exact le_of_eq (by ring)

end Code

theorem eventually_mask (a b c : Plane) (I : Type) [Finite I] [Nonempty I]
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Nonempty (Mask a b c (Fin n → I) ((perim3 a b c * bits I + ε) * n)) := by
  let := Fintype.ofFinite I
  let d := Fintype.card I
  have hd : 0 < d := Fintype.card_pos
  let w := perim3 a b c
  have hw : 0 ≤ w := by unfold w perim3; positivity
  have hb := bits_nonneg I
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * w * bits I / ε)
  have hkp : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (lt_of_le_of_lt (by positivity) hk)
  let C := Real.logb 2 (4 ^ k * (k + 1 : ℝ))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2 * w * (C + (k + 2:ℝ) * bits I)/ε))] with n hn
  let m := d ^ (n / k + 1)
  have : NeZero m := ⟨(pow_pos hd _).ne'⟩
  obtain ⟨e⟩ : Nonempty ((Fin n → I) ↪ Code.Vec k m) := by
    apply Function.Embedding.nonempty_of_card_le
    unfold Code.Vec
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    unfold m
    rw [← pow_mul, add_mul, one_mul]
    exact Nat.pow_le_pow_right hd (Nat.lt_div_mul_add hkp).le

  apply Code.exists_mask a b c e
  refine (mul_le_mul_of_nonneg_left Code.bits_group hw).trans ?_
  have hm : Real.logb 2 m = (↑(n / k : ℕ) + 1) * bits I := by
    unfold m d
    rw [Nat.cast_pow, Real.logb_pow, bits_eq, Nat.cast_add, Nat.cast_one]
  rw [hm]
  change w * (C + _) ≤ (w * bits I + ε) * n
  have hn' : ↑(n / k : ℕ) * (k:ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n k
  linarith only [(div_le_iff₀ he).mp hn,
    mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hk).le (Nat.cast_nonneg (n / k)),
    mul_le_mul_of_nonneg_right hn' he.le,
    mul_le_mul_of_nonneg_right hn' (mul_nonneg hw hb)]

end Cap
end OAI.NumberTheory.Transcendence.Tensor.Flat
end

-- Tensor/Flat/Geometry.lean
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical

namespace Cap

abbrev μ := stdGaussian Plane

lemma integ (x : Plane) : Integrable (fun g => ⟪x, g⟫) μ :=
  IsGaussian.integrable_dual μ (InnerProductSpace.toDual ℝ _ x)

lemma marginal (x : Plane) :
    μ.map (fun g => ⟪x, g⟫) = gaussianReal 0 (‖x‖^2).toNNReal := by
  simpa only [LinearIsometryEquiv.norm_map, variance_dual_stdGaussian, integral_strongDual_stdGaussian] using!
    (IsGaussian.map_eq_gaussianReal (μ := stdGaussian Plane)
      (InnerProductSpace.toDual ℝ _ x))

lemma abs_projection (x : Plane) :
    √(2 * Real.pi) * (∫ g, |⟪x, g⟫| ∂μ) = 2 * ‖x‖ := by
  have h : μ.map (fun g => ⟪x, g⟫) = (gaussianReal 0 1).map (fun t => ‖x‖ * t) := by
    rw [marginal, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.coe_toNNReal _ (by positivity)
  rw [← integral_map (φ := fun g => ⟪x, g⟫) (f := fun t => |t|) (by fun_prop) (by fun_prop), h,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_mul, abs_norm, integral_const_mul]
  rw [mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]

lemma projection_ae {x : Plane} (hx : x ≠ 0) : ∀ᵐ g ∂μ, ⟪x, g⟫ ≠ 0 := by
  have h : (‖x‖^2).toNNReal ≠ 0 := by positivity
  have := nullSingletonClass_gaussianReal (μ := 0) h
  refine (ae_map_iff (f := fun g => ⟪x, g⟫) (p := (· ≠ 0))
    (by fun_prop) (measurableSet_singleton _).compl).mp ?_
  rw [marginal, ae_iff]
  simp

variable {s : Finset Plane}

def support (s : Finset Plane) (g : Plane) :=
  if h : s.Nonempty then s.sup' h (fun x => ⟪x, g⟫) else 0

lemma width_eq (s : Finset Plane) :
    width s = √(2 * Real.pi) * ∫ g, support s g ∂μ := by
  by_cases h : s.Nonempty
  · simp only [width, support, dif_pos h]
    exact congrArg (_ * ·) (integral_congr_ae (.of_forall fun g =>
      congrArg _ (funext (fun x => real_inner_comm ..))))
  · simp [width, support, h]

lemma support_one (x g : Plane) : support {x} g = ⟪x, g⟫ := by simp [support]

lemma ins (hs : s.Nonempty) (x g : Plane) :
    support (insert x s) g = max ⟪x, g⟫ (support s g) := by
  rw [support, dif_pos (Finset.insert_nonempty ..), Finset.sup'_insert hs,
    support, dif_pos hs]

lemma le_support {x : Plane} (hx : x ∈ s) (g : Plane) : ⟪x, g⟫ ≤ support s g := by
  rw [support, dif_pos ⟨x, hx⟩]
  exact Finset.le_sup' (fun x => ⟪x, g⟫) hx

lemma integrable (s : Finset Plane) : Integrable (support s) μ := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [show support ∅ = (fun _ => 0) from funext (fun _ => by simp [support])]
    exact integrable_zero ..
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => simp_rw [show support {x} = _ from funext (support_one x)]; exact integ x
  | cons x s h hs ih =>
    rw [Finset.cons_eq_insert, funext (ins hs x)]
    exact (integ x).sup ih

lemma range_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) =
      (|a-b|+|b-c|+|c-a|) / 2 := by
  grind [abs_eq_max_neg]

lemma width_triangle (a b c : Plane) :
    width {a, b, c} = perim3 a b c := by
  let s : Finset Plane := {a, b, c}
  have eq (g : Plane) : support s g + support s (-g) =
      (|⟪a-b, g⟫| + |⟪b-c, g⟫| + |⟪c-a, g⟫|) / 2 := by
    simp [s, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
      support_one, inner_sub_left, range_three]
  have hμ : MeasurePreserving (fun g => -g) μ μ :=
    ⟨by fun_prop, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hi := (integrable s).aestronglyMeasurable
  have hn : Integrable (fun g => support s (-g)) μ :=
    (hμ.integrable_comp hi).mpr (integrable s)
  have hm : (∫ g, support s (-g) ∂μ) = ∫ g, support s g ∂μ := by
    rw [← integral_map hμ.measurable.aemeasurable (f := support s)
      (by rwa [hμ.map_eq]), hμ.map_eq]
  have heq := integral_congr_ae (μ := μ) (.of_forall eq)
  have hab : Integrable (fun g => |⟪a-b, g⟫| + |⟪b-c, g⟫|) μ :=
    (integ _).abs.add (integ _).abs
  rw [integral_add (integrable _) hn, hm, integral_div,
    integral_add hab (integ _).abs,
    integral_add (integ _).abs (integ _).abs] at heq

  have hlin := congrArg (√(2 * Real.pi) * ·) heq
  change width s = _
  rw [width_eq, perim3, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith only [hlin, abs_projection (a-b), abs_projection (b-c), abs_projection (c-a)]

lemma width_pair (a b : Plane) : width {a, b} = dist a b := by
  simpa [perim3, dist_comm b a] using width_triangle a b b

lemma far (hs : s.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ z : Plane, (∀ x ∈ s, ‖x‖ < ‖z‖) ∧
      width (insert (-z) (insert z s)) ≤ dist (-z) z + ε := by
  obtain ⟨u, hu⟩ := exists_ne (0 : Plane)
  let z (r : ℝ) := r • u
  let D (r : ℝ) (g : Plane) :=
    support (insert (-(z r)) (insert (z r) s)) g - support {-(z r), z r} g
  have hd (r : ℝ) (g : Plane) :
      D r g = max 0 (support s g - |r * ⟪u, g⟫|) := by
    unfold D
    rw [ins (Finset.insert_nonempty ..), ins hs, ins (Finset.singleton_nonempty _),
      support_one, inner_neg_left, real_inner_smul_left]
    grind [abs_eq_max_neg]
  have lim : Tendsto (fun r => ∫ g, D r g ∂μ) atTop (𝓝 0) := by
    rw [← show (∫ _g : Plane, (0:ℝ) ∂μ) = 0 from integral_zero ..]
    refine tendsto_integral_filter_of_dominated_convergence (fun g => |support s g|) ?_ ?_
      (integrable s).abs ?_
    · exact .of_forall (fun _ => ((integrable _).sub (integrable _)).aestronglyMeasurable)
    · refine .of_forall fun r => .of_forall fun g => ?_
      rw [hd, Real.norm_eq_abs, abs_of_nonneg (le_max_left ..)]
      exact max_le (abs_nonneg _) ((sub_le_self _ (abs_nonneg _)).trans (le_abs_self _))

    · filter_upwards [projection_ae hu] with g hg
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (support s g / |⟪u, g⟫|)] with r hr
      rw [hd, abs_mul, max_eq_left]
      exact sub_nonpos.mpr ((div_le_iff₀ (abs_pos.mpr hg)).mp (hr.trans (le_abs_self _)))
  have ev := lim.const_mul (√(2 * Real.pi))
  rw [mul_zero] at ev
  obtain ⟨r, hsmall, hr⟩ := ((ev.eventually (ge_mem_nhds he)).and
    (eventually_gt_atTop (s.sup' hs norm / ‖u‖))).exists
  refine ⟨z r, fun x hx => (Finset.le_sup' norm hx).trans_lt ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hu)).mp (hr.trans_le (le_abs_self _))
  rw [← width_pair, width_eq, width_eq, ← sub_le_iff_le_add', ← mul_sub,
    ← integral_sub (integrable _) (integrable _)]
  exact hsmall

/-! ### Cap construction -/

/-- Coordinates adapted to an outside point and a supporting tangent.
The tangent axis runs from first contact towards the outside point
as parameter goes from left to right. -/
structure Frame (s : Finset Plane) where
  h : Plane → ℝ
  y : Plane → ℝ
  repr (g : Plane) : ∃ r q k : ℝ, ∀ v : Plane, ⟪v, g⟫ = r * h v + q * y v + k
  x : ℝ → Plane
  hx (t) : h (x t) = t
  yx (t) : y (x t) = 0
  start : ℝ
  contact : x start ∈ s
  above (v) : v ∈ s → 0 ≤ y v
  nearest (v) : v ∈ s → y v = 0 → h v ≤ start

def orth (z : Plane) : Plane := !₂[-(z 1), z 0]

lemma projection (v g z : Plane) :
    ⟪v, g⟫ * ‖z‖^2 = ⟪z, g⟫ * ⟪v, z⟫ + ⟪orth z, g⟫ * ⟪v, orth z⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, orth, Fin.sum_univ_two, Real.inner_apply]
  simp
  ring

lemma frame {z : Plane} (hs : s.Nonempty) (hz : z ∉ s)
    (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) : ∃ k : Frame s, k.start < 0 ∧ k.x 0 = z := by
  let h (v : Plane) := ⟪v-z, z⟫
  let j (v : Plane) := ⟪v-z, orth z⟫
  have hn (v) (hv : v ∈ s) : h v < 0 := by
    have hne : v-z ≠ 0 := fun g => hz (sub_eq_zero.mp g ▸ hv)
    have hpos : 0 < ‖v-z‖^2 := by positivity
    unfold h
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    rw [norm_sub_sq_real] at hpos
    linarith only [hpos, pow_le_pow_left₀ (norm_nonneg v) (hm _ hv) 2]
  obtain ⟨u, hu, hslope⟩ := Finset.exists_min_image s (fun v => j v / -h v) hs
  let m := j u / -h u
  let y (v) := j v - m * (-h v)
  have hu0 : y u = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ (neg_ne_zero.mpr (hn u hu).ne)).symm
  obtain ⟨a, ha, ha'⟩ := Finset.exists_max_image (s.filter (fun v => y v = 0)) h
    ⟨u, Finset.mem_filter.mpr ⟨hu, hu0⟩⟩
  obtain ⟨has, hya⟩ := Finset.mem_filter.mp ha

  have nz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (by intro e; simpa [h, e] using hn a has)
  let x (t : ℝ) := (t / h a) • (a-z) + z
  have hx (t) : h (x t) = t := by
    unfold h x
    rw [add_sub_cancel_right, real_inner_smul_left]
    exact div_mul_cancel₀ _ (hn a has).ne
  have x0 : x 0 = z := by simp [x]
  refine ⟨⟨h, y, ?_, x, hx, ?_, h a, ?_, ?_, ?_⟩, hn a has, x0⟩
  · intro g
    refine ⟨(⟪z, g⟫ - m * ⟪orth z, g⟫) / ‖z‖^2, ⟪orth z, g⟫ / ‖z‖^2, ⟪z, g⟫, fun v => ?_⟩
    unfold y j h
    have e := projection (v-z) g z
    rw [inner_sub_left] at e
    field_simp
    linarith only [e]
  · intro t
    have eq : y (x t) = t / h a * y a := by
      unfold y j h x
      rw [add_sub_cancel_right, real_inner_smul_left, real_inner_smul_left]
      ring
    rw [eq, hya, mul_zero]
  · simpa [x, (hn a has).ne]
  · exact fun v hv => sub_nonneg.mpr ((le_div_iff₀ (neg_pos.mpr (hn _ hv))).mp (hslope _ hv))
  · exact fun v hv e => ha' v (Finset.mem_filter.mpr ⟨hv, e⟩)

namespace Frame

variable (k : Frame s)

def slope (b : Plane) (t : ℝ) := (k.h b - t) / k.y b

def win (b : Plane) : Set ℝ :=
  {t | ∀ c ∈ s, 0 < k.y c → 0 < k.y b ∧ k.slope c t ≤ k.slope b t}

lemma closed_win (b : Plane) : IsClosed (k.win b) := by
  unfold win
  simp only [Set.ofPred_forall]
  refine isClosed_iInter (fun c => isClosed_iInter (fun _ => isClosed_iInter (fun _ => ?_)))
  by_cases h : 0 < k.y b
  · simp only [h, true_and]
    unfold slope
    exact isClosed_le (by fun_prop) (by fun_prop)
  · simp [h]

lemma cover (t : ℝ) : ∃ b ∈ s, t ∈ k.win b := by
  by_cases h : (s.filter (fun b => 0 < k.y b)).Nonempty
  · obtain ⟨b, hb, hw⟩ := Finset.exists_max_image _ (fun b => k.slope b t) h
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hb
    exact ⟨b, hs, fun c hc hg => ⟨hp, hw _ (Finset.mem_filter.mpr ⟨hc, hg⟩)⟩⟩
  · exact ⟨_, k.contact, fun c hc hg => (h ⟨c, Finset.mem_filter.mpr ⟨hc, hg⟩⟩).elim⟩

lemma max_diff {a b c m : ℝ} (hm : b ≤ m) (hc : a ≤ max c m)
    (h : a < c → b < c → m ≤ max a b) :
    max c m - max a m = max a (max b c) - max a b := by grind

lemma increment {t u : ℝ} (ht : k.start ≤ t) (hu : t < u)
    {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) (g : Plane) :
    support (insert (k.x u) s) g - support (insert (k.x t) s) g =
      support {k.x t, b, k.x u} g - support {k.x t, b} g := by
  have hs : s.Nonempty := ⟨_, hb⟩
  obtain ⟨r, q, p, hg⟩ := k.repr g
  have he (z) : ⟪k.x z, g⟫ = r * z + p := by rw [hg, k.hx, k.yx, mul_zero, add_zero]
  simp only [ins hs, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
    support_one]
  refine max_diff (le_support hb g) ?_ ?_
  · rcases le_total 0 r with hr|hr
    · rw [he, he]
      exact le_max_of_le_left (by gcongr)
    · refine le_max_of_le_right (le_trans ?_ (le_support k.contact g))
      rw [he, he]
      linarith only [mul_le_mul_of_nonpos_left ht hr]
  intro htu hbu
  have hr : 0 ≤ r := by
    rw [he, he] at htu
    by_contra! hr
    linarith only [htu, mul_le_mul_of_nonpos_left hu.le hr.le]
  rw [support, dif_pos hs]
  refine Finset.sup'_le _ _ (fun c hc => ?_)

  rcases (k.above c hc).eq_or_lt with hz|hp
  · refine le_max_of_le_left ?_
    rw [he, hg, ← hz]
    linarith only [mul_le_mul_of_nonneg_left ((k.nearest _ hc hz.symm).trans ht) hr]
  have hb' := (htb _ hc hp).1
  have proj {z : ℝ} (hz : z ∈ k.win b) :
      (⟪c, g⟫ - ⟪k.x z, g⟫) * k.y b ≤ (⟪b, g⟫ - ⟪k.x z, g⟫) * k.y c := by
    rw [he, hg, hg]
    linarith only [mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ hp hb').mp (hz _ hc hp).2) hr]
  rcases le_total ⟪b, g⟫ ⟪k.x t, g⟫ with h|h
  · refine le_max_of_le_left ((mul_le_mul_iff_left₀ hb').mp ?_)
    linarith only [proj htb, mul_le_mul_of_nonneg_right h hp.le]
  · refine le_max_of_le_right ((mul_le_mul_iff_left₀ hb').mp ?_)
    rcases le_total (k.y b) (k.y c) with h'|h'
    · linarith only [proj hub, mul_le_mul_of_nonpos_left h' (sub_nonpos.mpr hbu.le)]
    · linarith only [proj htb, mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr h)]

end Frame

/-- A single cap, exact for the width increment. -/
structure Step (s t : Finset Plane) (a b c : Plane) : Prop where
  left : a ∈ s
  right : b ∈ s
  fresh : c ∉ s
  ne : t.Nonempty
  sub : t ⊆ insert c s
  exact_gain : width t - width s = perim3 a b c - dist a b

/-- Chain with a length budget. -/
inductive Chain : Finset Plane → Finset Plane → ℕ → Prop where
  | refl (s n) : Chain s s n
  | cons {s t u a b c n} : Step s t a b c → Chain t u n → Chain s u (n + 1)

namespace Frame

variable (k : Frame s)

def stage (t : ℝ) := insert (k.x t) s

lemma step {t u : ℝ} (ht : k.start ≤ t) (hu : t < u)
    {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) :
    Step (k.stage t) (k.stage u) (k.x t) b (k.x u) where
  left := Finset.mem_insert_self ..
  right := Finset.mem_insert_of_mem hb
  fresh := by
    intro h
    rcases Finset.mem_insert.mp h with he|hm
    · exact hu.ne' (by simpa only [k.hx] using congrArg k.h he)
    · have hn := k.nearest _ hm (k.yx _)
      rw [k.hx] at hn
      exact hu.not_ge (hn.trans ht)
  ne := Finset.insert_nonempty ..
  sub := Finset.insert_subset_insert _ (Finset.subset_insert ..)
  exact_gain := by
    rw [← width_triangle, ← width_pair]
    simp only [width_eq, ← mul_sub, ← integral_sub (integrable _) (integrable _)]
    exact congrArg _ (integral_congr_ae (.of_forall (k.increment ht hu hb htb hub)))

lemma chain {t r : ℝ} (ht : k.start ≤ t) (hr : t ≤ r)
    {F : Finset Plane} (hf : F ⊆ s)
    (hc : ∀ z ∈ Set.Ioc t r, ∃ b ∈ F, z ∈ k.win b) :
    Chain (k.stage t) (k.stage r) F.card := by
  induction F using Finset.strongInductionOn generalizing t with
  | _ F ih =>
    rcases hr.eq_or_lt with rfl|hlt
    · exact .refl ..
    have hfreq : ∃ᶠ z in 𝓝[>] t, ∃ b : F, z ∈ k.win b :=
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt)).frequently.mono fun z hz => by
        obtain ⟨b, hb, hz⟩ := hc z hz
        exact ⟨⟨b, hb⟩, hz⟩
    obtain ⟨⟨b, hb⟩, hfreq'⟩ := frequently_exists.mp hfreq
    have htb : t ∈ k.win b :=
      (k.closed_win b).mem_of_frequently_of_tendsto (f := id) hfreq'
        (tendsto_id.mono_left nhdsWithin_le_nhds)
    obtain ⟨u, ⟨hu, hub⟩, hmax⟩ := (isCompact_Icc.inter_right (k.closed_win b)).exists_isGreatest
      ⟨t, ⟨le_rfl, hr⟩, htb⟩
    obtain ⟨z, hz, hzr⟩ := (hfreq'.and_eventually
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt))).exists
    have htu := hzr.1.trans_le (hmax ⟨⟨hzr.1.le, hzr.2⟩, hz⟩)

    rw [← Finset.card_erase_add_one hb]
    refine .cons (k.step ht htu (hf hb) htb hub)
      (ih _ (Finset.erase_ssubset hb) (ht.trans hu.1) hu.2
        ((Finset.erase_subset ..).trans hf) ?_)
    rintro y ⟨hy, hy'⟩
    obtain ⟨c, hc, hcy⟩ := hc y ⟨htu.trans hy, hy'⟩
    refine ⟨c, Finset.mem_erase.mpr ⟨?_, hc⟩, hcy⟩
    rintro rfl
    exact hy.not_ge (hmax ⟨⟨(htu.trans hy).le, hy'⟩, hcy⟩)

end Frame

/-- Add an exposed point in at most one step per old point. -/
theorem chain {z : Plane} (hs : s.Nonempty) (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) :
    Chain s (insert z s) s.card := by
  by_cases hz : z ∈ s
  · rw [Finset.insert_eq_of_mem hz]
    exact .refl ..
  obtain ⟨k, hk, e⟩ := frame hs hz hm
  simpa only [Frame.stage, Finset.insert_eq_of_mem k.contact, e] using
    k.chain le_rfl hk.le (F := s) (by rfl) (fun u _ => k.cover u)

end Cap

end OAI.NumberTheory.Transcendence.Tensor.Flat
end

-- Tensor/Robust/Spec.lean

namespace OAI.NumberTheory.Transcendence.Tensor

/-- Products of wire and triple labels, with positions allowed to coincide.
`IsTarget L Y w` records the layout, tensor and nominal price (bits × length).
Includes the empty product. Use `reindex` to rearrange legs. -/
inductive IsTarget : {X : Type} → Layout Plane X → (X → ℂ) → ℝ → Prop where
  | wire (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.wire a b A) (wire A ℂ) (dist a b * bits A)
  | triple (a b c : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.triple a b c A) (triple A ℂ) (perim3 a b c * bits A)
  | prod {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {p q : ℝ}
      (hT : IsTarget L T p) (hU : IsTarget M U q) :
      IsTarget (L.prod M) (tmul T U) (p + q)
  | pi {I : Type} [Fintype I] {X : I → Type} {L : ∀ i, Layout Plane (X i)}
      {T : ∀ i, X i → ℂ} {w : I → ℝ}
      (h : ∀ i, IsTarget (L i) (T i) (w i)) :
      IsTarget (Layout.pi L) (tpi T) (∑ i, w i)
  | reindex {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {w : ℝ}
      (h : IsTarget L T w) (e : Z ≃ X)
      (he : ∀ s x y, M.rel s x y ↔ L.rel s (e x) (e y))
      (hU : ∀ z, U z = T (e z)) :
      IsTarget M U w
namespace IsTarget

variable {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}

theorem pow (h : IsTarget L Y w) (n : ℕ) :
    IsTarget (L.pow n) (tpow Y n) (w * n) := by
  simpa [mul_comm] using IsTarget.pi fun _ : Fin n => h

theorem finite (h : IsTarget L Y w) : Finite X := by
  induction h with
  | wire => infer_instance
  | triple => infer_instance
  | prod => infer_instance
  | pi => infer_instance
  | reindex _ e => exact Finite.of_equiv _ e.symm

theorem zero_or_one (h : IsTarget L Y w) (x : X) : Y x = 0 ∨ Y x = 1 := by
  induction h with
  | wire => unfold Tensor.wire; split <;> simp
  | triple => unfold Tensor.triple; split <;> simp
  | prod _ _ iT iU =>
    rw [tmul_apply]
    rcases iT x.1 with e | e
    · exact .inl (by rw [e, zero_mul])
    rw [e, one_mul]
    exact iU _
  | @pi I _ A _ T _ _ ih =>
    rw [tpi_apply]
    by_cases he : ∃ i, T i (x i) = 0
    · obtain ⟨i, hi⟩ := he
      exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    · exact .inr (Finset.prod_eq_one fun i _ =>
        (ih i (x i)).resolve_left fun hi => he ⟨i, hi⟩)
  | reindex _ e _ hU ih => rw [hU]; exact ih (e _)

theorem exists_one (h : IsTarget L Y w) : ∃ x, Y x = 1 := by
  induction h with
  | wire _ _ A =>
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨(a, a), by simp [Tensor.wire]⟩
  | triple _ _ _ A =>
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨(a, a, a), by simp [Tensor.triple]⟩
  | prod _ _ iT iU =>
    obtain ⟨x, hx⟩ := iT
    obtain ⟨y, hy⟩ := iU
    exact ⟨(x, y), by simp [hx, hy]⟩
  | pi _ ih =>
    obtain ⟨x, hx⟩ := Classical.axiomOfChoice ih
    exact ⟨x, by simp [hx]⟩
  | reindex _ e _ hU ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨e.symm x, by rw [hU, e.apply_symm_apply, hx]⟩

theorem nonempty (h : IsTarget L Y w) : Nonempty X := by
  obtain ⟨x, _⟩ := h.exists_one
  exact ⟨x⟩

theorem ne_zero (h : IsTarget L Y w) : Y ≠ 0 := by
  rintro rfl
  obtain ⟨_, h⟩ := h.exists_one
  exact zero_ne_one h

end IsTarget

theorem Wires.isTarget (W : Wires Plane) : IsTarget W.layout (W.tensor ℂ) W.cost :=
  .pi fun _ => .wire ..

end OAI.NumberTheory.Transcendence.Tensor

-- Tensor/Flat/Upgrade.lean
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter
open scoped Classical

/-- A tensor on a layout. -/
structure Reso where
  X : Type
  [fin : Fintype X]
  [ne : Nonempty X]
  L : Layout Plane X
  T : X → ℂ

attribute [instance] Reso.fin Reso.ne

namespace Reso

variable {A B C : Reso} {p q b c : ℝ} {J : Type} [Fintype J] [DecidableEq J]

def mul (A B : Reso) : Reso where
  X := A.X × B.X
  L := A.L.prod B.L
  T := tmul A.T B.T

def pi (f : J → Reso) : Reso where
  X := ∀ i, (f i).X
  L := Layout.pi (fun i => (f i).L)
  T := tpi (fun i => (f i).T)

abbrev pow (A : Reso) (n : ℕ) := pi fun _ : Fin n => A
def price (v : Profile) (A : Reso) := v.ρ A.L A.T

abbrev ints := (Int.castRingHom ℂ).range

/-- A linear relay with TP budget and amplification bound, both in bits. -/
structure Relay (A B : Reso) (p b : ℝ) where
  k : A.X × B.X → ℂ
  int (z) : k z ∈ ints
  budget : TP (A.L.prod B.L) k p
  amp (x) : ∑ y, ‖k (x, y)‖ ≤ 2 ^ b
  send (y) : ∑ x, A.T x * k (x, y) = B.T y

abbrev Gives (A B : Reso) (p b : ℝ) := Nonempty (Relay A B p b)

namespace Gives

lemma mono (h : A.Gives B p b) (hp : p ≤ q) (hb : b ≤ c) : A.Gives B q c :=
  ⟨⟨_, h.some.int, h.some.budget.mono hp, fun x => (h.some.amp x).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb), h.some.send⟩⟩

lemma push (h : Push A.L A.T B.L B.T) : A.Gives B 0 0 := by
  obtain ⟨f, hf, e⟩ := h.formula
  refine ⟨⟨_, ?_, (Layout.pure_eq (hf.comp (A.L.local_fst B.L)) (A.L.local_snd B.L)).tp,
    ?_, fun y => (e y).symm⟩⟩
  · intro z; split <;> simp
  · intro x; simp [apply_ite norm]

lemma equiv (e : A.X ≃ B.X) (he : A.L.Local B.L e) (eq : ∀ x, A.T x = B.T (e x)) :
    A.Gives B 0 0 ∧ B.Gives A 0 0 :=
  ⟨push ⟨e, he, fun g => Fintype.sum_equiv e _ _ (fun x => by rw [eq])⟩,
   push ⟨e.symm, he.symm, fun g => Fintype.sum_equiv e.symm _ _ (fun y => by rw [eq (e.symm y), e.apply_symm_apply])⟩⟩

lemma refl (A : Reso) : A.Gives A 0 0 := push ⟨id, A.L.local_id, fun _ => rfl⟩

lemma price_le (h : A.Gives B p b) {v : Profile} (hv : v.Good) :
    B.price v ≤ A.price v * 2 ^ p := by
  obtain ⟨r⟩ := h
  unfold price
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hv.tp r.budget) (v.nonneg ..))
  rw [← v.mul]
  apply v.mono
  have hs : (B.L.prod A.L).Local (A.L.prod (A.L.prod B.L))
      (fun z => (z.2, z.2, z.1)) := fun _ _ _ e => ⟨e.2, e.2, e.1⟩
  simpa only [mul_one, tmul_apply, r.send] using Layout.res_pull_contract (tmul A.T r.k) hs
    ((B.L.prod A.L).pure_const 1)

lemma sum_amp (r : Relay A B p b) (f : A.X → ℂ) :
    ∑ y, ‖∑ x, f x * r.k (x, y)‖ ≤ (∑ x, ‖f x‖) * 2 ^ b := by
  refine (Finset.sum_le_sum (fun _ _ => norm_sum_le ..)).trans ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum (fun x _ => ?_)
  simp only [norm_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (r.amp x) (norm_nonneg _)

lemma trans (h : A.Gives B p b) (g : B.Gives C q c) :
    A.Gives C (p + q) (b + c) := by
  obtain ⟨r⟩ := h
  obtain ⟨s⟩ := g
  refine ⟨⟨fun z => ∑ y, r.k (z.1, y) * s.k (y, z.2), fun z => sum_mem fun _ _ =>
    mul_mem (r.int _) (s.int _), ?_, fun x => ?_, fun z => ?_⟩⟩
  · have he : ((A.L.prod C.L).prod B.L).Local ((A.L.prod B.L).prod (B.L.prod C.L))
        (fun x => ((x.1.1, x.2), x.2, x.1.2)) :=
      fun _ _ _ e => ⟨⟨e.1.1, e.2⟩, e.2, e.1.2⟩
    exact ((r.budget.tmul s.budget).pull he).contract
  · rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact (sum_amp s (fun y => r.k (x, y))).trans
      (mul_le_mul_of_nonneg_right (r.amp x) (by positivity))
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, r.send, s.send]

lemma pre (h : B.Gives C p b) (g : A.Gives B 0 0) : A.Gives C p b := by
  simpa using g.trans h
lemma post (h : A.Gives B p b) (g : B.Gives C 0 0) : A.Gives C p b := by
  simpa using h.trans g

lemma mul {D : Reso} (h : A.Gives B p b) (g : C.Gives D q c) :
    (A.mul C).Gives (B.mul D) (p + q) (b + c) := by
  obtain ⟨r⟩ := h
  obtain ⟨s⟩ := g
  have he : ((A.L.prod C.L).prod (B.L.prod D.L)).Local ((A.L.prod B.L).prod (C.L.prod D.L))
      (fun x => ((x.1.1, x.2.1), x.1.2, x.2.2)) :=
    fun _ _ _ e => ⟨⟨e.1.1, e.2.1⟩, e.1.2, e.2.2⟩
  unfold Reso.mul
  refine ⟨⟨_, fun _ => mul_mem (r.int _) (s.int _), (r.budget.tmul s.budget).pull he,
    fun x => ?_, fun z => ?_⟩⟩
  · simp only [Fintype.sum_prod_type, norm_mul, ← Finset.mul_sum,
      ← Finset.sum_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (r.amp _) (s.amp _) (by positivity) (by positivity)
  · simp only [Fintype.sum_prod_type, tmul_apply, ← r.send, ← s.send]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

lemma carry (h : A.Gives B p b) (C : Reso) : (A.mul C).Gives (B.mul C) p b := by
  simpa using h.mul (refl C)

lemma pi {f g : J → Reso} {P S : J → ℝ}
    (h : ∀ i, (f i).Gives (g i) (P i) (S i)) :
    (Reso.pi f).Gives (Reso.pi g) (∑ i, P i) (∑ i, S i) := by
  let r i := (h i).some
  have he : ((Reso.pi f).L.prod (Reso.pi g).L).Local
      (Layout.pi (fun i => (f i).L.prod (g i).L)) (fun x i => (x.1 i, x.2 i)) :=
    fun _ _ _ e i => ⟨e.1 i, e.2 i⟩
  unfold Reso.pi at *
  refine ⟨⟨_, ?_, (TP.tpi (fun i => (r i).budget)).pull he, fun x => ?_, fun z => ?_⟩⟩
  · exact fun _ => prod_mem fun i _ => (r i).int _
  · simp only [tpi_apply, norm_prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
    rw [← Fintype.prod_sum (fun i y => ‖(r i).k (x i, y)‖)]
    exact Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => (r i).amp _
  · simp only [tpi_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x => (f i).T x * (r i).k (x, z i))]
    exact Finset.prod_congr rfl fun i _ => (r i).send _

lemma pow0 (h : A.Gives B 0 0) (n : ℕ) : (A.pow n).Gives (B.pow n) 0 0 := by
  simpa using pi (fun _ : Fin n => h)

lemma fold_mul (A B : Reso) (n : ℕ) :
    ((A.pow n).mul (B.pow n)).Gives ((A.mul B).pow n) 0 0 := by
  refine (equiv (A := (A.mul B).pow n) (B := (A.pow n).mul (B.pow n))
    (Equiv.arrowProdEquivProdArrow ..) (fun _ _ _ e => ⟨fun i => (e i).1, fun i => (e i).2⟩) ?_).2
  exact fun x => Finset.prod_mul_distrib (s := Finset.univ)
    (f := fun i => A.T (x i).1) (g := fun i => B.T (x i).2)

lemma fold_pi (f : J → Reso) (n : ℕ) :
    let A := (Reso.pi f).pow n
    let B := Reso.pi (fun i => (f i).pow n)
    A.Gives B 0 0 ∧ B.Gives A 0 0 :=
  equiv (Equiv.piComm _) (fun _ _ _ e i j => e j i) (fun x =>
    Finset.prod_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i => (f i).T (x j i)))

end Gives

/-! ### Reduction to wires -/

/-- A fixed choice for the upgraded target: a robust target
priced exactly by any tight profile. -/
def Done (A : Reso) (p : ℝ) : Prop :=
  IsTarget A.L A.T p ∧ ∀ v : Profile, v.Tight → A.price v = 2 ^ p

/-- Upgradable to wires with the specified amplification budget. -/
def Ready (A : Reso) (p b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B q, Done B q ∧
    ∀ᶠ n : ℕ in atTop, (A.pow n).Gives (B.pow n) ((q - p + ε) * n) (b * n)

lemma price_mul (A B : Reso) (v : Profile) : (A.mul B).price v = A.price v * B.price v :=
  v.mul A.L B.L A.T B.T

lemma price_pow (A : Reso) (v : Profile) (n : ℕ) : (A.pow n).price v = A.price v ^ n :=
  v.pow A.L A.T n

lemma Done.mul (h : A.Done p) (g : B.Done q) : (A.mul B).Done (p + q) :=
  ⟨h.1.prod g.1, fun v hv => by rw [price_mul, h.2 v hv, g.2 v hv,
    Real.rpow_add (by norm_num : (0:ℝ)<2)]⟩

lemma Done.pi {f : J → Reso} {P : J → ℝ} (h : ∀ i, (f i).Done (P i)) :
    (Reso.pi f).Done (∑ i, P i) := by
  refine ⟨IsTarget.pi (fun i => (h i).1), fun v hv => ?_⟩
  rw [Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  exact (v.prod (fun i => (f i).L) (fun i => (f i).T)).trans
    (Finset.prod_congr rfl (fun i _ => (h i).2 v hv))

namespace Ready

lemma mono (h : A.Ready p b) (hp : q ≤ p) (hb : b ≤ c) : A.Ready q c := by
  intro ε he
  obtain ⟨B, r, hr, g⟩ := h ε he
  exact ⟨B, r, hr, g.mono (fun _ hn => hn.mono (by gcongr) (by gcongr))⟩

lemma closed (h : ∀ ε : ℝ, 0 < ε → A.Ready (p-ε) b) : A.Ready p b := by
  intro ε he
  obtain ⟨B, r, hr, g⟩ := h _ (half_pos he) _ (half_pos he)
  rw [show r - (p - ε/2) + ε/2 = r-p+ε by ring] at g
  exact ⟨B, r, hr, g⟩

lemma of_done (h : A.Gives B 0 0) (g : B.Done p) : A.Ready p 0 :=
  fun _ he => ⟨B, p, g, .of_forall fun n => (h.pow0 n).mono (by rw [sub_self]; positivity)
    (by simp)⟩

lemma step {r : ℝ} (hc : C.Done r)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (A.pow n).Gives ((B.pow n).mul (C.pow n)) ((q-p + r+ε) * n) (b * n))
    (g : B.Ready q c) : A.Ready p (b + c) := by
  intro ε he
  obtain ⟨D, d, hd, gd⟩ := g _ (half_pos he)
  refine ⟨_, _, hd.mul hc, ?_⟩
  filter_upwards [h _ (half_pos he), gd] with n s f
  exact ((s.trans (f.carry _)).post (Gives.fold_mul D C n)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))

lemma pi {f : J → Reso} {P S : J → ℝ}
    (h : ∀ i, (f i).Ready (P i) (S i)) :
    (Reso.pi f).Ready (∑ i, P i) (∑ i, S i) := by
  intro ε he
  let δ := ε / (Fintype.card J + 1)
  have hd : 0 < δ := by unfold δ; positivity
  choose g Q hg e using fun i => h i δ hd
  refine ⟨_, _, Done.pi hg, ?_⟩
  filter_upwards [eventually_all.mpr e] with n hn
  refine (((Gives.pi hn).pre (Gives.fold_pi f n).1).post (Gives.fold_pi g n).2).mono ?_
    (by rw [Finset.sum_mul])
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hm : δ * (Fintype.card J + 1) = ε := div_mul_cancel₀ _ (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith only [hd, hm]) (Nat.cast_nonneg _)

end Ready

lemma log_le {v : Profile} (hv : v.Good) {r x y : ℝ} {n : ℕ} (hn : 0 < n)
    (h : A.Gives B (r * n) b) (hx : A.price v = 2 ^ (x * n)) (hy : B.price v = 2 ^ (y * n)) :
    y ≤ x + r := by
  have ht := h.price_le hv
  rwa [hy, hx, ← Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2), ← add_mul,
    mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<n)] at ht

lemma price_pow_eq {v : Profile} (hp : A.price v = 2 ^ p) (n : ℕ) :
    (A.pow n).price v = 2 ^ (p * n) := by
  rw [price_pow, hp, Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]

lemma Ready.lower (h : A.Ready p b) {v : Profile} (hv : v.Tight) (hq : A.price v = 2 ^ q) :
    p ≤ q := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨B, r, hr, g⟩ := h ε he
  obtain ⟨n, hn, f⟩ := ((eventually_gt_atTop 0).and g).exists
  have hb := log_le hv.good hn f (price_pow_eq hq n) (price_pow_eq (hr.2 _ hv) n)
  linarith only [hb]

end Reso

open Reso
namespace Cap

def label (s : Finset Plane) (I : Type) [Fintype I] [Nonempty I] : Reso where
  X := s → I
  L := sh s I
  T := shared _ _ _

def edge (a b : Plane) (I : Type) [Fintype I] [Nonempty I] : Reso where
  X := I × I
  L := Layout.wire a b I
  T := wire I ℂ

lemma edge_done (a b : Plane) (I : Type) [Fintype I] [Nonempty I] :
    (edge a b I).Done (dist a b * bits I) :=
  ⟨.wire .., fun v hv => by rw [← hv]; exact v.wire_eq ..⟩

variable {s t : Finset Plane} {a b c : Plane} (I : Type) [Fintype I] [Nonempty I]

lemma label_fold (s : Finset Plane) (n : ℕ) :
    let A := label s (Fin n → I)
    let B := (label s I).pow n
    A.Gives B 0 0 ∧ B.Gives A 0 0 := by
  refine Gives.equiv (Equiv.piComm _)
    (fun _ _ _ h i j t => congrFun (h j t) i) ?_
  intro x
  simp [label, pow, Reso.pi, shared, Finset.prod_boole, funext_iff]
  exact if_congr ⟨fun h i a b c d => h a b c d i, fun h a b c d i => h i a b c d⟩ rfl rfl

lemma edge_fold (a b : Plane) (n : ℕ) :
    (edge a b (Fin n → I)).Gives ((edge a b I).pow n) 0 0 := by
  refine (Gives.equiv (B := edge a b (Fin n → I)) (A := (edge a b I).pow n)
    (Equiv.arrowProdEquivProdArrow ..)
    (fun _ _ _ h => ⟨fun e => funext fun i => (h i).1 e, fun e => funext fun i => (h i).2 e⟩) ?_).2
  simp [edge, pow, Reso.pi, wire, Finset.prod_boole, funext_iff]
  exact fun _ => if_congr Iff.rfl rfl rfl

variable {I}


/-- Relay by attaching output indices as extra branches and
filtering by a Boolean predicate, itself priced. -/
lemma graft {A B : Reso} {p : ℝ} (d : B.X → A.X) (hd : B.L.Local A.L d)
    (g : B.X → I) (hin : ∀ y z, d y = d z → g y = g z → y = z) (m : B.X → Prop)
    (hm : TP B.L (fun y => if m y then 1 else 0) p)
    (h : ∀ y, A.T (d y) * (if m y then 1 else 0) = B.T y) : A.Gives B p (bits I) := by
  refine ⟨⟨fun z => (if d z.2 = z.1 then 1 else 0) * if m z.2 then 1 else 0, ?_, ?_, ?_, ?_⟩⟩
  · intro z; split <;> split <;> simp
  · rw [← zero_add p]
    exact (Layout.pure_eq (hd.comp (A.L.local_snd B.L)) (A.L.local_fst B.L)).tp.mul
      (hm.pull (A.L.local_snd B.L))
  · intro x
    simp only [apply_ite norm, norm_one, norm_zero, ite_mul, one_mul, zero_mul,
      rpow_bits]
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, Nat.cast_le, ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _)
      (fun y hy z hz => hin y z (((Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2).trans
        ((Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2).symm))
  · intro y
    simpa using h y

lemma insert_gives (ha : a ∈ s) (hb : b ∈ s) {p : ℝ}
    (m : Mask a b c I p) :
    (label s I).Gives ((label (insert c s) I).mul (edge a b I)) p (3 * bits I) := by
  let t := insert c s
  let j (x : s) : t := ⟨_, Finset.mem_insert_of_mem x.property⟩
  let ia : s := ⟨a, ha⟩
  let ib : s := ⟨b, hb⟩
  let ic : t := ⟨c, Finset.mem_insert_self ..⟩
  have sites (w : t) : w = ic ∨ ∃ x, w = j x :=
    (Finset.mem_insert.mp w.property).imp Subtype.ext (fun h => ⟨⟨_, h⟩, rfl⟩)
  rw [show 3 * bits I = bits (I × I × I) by rw [bits_prod, bits_prod]; ring]
  refine graft (fun z i => z.1 (j i)) (fun _ _ _ h i => h.1 (j i))
    (fun z => (z.1 ic, z.2)) ?_
    (fun z => m.test (z.1 (j ia)) z.2.1 (z.1 (j ib)) z.2.2 (z.1 ic))
    (m.tp (fun _ _ h => h.1 (j ia) rfl) (fun _ _ h => h.2.1 rfl)
      (fun _ _ h => h.1 (j ib) rfl) (fun _ _ h => h.2.2 rfl)
      (fun _ _ h => h.1 ic rfl)) ?_
  · intro y z hd hg
    refine Prod.ext (funext fun w => ?_) ((Prod.mk.inj hg).2)
    rcases sites w with rfl|⟨x, rfl⟩
    · exact (Prod.mk.inj hg).1
    · exact congrFun hd x
  rintro ⟨y, u, v⟩

  simp only [label, Reso.mul, edge, shared, tmul_apply, wire, ite_mul, one_mul, zero_mul, ← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨hy, hm⟩
    rw [hy ib ia, m.diag] at hm
    have e (w) : y w = y (j ia) := by
      rcases sites w with rfl|⟨x, rfl⟩
      · exact hm.1
      · exact hy x ia
    exact ⟨fun x z => (e x).trans (e z).symm, hm.2⟩
  · rintro ⟨hy, h⟩
    refine ⟨fun _ _ => hy _ _, ?_⟩
    rw [hy (j ib) (j ia), m.diag]
    exact ⟨hy _ _, h⟩

variable (I)

lemma Step.relay (h : Step s t a b c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((label s I).pow n).Gives (((label t I).pow n).mul ((edge a b I).pow n))
        ((perim3 a b c * bits I + ε) * n) (3 * bits I * n) := by
  filter_upwards [eventually_mask a b c I he] with n hm
  have drop : (label (insert c s) (Fin n → I)).Gives (label t (Fin n → I)) 0 0 :=
    Gives.push (Push.sh_drop h.sub h.ne)
  have post := ((label_fold I t n).1.pre drop).mul (edge_fold I a b n)
  rw [add_zero] at post
  have g := ((insert_gives h.left h.right hm.some).pre (label_fold I s n).2).post post
  exact g.mono le_rfl (by simp [bits_fun]; exact le_of_eq (by ring))

variable {k : ℕ}

lemma Chain.ready (h : Chain s t k) {δ r : ℝ}
    (g : (label t I).Ready (width t * bits I - δ) r) :
    (label s I).Ready (width s * bits I - δ) (3 * bits I * k + r) := by
  induction h with
  | refl =>
    have := bits_nonneg I
    exact g.mono le_rfl (le_add_of_nonneg_left (by positivity))
  | @cons s t u a b c n step _ ih =>
    rw [Nat.cast_add, Nat.cast_one, show 3 * bits I * (n + 1) + r =
      3 * bits I + (3 * bits I * n + r) by ring]
    refine Ready.step (edge_done a b I) ?_ (ih g)
    intro ε he
    rw [show (width t * bits I - δ) - (width s * bits I - δ) + dist a b * bits I =
      perim3 a b c * bits I by linear_combination bits I * step.exact_gain]
    exact step.relay I he

lemma ready (hs : s.Nonempty) :
    (label s I).Ready (width s * bits I) (10 * bits (s → I)) := by
  refine Ready.closed (fun δ hd => ?_)
  have hb := bits_nonneg I
  let ε := δ / (1 + bits I)
  have he : 0 < ε := by unfold ε; positivity
  have hm : ε * (1 + bits I) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨z, hz, hw⟩ := far hs he
  let t := insert z s
  let u := insert (-z) t
  have c1 : Chain s t s.card := chain hs (fun x hx => (hz x hx).le)
  have c2 : Chain t u t.card := by
    refine chain (Finset.insert_nonempty ..) ?_
    simp [t]
    exact fun x hx => (hz x hx).le

  have drop : (label u I).Gives (edge (-z) z I) 0 0 :=
    Gives.push (Push.sh_wire (by simp [u]) (by simp [u, t]))
  have last : (label u I).Ready (width u * bits I - δ) 0 :=
    (Ready.of_done drop (edge_done ..)).mono (by
      change width u ≤ _ at hw
      linarith only [he, hm, mul_le_mul_of_nonneg_right hw hb]) le_rfl
  refine (c1.ready I (c2.ready I last)).mono le_rfl ?_
  have ht : (t.card : ℝ) ≤ s.card + 1 := by exact_mod_cast Finset.card_insert_le ..
  have hs1 : (1:ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  simp [bits_fun]
  linarith only [mul_le_mul_of_nonneg_right ht hb, mul_le_mul_of_nonneg_right hs1 hb, hb]

/-! ### Tight prices -/

variable {v : Profile}

lemma bool_price (v : Profile) (s : Finset Plane) :
    (label s Bool).price v = 2 ^ v.overhead s :=
  (v.rpow_log _ (Profile.shared_ne _ _)).symm

lemma Step.upper (h : Step s t a b c) (hv : v.Tight) :
    v.overhead t - width t ≤ v.overhead s - width s := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨n, hn, f⟩ := ((eventually_gt_atTop 0).and (h.relay Bool he)).exists
  rw [bits_bool, mul_one] at f
  have e : (edge a b Bool).price v = 2 ^ dist a b := by
    rw [(edge_done a b Bool).2 v hv, bits_bool, mul_one]

  have hb := log_le hv.good hn f (y := v.overhead t + dist a b)
    (price_pow_eq (bool_price ..) _) (by
      rw [price_mul, price_pow_eq (bool_price ..), price_pow_eq e, add_mul,
        Real.rpow_add (by norm_num : (0:ℝ)<2)])
  linarith only [hb, h.exact_gain]

lemma Chain.upper (h : Chain s t k) (hv : v.Tight) :
    v.overhead t - width t ≤ v.overhead s - width s := by
  induction h with
  | refl => exact le_rfl
  | cons step _ ih => exact ih.trans (step.upper hv)

end Cap

theorem Profile.Tight.overhead {v : Profile} (hv : v.Tight) (s : Finset Plane) :
    v.overhead s = width s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [v.overhead_subsingleton (by simp)]
    simp [width]
  have lo := (Cap.ready Bool hs).lower hv (Cap.bool_price v s)
  rw [bits_bool, mul_one] at lo
  refine le_antisymm ?_ lo
  clear lo
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨z, hz, hm⟩ := Finset.exists_max_image s norm hs
    rw [← Finset.insert_erase hz]
    rcases (s.erase z).eq_empty_or_nonempty with he|hne
    · have eq : width {z} = 0 := by simpa using Cap.width_pair z z
      rw [he, v.overhead_subsingleton (by simp)]
      simp [eq]
    have hu := (Cap.chain hne (fun x hx => hm x (Finset.mem_of_mem_erase hx))).upper hv
    exact sub_nonpos.mp (hu.trans (sub_nonpos.mpr (ih _ (Finset.erase_ssubset hz) hne)))

end OAI.NumberTheory.Transcendence.Tensor.Flat
end

/-! ## Finite-site spectral points from tight profiles -/

noncomputable section
namespace OAI.Combinatorics.Sunflower

open OAI.NumberTheory.Transcendence.Tensor
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal

namespace PlaneSpectrum

variable (v : Flat.Profile)

/- The arithmetic profile is specified only on nonempty formats. The tensor
semiring also has empty formats (in particular, its zero). -/
private def value {X : Type} (L : Layout Plane X) (T : X → ℂ) : ℝ :=
  if Nonempty X then v.ρ L T else 0

variable {X Y : Type} [Finite X] [Finite Y] {L : Layout Plane X} {M : Layout Plane Y}
  {T : X → ℂ} {U : Y → ℂ}

private lemma nonneg (L : Layout Plane X) (T : X → ℂ) : 0 ≤ value v L T := by
  unfold value
  split
  · exact v.nonneg ..
  · exact le_rfl

private lemma zero (L : Layout Plane X) : value v L 0 = 0 := by
  unfold value
  split
  · exact v.zero _
  · rfl

private lemma mono (h : L.Res T M U) : value v M U ≤ value v L T := by
  rcases isEmpty_or_nonempty Y with hy | hy
  · simpa [value, not_nonempty_iff.mpr hy] using nonneg v L T
  rcases isEmpty_or_nonempty X with hx | hx
  · obtain ⟨_, _, he⟩ := h
    have hu : U = 0 := funext fun y => (he y).trans (finsum_of_isEmpty _)
    rw [hu, zero]
    exact nonneg v L T
  simp only [value, if_pos hx, if_pos hy]
  exact v.mono h

private lemma reindex (e : X ≃ Y) (he : L.Local M e) (h : ∀ x, T x = U (e x)) :
    value v L T = value v M U := by
  rw [funext h]
  refine le_antisymm (mono v (Layout.res_pull _ he)) (mono v ?_)
  simpa only [e.apply_symm_apply] using Layout.res_pull (fun x => U (e x)) he.symm

private lemma product (L : Layout Plane X) (M : Layout Plane Y) (T : X → ℂ) (U : Y → ℂ) :
    value v (L.prod M) (tmul T U) = value v L T * value v M U := by
  rcases isEmpty_or_nonempty X with hx | hx
  · simp [value, not_nonempty_iff.mpr hx]
  rcases isEmpty_or_nonempty Y with hy | hy
  · simp [value, not_nonempty_iff.mpr hy]
  simpa only [value, if_pos hx, if_pos hy, if_pos (inferInstance : Nonempty (X × Y))]
    using v.mul L M T U

/-- Padding a local injection by zero is a restriction in both directions. -/
private lemma push [Fintype X] (f : X → Y) (hf : Function.Injective f) (hl : L.Local M f)
    (T : X → ℂ) : value v M (pushCoeff f T) = value v L T := by
  refine le_antisymm (mono v ?_) (mono v ?_)
  · rw [Layout.res_iff]
    exact ⟨_, Layout.pure_eq (hl.comp (L.local_fst M)) (L.local_snd M),
      fun y => by simp [pushCoeff, mul_ite]⟩
  · have e : (fun x => pushCoeff f T (f x)) = T := by
      funext x
      simp [pushCoeff, hf.eq_iff]
    have h := Layout.res_pull (pushCoeff f T) hl
    rwa [e] at h

omit [Finite X] [Finite Y] in
private lemma in_block [Fintype X] {f : X → Y} {y : Y} (h : pushCoeff f T y ≠ 0) :
    ∃ x, f x = y := by
  by_contra! hn
  exact h (Finset.sum_eq_zero fun x _ => if_neg (hn x))

variable {I : Type} [Fintype I] (x : I ↪ Plane)

private def sites (A : I → Type) : Layout Plane (∀ i, A i) :=
  Layout.pi fun i => Layout.atom (x i) (A i)

private lemma support_sites (A : I → Type) :
    (sites x A).supp ⊆ (Finset.univ.map x : Finset Plane) := by
  rintro p ⟨a, b, hab⟩
  by_contra h
  exact hab fun i hi => (h (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi.symm⟩)).elim

private def raw (A : Raw.{0} I ℂ) := value v (sites x A.Leg) A.coeff

private lemma raw_mono {A B : Raw.{0} I ℂ} (h : A.Restricts B) : raw v x A ≤ raw v x B := by
  obtain ⟨m, hm⟩ := h
  apply mono
  rw [Layout.res_iff]
  refine ⟨fun p => ∏ i, m i (p.2 i) (p.1 i), ?_, hm⟩
  refine Layout.pure_prod (fun i _ => Layout.At.pure (s := x i) ?_)
  intro p q e
  exact congrArg₂ (m i) (e.2 i rfl) (e.1 i rfl)

private lemma raw_mul (A B : Raw.{0} I ℂ) :
    raw v x (A.mul B) = raw v x A * raw v x B := by
  unfold raw
  rw [← product]
  refine reindex v (Equiv.arrowProdEquivProdArrow I A.Leg B.Leg) ?_ (fun _ => rfl)
  intro p a b h
  exact ⟨fun i e => congrArg Prod.fst (h i e), fun i e => congrArg Prod.snd (h i e)⟩

variable [Nontrivial I]

private lemma raw_add (A B : Raw.{0} I ℂ) (hd : 0 < v.overhead (Finset.univ.map x)) :
    raw v x (A.add B) ^ (v.overhead (Finset.univ.map x))⁻¹ =
      raw v x A ^ (v.overhead (Finset.univ.map x))⁻¹ +
      raw v x B ^ (v.overhead (Finset.univ.map x))⁻¹ := by
  let Z := ∀ i, A.Leg i ⊕ B.Leg i
  let N := sites x (fun i => A.Leg i ⊕ B.Leg i)
  let l : (∀ i, A.Leg i) → Z := fun a i => Sum.inl (a i)
  let r : (∀ i, B.Leg i) → Z := fun b i => Sum.inr (b i)
  let t (i : Bool) := cond i (pushCoeff l A.coeff) (pushCoeff r B.coeff)
  have left := push v (L := sites x A.Leg) (M := N) l
    (fun _ _ h => funext fun i => Sum.inl.inj (congrFun h i))
    (fun _ _ _ h i e => congrArg Sum.inl (h i e)) A.coeff
  have right := push v (L := sites x B.Leg) (M := N) r
    (fun _ _ h => funext fun i => Sum.inr.inj (congrFun h i))
    (fun _ _ _ h i e => congrArg Sum.inr (h i e)) B.coeff
  have tag (b : Bool) (z : Z) (hz : t b z ≠ 0) (i : I) : (z i).isLeft = b := by
    cases b
    · obtain ⟨a, rfl⟩ := in_block (f := r) (T := B.coeff) hz
      rfl
    · obtain ⟨a, rfl⟩ := in_block (f := l) (T := A.coeff) hz
      rfl
  have block : Flat.Profile.Block (Finset.univ.map x) N t := by
    intro p hp b c y z h hy hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    exact (tag b y hy i).symm.trans ((congrArg Sum.isLeft (h i rfl)).trans (tag c z hz i))
  let d := (v.overhead (Finset.univ.map x))⁻¹
  have direct : value v N (∑ b, t b) ^ d = ∑ b, value v N (t b) ^ d := by
    rcases isEmpty_or_nonempty (∀ i, A.Leg i ⊕ B.Leg i) with h | h
    · simp only [value, if_neg (not_nonempty_iff.mpr h),
        Real.zero_rpow (show d ≠ 0 from inv_ne_zero hd.ne'), Finset.sum_const_zero]
    · simp only [value, if_pos h]
      exact v.direct block Finset.univ_nonempty.map (support_sites x _) hd
  rw [Fintype.sum_bool, Fintype.sum_bool] at direct
  unfold raw
  rw [← left, ← right]
  exact direct

/-- The normalization exponent is common to every format over these sites. -/
private def point (hd : 0 < v.overhead (Finset.univ.map x)) :
    normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop) := by
  let d := (v.overhead (Finset.univ.map x))⁻¹
  have pos : 0 < d := inv_pos.mpr hd
  let w (A : Raw.{0} I ℂ) : ℝ≥0 :=
    ⟨raw v x A ^ d, Real.rpow_nonneg (nonneg v _ _) _⟩
  have le {A B : Raw.{0} I ℂ} (h : A.Restricts B) : w A ≤ w B :=
    NNReal.coe_le_coe.mp (Real.rpow_le_rpow (nonneg v _ _) (raw_mono v x h) pos.le)
  let φ : TensorClass.{0} I ℂ → ℝ≥0 := Quotient.lift w fun _ _ h =>
    le_antisymm (le h.1) (le h.2)
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · apply NNReal.eq
    change value v (sites x (fun _ => PEmpty)) 0 ^ d = 0
    rw [zero, Real.zero_rpow pos.ne']
  · apply NNReal.eq
    let L := sites x (fun _ => Unit)
    change value v L (fun _ => 1) ^ d = 1
    have h : v.ρ L (fun _ => 1) = 1 :=
      le_antisymm (v.le_one (L.pure_const _)) (v.one_le L (by
        intro he
        exact one_ne_zero (congrFun he (fun _ => ()))))
    rw [value, if_pos (by infer_instance), h, Real.one_rpow]
  · intro a b
    exact Quotient.inductionOn₂ a b fun A B => NNReal.eq (raw_add v x A B hd)
  · intro a b
    refine Quotient.inductionOn₂ a b (fun A B => NNReal.eq ?_)
    change raw v x (A.mul B) ^ d = raw v x A ^ d * raw v x B ^ d
    rw [raw_mul]
    exact Real.mul_rpow (nonneg v _ _) (nonneg v _ _)
  · intro a b
    exact Quotient.inductionOn₂ a b fun _ _ => le

omit [Nontrivial I] in
/-- Off-mask entries have a unique index. On the mask the product format
is exactly the shared-label layout on the image of the mask. -/
private lemma raw_mask (S : Finset I) (hs : S.Nonempty) :
    raw v x (Raw.maskDiagonal ℂ S (Fin 2)) = 2 ^ v.overhead (S.map x) := by
  let c := Finset.equivMap x S
  let e : (↥(S.map x) → Fin 2) ≃ (∀ i, MaskLeg S (Fin 2) i) :=
    { toFun := fun f i hi => f (c ⟨i, hi⟩)
      invFun := fun g j => g _ (c.symm j).property
      left_inv := fun f => funext fun j => congrArg f (c.apply_symm_apply j)
      right_inv := fun g => funext fun i => funext fun hi =>
        congrArg (fun u : S => g u.val u.property) (c.symm_apply_apply ⟨i, hi⟩) }
  have hv : value v (Flat.sh (S.map x) (Fin 2)) (shared _ _ ℂ) = 2 ^ v.overhead (S.map x) := by
    rw [value, if_pos (by infer_instance), v.sh_eq_exp]
    simp [bits_eq]
  rw [← hv]
  symm
  refine reindex v e (fun _ _ _ h i t => funext fun hi => h (c ⟨i, hi⟩) t) ?_
  intro f
  obtain ⟨j⟩ : Nonempty ↥(S.map x) := hs.map.to_subtype
  simp only [Raw.maskDiagonal, Crossing.basisTensor]
  rw [Finset.sum_eq_single (f j)]
  · have hall : (∀ i k, f i = f k) ↔ f = fun _ => f j :=
      ⟨fun h => funext fun i => h i j, fun h i k => (congrFun h i).trans (congrFun h k).symm⟩
    have h : f = (fun _ => f j) ↔ e f = e (fun _ => f j) := e.injective.eq_iff.symm
    unfold shared
    split
    · rename_i ha
      exact (if_pos ((hall.trans h).mp ha)).symm
    · rename_i ha
      exact (if_neg (mt (hall.trans h).mpr ha)).symm
  · intro a _ ha
    apply if_neg
    intro h
    change e f = e (fun _ => a) at h
    exact ha (congrFun (e.injective h) j).symm
  · simp

end PlaneSpectrum

open PlaneSpectrum

private theorem exists_planar_point {I : Type} [Fintype I] [Nontrivial I] (x : I ↪ Plane) :
    ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop),
      0 < meanWidth (Finset.univ.map x) Finset.univ_nonempty.map ∧
      ∀ (S : Finset I) (hS : S.Nonempty),
        Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal ℂ S (Fin 2))) : ℝ) =
          meanWidth (S.map x) hS.map /
            meanWidth (Finset.univ.map x) Finset.univ_nonempty.map := by
  let : WireGeometry.PriceGeometry := WireGeometry.PriceGeometry.assembled_sqrtCDS
  let : WireGeometry.MetricResults := WireGeometry.MetricResults.assembled_sqrtCDS
  let : BlockObstruction := BlockObstruction.assembled_sqrtCDS
  let : Flat.TPComplete := Flat.assemblyStepComplete
  obtain ⟨v, hv⟩ := Flat.Profile.exists_tight
  have hd : 0 < v.overhead (Finset.univ.map x) := hv.pos (by
    rw [Finset.card_map, Finset.card_univ]
    exact Fintype.one_lt_card)
  have widths (S : Finset I) (hS : S.Nonempty) :
      v.overhead (S.map x) = meanWidth (S.map x) hS.map := by
    rw [hv.overhead, Flat.width, dif_pos hS.map]
    rfl
  refine ⟨point v x hd, (widths _ Finset.univ_nonempty) ▸ hd, ?_⟩
  intro S hS
  change Real.logb 2 (raw v x (Raw.maskDiagonal ℂ S (Fin 2)) ^
    (v.overhead (Finset.univ.map x))⁻¹) = _
  rw [raw_mask v x S hS, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.logb_rpow (by norm_num) (by norm_num), widths S hS, widths _ Finset.univ_nonempty,
    div_eq_mul_inv]

end OAI.Combinatorics.Sunflower
end

/-! ## The sunflower bound for words and sets -/

section
-- module Solutions.OAIQ552.SpectralBooks_Crossing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Expanding a restriction of a power of a direct sum of wires

A wire is given by the sum of the coordinate basis tensors indexed by its possible
bit strings. Direct sum tags those basis tensors at every site, while tensor power
takes tuples of independently chosen basis tensors. We expand arbitrary local linear
images of these tensors into an ordinary sum of networks with the same output legs.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace Crossing

noncomputable section

variable {I : Type*} [Fintype I] {F : Type*} [CommSemiring F]

/-- Applying matrices to a sum of basis tensors sums the transformed pure tensors. -/
theorem restriction_basisTensor_iff {A B : I → Type*} [∀ i, Fintype (A i)]
    {S : Type*} [Fintype S] (term : S → ∀ i, A i) (X : (∀ i, B i) → F) :
    IsRestriction X (basisTensor term) ↔
      ∃ M : ∀ i, B i → A i → F, ∀ x, X x = ∑ s, ∏ i, M i (x i) (term s i) := by
  unfold IsRestriction basisTensor
  congr! 3 with M x
  simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_PolynomialOverhead
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Removing polynomial overheads from tensor-power inequalities -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology NNReal

/-- A uniformly bounded error between all natural multiples forces equality. -/
theorem eq_of_nat_mul_close {a b C : ℝ}
    (h : ∀ m : ℕ, |(m : ℝ) * (a - b)| ≤ C) : a = b := by
  by_contra hab
  obtain ⟨m, hm⟩ := exists_lt_nsmul (abs_pos.mpr (sub_ne_zero.mpr hab)) C
  rw [nsmul_eq_mul] at hm
  have hbound := h m
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at hbound
  exact hm.not_ge hbound

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_DimensionLaw
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Placement.instNontrivialSiteQ552
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Logarithmic dependence on wire dimension

Restricting a wire to fewer labels is monotone, and tensoring wires multiplies
the number of labels. Comparing powers with consecutive powers of two then
determines every positive-dimensional value from the binary wire.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Every nondecreasing wire price that adds on products of positive dimensions
equals its binary price times the logarithm of the dimension. -/
theorem dimension_price_eq_logb {p : ℕ → ℝ} (hmono : ∀ i j, 0 < i → i ≤ j → p i ≤ p j)
    (hone : p 1 = 0) (hmul : ∀ i j, 0 < i → 0 < j → p (i * j) = p i + p j)
    {q : ℕ} (hq : 0 < q) : p q = p 2 * Real.logb 2 q := by
  have hp (i : ℕ) (hi : 0 < i) (n : ℕ) : p (i ^ n) = n * p i := by
    induction n with
    | zero => simp [hone]
    | succ n ih => rw [pow_succ, hmul _ _ (pow_pos hi _) hi, ih, Nat.cast_succ, add_mul, one_mul]
  have hp2 : 0 ≤ p 2 := by simpa [hone] using hmono 1 2 (by decide) (by decide)
  have happrox (k : ℕ) : k * p q ≤ k * (p 2 * Real.logb 2 q) + p 2 ∧
      k * (p 2 * Real.logb 2 q) ≤ k * p q + p 2 := by
    let b := Nat.log 2 (q ^ k)
    have hlo : 2 ^ b ≤ q ^ k := Nat.pow_log_le_self _ (pow_pos hq _).ne'
    have hhi : q ^ k ≤ 2 ^ (b + 1) := (Nat.lt_pow_succ_log_self (by decide) _).le
    have hplo := hmono _ _ (pow_pos (by decide : 0 < 2) _) hlo
    have hphi := hmono _ _ (pow_pos hq _) hhi
    rw [hp _ (by decide) _, hp _ hq _] at hplo
    rw [hp _ hq _, hp _ (by decide) _, Nat.cast_add_one] at hphi
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (2 : ℝ) ^ b) (by exact_mod_cast hlo : (2 : ℝ)^b ≤ (q : ℝ)^k)
    have hu := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (q : ℝ)^k) (by exact_mod_cast hhi : (q : ℝ)^k ≤ (2 : ℝ)^(b+1))
    simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      Nat.cast_add_one, mul_one] at hl hu
    constructor <;> nlinarith only [hphi, hplo, mul_le_mul_of_nonneg_left hl hp2,
      mul_le_mul_of_nonneg_left hu hp2]
  apply eq_of_nat_mul_close (C := p 2)
  intro k
  rw [abs_le, mul_sub]
  obtain ⟨hu, hl⟩ := happrox k
  constructor <;> linarith

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_GaussianAbsolute
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Placement.instNontrivialSiteQ552
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Absolute first moment of the standard Gaussian -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Real Set

section

/-- The Gaussian normalization used for the mean width gives a segment of length two
when its endpoints are the two unit vectors on the real line. -/
theorem normalized_integral_abs_gaussianReal :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have hpos : (∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have hfull : (∫ x : ℝ, |x| * exp (-(1 / 2) * x ^ 2)) = 2 := by
    have h := integral_comp_abs (f := fun x : ℝ ↦ x * exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * exp (-(1 / 2) * |x| ^ 2)) =
      2 * ∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2) at h
    simpa only [sq_abs, hpos, mul_one] using h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert hfull using 1
  all_goals try with_reducible_and_instances rfl
  congr 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  congr 2
  ring

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_NatSpectralExponent
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Natural diagonal evaluations

Monotonicity on positive integer diagonals and multiplicativity force their
evaluation to be a single power, determined by the binary diagonal.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Real
open scoped NNReal

variable {A : Type*} [Semiring A] (v : A →* ℝ≥0)
  (hmono : ∀ {a b : ℕ}, 0 < a → a ≤ b → v (a : A) ≤ v (b : A))

include hmono in
theorem spectral_natCast_one_le (n : ℕ) (hn : 0 < n) : 1 ≤ v (n : A) := by
  simpa using hmono (a := 1) (b := n) (by decide) hn

include hmono in
private theorem spectral_natCast_logb_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    logb 2 (v (a : A)) ≤ logb 2 (v (b : A)) :=
  logb_le_logb_of_le (by norm_num)
    (by exact_mod_cast zero_lt_one.trans_le (spectral_natCast_one_le v hmono a ha))
    (by exact_mod_cast hmono ha hab)

include hmono in
/-- The logarithmic price of the `n`-diagonal is the binary price times
`log₂ n`. -/
theorem spectral_natCast_logb (n : ℕ) (hn : 0 < n) :
    logb 2 (v (n : A)) = logb 2 (v (2 : A)) * logb 2 n := by
  refine dimension_price_eq_logb (p := fun i => logb 2 (v (i : A)))
    (fun _ _ => spectral_natCast_logb_mono v hmono) (by simp) ?_ hn
  intro i j hi hj
  have hpos {k : ℕ} (hk : 0 < k) : (v (k : A) : ℝ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (spectral_natCast_one_le v hmono k hk)).ne'
  rw [Nat.cast_mul, map_mul, NNReal.coe_mul, logb_mul (hpos hi) (hpos hj)]

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_PriceSelection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Doubling via the normalized spectrum

The rank bound makes the space of normalized spectral points compact. On the
multiplicative monoid of nonzero tensors, taking logarithms gives additive
real-valued maps. The subsequent selection argument uses the restriction
expansion from strict comparison and the permutation-stretch estimate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section
open scoped NNReal

variable {A : Type*} [CommSemiring A] {res : A → A → Prop} {P : Submonoid A}

/-- The log price is nonnegative because every nonzero tensor restricts to the unit. -/
theorem one_le_spectral_value (f : normalizedSpectrum res) {t : A} (ht : res 1 t) :
    1 ≤ f.val t := by
  simpa only [f.property.2.1] using f.property.2.2.2.2 1 t ht

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_SiteSpectrum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite-party diagonal bounds and simultaneous extension constraints

Each coordinate tensor is a restriction of the full diagonal indexed by its
coordinate positions. Conversely a nonzero coefficient supplies a restriction
to the scalar unit. The resulting bounds give compactness for spectral
evaluations, which lets the old tensor prices in a site extension be prescribed
simultaneously once every finite list can be matched.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical NNReal
noncomputable section

section

namespace Crossing

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable {B : I → Type*} [∀ i, Fintype (B i)]

/-- A single nonzero coefficient makes the scalar unit a local linear image. -/
theorem unit_restricts_of_nonzero {T : (∀ i, B i) → K} (h : T ≠ 0) :
    IsRestriction (fun _ : I → PUnit ↦ (1 : K)) T := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, T a ≠ 0 := by
    by_contra! hn
    exact h (funext hn)
  let o : I := Classical.choice inferInstance
  let M (i : I) (_ : PUnit) (b : B i) : K :=
    (if b = a i then 1 else 0) * (if i = o then (T a)⁻¹ else 1)
  refine ⟨M, fun _ ↦ ?_⟩
  have hprod (b : ∀ i, B i) :
      (∏ i, M i PUnit.unit (b i)) = if b = a then (T a)⁻¹ else 0 := by
    simp only [M, Finset.prod_mul_distrib, Fintype.prod_boole, ← funext_iff]
    simp
  simp [hprod, mul_ite, ha]

end Crossing

namespace SiteTensor.Raw

universe v

/-- Conversely the multiplicative unit is a restriction of every nonzero tensor. -/
theorem one_restricts_of_nonzero {I : Type*} [Fintype I] [Nonempty I]
    {K : Type*} [Field K] (X : Raw.{v} I K) (h : X.coeff ≠ 0) :
    (one I K).Restricts X :=
  Crossing.unit_restricts_of_nonzero h

end SiteTensor.Raw

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_SiteTensor_Nonzero
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.spectralValue_add _root_.OAI.Combinatorics.Sunflower.spectralValue_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Nonzero tensors up to restriction -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

variable {I : Type u} [Fintype I] {K : Type w}

section Semiring

variable [CommSemiring K]

/-- A tensor represents zero precisely when every coefficient vanishes. -/
theorem ofRaw_eq_zero_iff (X : Raw.{v} I K) : ofRaw X = 0 ↔ X.coeff = 0 := by
  change ofRaw X = ofRaw (Raw.zero I K) ↔ _
  rw [ofRaw_eq_iff]
  constructor
  · rintro ⟨⟨M, hM⟩, _⟩
    funext x
    simpa [Raw.zero] using hM x
  · intro h
    constructor
    · refine ⟨fun _ _ _ => 0, fun x => ?_⟩
      simp [Raw.zero, h]
    · refine ⟨fun _ _ _ => 0, fun y => ?_⟩
      simp [Raw.zero, h]

instance instNontrivialTensorClassOfNonempty [Nonempty I] [Nontrivial K] : Nontrivial (TensorClass.{v} I K) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h' := (ofRaw_eq_zero_iff (Raw.one.{v} I K)).mp h
  exact one_ne_zero (congrFun h' (fun _ => PUnit.unit))

instance instNoZeroDivisorsTensorClassOfNonempty [Nonempty I] [NoZeroDivisors K] : NoZeroDivisors (TensorClass.{v} I K) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} := by
    induction a using Quotient.inductionOn with | h X =>
    induction b using Quotient.inductionOn with | h Y =>
    change ofRaw (X.mul Y) = 0 → ofRaw X = 0 ∨ ofRaw Y = 0
    simp only [ofRaw_eq_zero_iff]
    intro h
    by_cases hX : X.coeff = 0
    · exact Or.inl hX
    · apply Or.inr
      obtain ⟨x, hx⟩ : ∃ x, X.coeff x ≠ 0 := by
        by_contra! h0
        exact hX (funext h0)
      funext y
      exact (mul_eq_zero.mp (congrFun h (fun i => (x i, y i)))).resolve_left hx

end Semiring

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_RawLogPrice
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.spectralValue_add _root_.OAI.Combinatorics.Sunflower.spectralValue_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scaled logarithmic prices on finite-site tensor classes

A nonzero field tensor restricts to the scalar unit, so every normalized point takes
values in `{0} ∪ [1,∞)`. Lean's convention `log 0 = 0` therefore extends a log
price monotonically to the zero tensor.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped NNReal

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → _))

/-- The positivity needed when taking the logarithm of a nonzero tensor. -/
theorem one_le_raw_spectralValue (X : Raw.{v} I K) (h : X.coeff ≠ 0) :
    1 ≤ φ.val (ofRaw X) :=
  one_le_spectral_value φ (X.one_restricts_of_nonzero h)

/-- The zero tensor has price zero. -/
theorem rawLogPrice_zero (c : ℝ) (X : Raw.{v} I K) (h : X.coeff = 0) :
    rawLogPrice φ c X = 0 := by
  simp [rawLogPrice, (ofRaw_eq_zero_iff X).mpr h, φ.property.1]

/-- At a nonnegative scale every tensor has nonnegative price. -/
theorem rawLogPrice_nonneg {c : ℝ} (hc : 0 ≤ c) (X : Raw.{v} I K) :
    0 ≤ rawLogPrice φ c X := by
  by_cases h : X.coeff = 0
  · rw [rawLogPrice_zero φ c X h]
  · apply mul_nonneg hc (Real.logb_nonneg (by norm_num) _)
    exact_mod_cast one_le_raw_spectralValue φ X h

/-- Scaled log price respects the actual local-matrix restriction preorder,
including when a restriction annihilates the input. -/
theorem rawLogPrice_mono {c : ℝ} (hc : 0 ≤ c) {X Y : Raw.{v} I K}
    (h : X.Restricts Y) : rawLogPrice φ c X ≤ rawLogPrice φ c Y := by
  by_cases hX : X.coeff = 0
  · rw [rawLogPrice_zero φ c X hX]
    exact rawLogPrice_nonneg φ hc _
  · apply mul_le_mul_of_nonneg_left _ hc
    apply Real.logb_le_logb_of_le (by norm_num)
    · exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue φ X hX)
    · exact_mod_cast φ.property.2.2.2.2 (ofRaw X) (ofRaw Y) h

/-- Multiplicativity of a normalized point gives additivity of price on nonzero
tensor factors. -/
theorem rawLogPrice_mul (c : ℝ) (X Y : Raw.{v} I K)
    (hX : X.coeff ≠ 0) (hY : Y.coeff ≠ 0) :
    rawLogPrice φ c (X.mul Y) = rawLogPrice φ c X + rawLogPrice φ c Y := by
  have pos (T : Raw.{v} I K) (h : T.coeff ≠ 0) : (φ.val (ofRaw T) : ℝ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (one_le_raw_spectralValue φ T h)).ne'
  simp only [rawLogPrice, ofRaw_mul, φ.property.2.2.2.1, NNReal.coe_mul,
    Real.logb_mul (pos X hX) (pos Y hY), mul_add]

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_MaskDiagonalPrice
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Placement.instNontrivialSiteQ552
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prices of partial diagonals on a fixed set of sites

The same spectral point evaluates all the partial diagonals. Their positive
label dimensions form a monotone multiplicative family, so its entire
logarithmic price law is determined by the binary label.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

open scoped Classical NNReal

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

variable [Nonempty I]

/-- Increasing dimension gives a restriction comparison inside the fixed ambient format. -/
theorem maskDiagonalHom_mono (S : Finset I) (hS : S.Nonempty) : Monotone (maskDiagonalHom K S hS) :=
  fun _ _ h ↦ Raw.maskDiagonal_restricts_of_embedding S hS (Fin.castLEEmb h)

/-- Exact base-two price of a common label on a nonempty support. -/
theorem maskDiagonal_log_price
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))
    (S : Finset I) (hS : S.Nonempty) {q : ℕ} (hq : 0 < q) :
    Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K S (Fin q))) : ℝ) =
      Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K S (Fin 2))) : ℝ) * Real.logb 2 q := by
  let v := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (maskDiagonalHom K S hS)
  apply spectral_natCast_logb (A := ℕ) (v := v) _ q hq
  intro a b _ hab
  exact φ.property.2.2.2.2 _ _ (maskDiagonalHom_mono S hS hab)

omit [Nonempty I] in
/-- A partial diagonal on a nonempty support with at least one label is nonzero. -/
theorem Raw.maskDiagonal_ne_zero (S : Finset I) (hS : S.Nonempty)
    (α : Type) [Fintype α] [Nonempty α] : (Raw.maskDiagonal K S α).coeff ≠ 0 := by
  obtain ⟨i, hi⟩ := hS
  let a : α := Classical.choice inferInstance
  intro hzero
  have h := congrFun hzero (fun _ _ ↦ a)
  change (Raw.maskDiagonal K S α).coeff (fun _ _ ↦ a) = 0 at h
  exact one_ne_zero (by simpa only [Raw.maskDiagonal_coeff_at (K := K) S hi (fun _ _ ↦ a),
    implies_true, ite_true, if_true] using h)

omit [Nonempty I] in
/-- Deleting occurrences of the common label is a local restriction. -/
theorem Raw.maskDiagonal_restricts_of_subset {S T : Finset I} (h : S ⊆ T)
    (α : Type) [Fintype α] :
    (Raw.maskDiagonal K S α).Restricts (Raw.maskDiagonal K T α) := by
  let c (a : α) (i : I) (_ : i ∈ T) := a
  let : ∀ i, Fintype (MaskLeg T α i) := (Raw.maskDiagonal K T α).finiteLeg
  apply (Crossing.restriction_basisTensor_iff (F := K) (A := MaskLeg T α) (B := MaskLeg S α)
    c (Raw.maskDiagonal K S α).coeff).mpr
  refine ⟨fun i x y ↦ if x = (fun hi ↦ y (h hi)) then 1 else 0, fun x ↦ ?_⟩
  simp only [Raw.maskDiagonal, Crossing.basisTensor, Fintype.prod_boole, c, funext_iff]

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))

theorem rawLogPrice_maskDiagonal (c : ℝ) (S : Finset I) (hS : S.Nonempty) {q : ℕ} (hq : 0 < q) :
    rawLogPrice φ c (Raw.maskDiagonal K S (Fin q)) = maskDiagonalPrice φ c S * Real.logb 2 q := by
  unfold maskDiagonalPrice rawLogPrice
  rw [maskDiagonal_log_price φ S hS hq, mul_assoc]

theorem maskDiagonalPrice_mono {c : ℝ} (hc : 0 ≤ c) : Monotone (maskDiagonalPrice φ c) :=
  fun _ _ h ↦ rawLogPrice_mono φ hc (Raw.maskDiagonal_restricts_of_subset h (Fin 2))

omit [DecidableEq I] in
theorem maskDiagonalPrice_nonneg {c : ℝ} (hc : 0 ≤ c) (S : Finset I) :
    0 ≤ maskDiagonalPrice φ c S := rawLogPrice_nonneg φ hc _

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_Width
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mean width of a finite Euclidean configuration

We use the Gaussian normalization of the manuscript. The first variation when a
site leaves the origin is an integral over the directions supported at the origin.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_support (S : Finset E) (hS : S.Nonempty) :
    Integrable (support S hS) (stdGaussian E) := by
  have heq : support S hS = S.sup' hS (fun x u ↦ ⟪u, x⟫) := by
    funext u
    exact (Finset.sup'_apply hS (fun (x u : E) ↦ ⟪u, x⟫) u).symm
  rw [heq]
  refine Finset.sup'_induction hS _ (p := fun f : E → ℝ ↦ Integrable f (stdGaussian E))
    (fun _ hf _ hg ↦ hf.sup hg) (fun x _ ↦ ?_)
  exact (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const x

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_MinkowskiSupport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Support functions of Minkowski sums and continuity of Gaussian mean width -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Metric Filter
open scoped RealInnerProductSpace Pointwise Classical

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support functions add under Minkowski addition of finite configurations. -/
theorem support_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) (u : E) :
    support (S + T) (hS.add hT) u = support S hS u + support T hT u := by
  unfold support
  apply le_antisymm
  · apply Finset.sup'_le
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    rw [inner_add_right]
    exact add_le_add (S.le_sup' (fun v ↦ ⟪u, v⟫) hx) (T.le_sup' (fun v ↦ ⟪u, v⟫) hy)
  · obtain ⟨x, hx, ex⟩ := Finset.exists_mem_eq_sup' hS (fun v ↦ ⟪u, v⟫)
    obtain ⟨y, hy, ey⟩ := Finset.exists_mem_eq_sup' hT (fun v ↦ ⟪u, v⟫)
    rw [ex, ey, ← inner_add_right]
    exact (S + T).le_sup' (fun v ↦ ⟪u, v⟫) (Finset.add_mem_add hx hy)

/-- Adjoining sites in the convex hull preserves the support function. -/
theorem support_union_of_subset_convexHull {S T : Finset E} (hS : S.Nonempty)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) (u : E) :
    support (S ∪ T) (hS.mono Finset.subset_union_left) u = support S hS u := by
  have hc : Convex ℝ {v : E | ⟪u, v⟫ ≤ support S hS u} :=
    convex_halfSpace_le (innerSL ℝ u).toLinearMap.isLinear _
  have hbound : (S : Set E) ⊆ {v : E | ⟪u, v⟫ ≤ support S hS u} :=
    fun _ hx ↦ Finset.le_sup' (fun w : E ↦ ⟪u, w⟫) hx
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hbound h
    · exact convexHull_min hbound hc (hT h)
  · apply Finset.sup'_le
    intro x hx
    exact Finset.le_sup' _ (Finset.mem_union_left T hx)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Adjoining finitely many points in the convex hull preserves mean width. -/
theorem meanWidth_union_of_subset_convexHull {S T : Finset E} (hS : S.Nonempty)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) :
    meanWidth (S ∪ T) (hS.mono Finset.subset_union_left) = meanWidth S hS := by
  simp only [meanWidth, funext (support_union_of_subset_convexHull hS hT)]

theorem meanWidth_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    meanWidth (S + T) (hS.add hT) = meanWidth S hS + meanWidth T hT := by
  simp only [meanWidth, support_add S T hS hT, integral_add (integrable_support S hS) (integrable_support T hT),
    mul_add]

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_SiteTensor_DiagonalRaw
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.spectralValue_add _root_.OAI.Combinatorics.Sunflower.spectralValue_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_add _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_eq_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_le_iff _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_one _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal tensors and their direct sums -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor.Raw

universe v
variable (I K : Type*) [Fintype I] [CommSemiring K]

/-- The common-label diagonal only depends on the label type up to equivalence. -/
theorem diagonal_equiv {α β : Type v} [Fintype α] [Fintype β] (e : α ≃ β) :
    (diagonal I K α).Equivalent (diagonal I K β) := by
  classical
  apply reindex_equivalent (fun _ => e)
  intro (x : I → α)
  simp only [diagonal]
  refine Fintype.sum_equiv e _ _ fun a => ?_
  have h : (fun i => e (x i)) = (fun _ => e a) ↔ x = (fun _ => a) := by
    simp [funext_iff]
  congr! 1
  exact h.symm

/-- The empty diagonal is the zero tensor. -/
theorem diagonal_empty_equivalent :
    (diagonal I K PEmpty.{v + 1}).Equivalent (zero I K) := by
  classical
  apply reindex_equivalent (fun _ => Equiv.refl _)
  intro x
  simp [diagonal]

/-- The one-label diagonal is the scalar unit. -/
theorem diagonal_unit_equivalent :
    (diagonal I K PUnit.{v + 1}).Equivalent (one I K) := by
  classical
  apply reindex_equivalent (X := diagonal I K _) (Y := one I K) (fun _ => Equiv.refl _)
  intro (x : I → PUnit.{v + 1})
  simp [diagonal, one, Subsingleton.elim x (fun _ => PUnit.unit)]

private theorem push_constant_labels (α : Type v) [Fintype α] {Y : Type*}
    (f : (I → α) → Y) (y : Y) :
    pushCoeff f (diagonal I K α).coeff y =
      ∑ a : α, if f (fun _ => a) = y then 1 else 0 := by
  classical
  let c (a : α) : I → α := fun _ => a
  have hc : (diagonal I K α).coeff = pushCoeff c (fun _ => 1) := by
    funext x
    apply Finset.sum_congr rfl
    intro a _
    change (if x = c a then (1 : K) else 0) = (if c a = x then 1 else 0)
    congr! 1
    exact eq_comm
  rw [hc, pushCoeff_comp]
  rfl

/-- A direct sum of diagonals has all the labels of the disjoint union. -/
theorem diagonal_sum_equivalent (α β : Type v) [Fintype α] [Fintype β] :
    ((diagonal I K α).add (diagonal I K β)).Equivalent (diagonal I K (α ⊕ β)) := by
  classical
  apply reindex_equivalent (X := (diagonal I K α).add (diagonal I K β))
    (Y := diagonal I K (α ⊕ β)) (fun _ => Equiv.refl _)
  intro (x : I → α ⊕ β)
  let f (y : I → α) (i : I) : α ⊕ β := Sum.inl (y i)
  let g (y : I → β) (i : I) : α ⊕ β := Sum.inr (y i)
  change pushCoeff f (diagonal I K α).coeff x +
    pushCoeff g (diagonal I K β).coeff x = (diagonal I K (α ⊕ β)).coeff x
  rw [push_constant_labels I K α, push_constant_labels I K β]
  simp only [diagonal, Fintype.sum_sum_type]
  apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro a _ <;>
    congr! 1 <;> exact eq_comm

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_SiteTensor_Diagonal
attribute [-instance] _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNoZeroDivisorsTensorClassOfNonempty _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.instNontrivialTensorClassOfNonempty
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.spectralValue_add _root_.OAI.Combinatorics.Sunflower.spectralValue_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Natural numbers in the tensor semiring -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v
variable (I K : Type*) [Fintype I] [Nonempty I] [CommSemiring K]

/-- A natural number in the tensor semiring is the class of the common-label
diagonal of that size. -/
@[simp] theorem ofRaw_diagonal_eq_natCast (α : Type v) [Fintype α] :
    ofRaw (Raw.diagonal I K α) = (Fintype.card α : TensorClass.{v} I K) := by
  classical
  refine Fintype.induction_empty_option (P := fun β _ =>
    ofRaw (Raw.diagonal I K β) = (Fintype.card β : TensorClass.{v} I K)) ?_ ?_ ?_ α
  · intro β γ _ e ih
    let := Fintype.ofEquiv γ e.symm
    rw [← Fintype.card_congr e, ← ih]
    exact ofRaw_eq_iff.mpr (Raw.diagonal_equiv I K e.symm)
  · rw [Fintype.card_pempty, Nat.cast_zero, ← ofRaw_zero]
    exact ofRaw_eq_iff.mpr (Raw.diagonal_empty_equivalent I K)
  · intro β _ ih
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one, ← ih, ← ofRaw_one]
    have h := Raw.diagonal_equiv I K (Equiv.optionEquivSumPUnit.{v} β)
    rw [ofRaw_eq_iff.mpr h, ← ofRaw_eq_iff.mpr (Raw.diagonal_sum_equivalent I K β PUnit.{v + 1}),
      ofRaw_add, ofRaw_eq_iff.mpr (Raw.diagonal_unit_equivalent I K)]

@[simp] theorem ofRaw_diagonal_fin_eq_natCast (n : ℕ) :
    ofRaw (Raw.diagonal I K (Fin n)) = (n : TensorClass.{0} I K) := by
  simpa only [Fintype.card_fin] using ofRaw_diagonal_eq_natCast I K (Fin n)

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_PlacedSpectralWires
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix multiplication wires at an injective placement

All three edge prices and the full diagonal price are evaluated at the same
three-site spectral point. This converts the binary metric-price law of a
spectral space into wire evaluations in every positive dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical NNReal
noncomputable section

section

open SiteTensor

/-- When every site is occupied, the masked diagonal is the full diagonal. -/
theorem SiteTensor.ofRaw_maskDiagonal_univ {I F : Type*} [Fintype I] [Field F]
    (α : Type) [Fintype α] :
    ofRaw (Raw.maskDiagonal F (Finset.univ : Finset I) α) = ofRaw (Raw.diagonal I F α) := by
  let e (i : I) : MaskLeg Finset.univ α i ≃ α :=
    { toFun := fun g => g (Finset.mem_univ i)
      invFun := fun a _ => a
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  simp only [Raw.maskDiagonal, Crossing.basisTensor, Raw.diagonal]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  apply propext
  constructor
  · rintro rfl
    rfl
  · exact fun h => funext (fun i => funext (fun _ => congrFun h i))

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_TriangleWidth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gaussian mean width of segments and triangles -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem normalized_integral_abs_inner (x : E) :
    Real.sqrt (2 * Real.pi) * ∫ u, |⟪u, x⟫| ∂(stdGaussian E) = 2 * ‖x‖ := by
  let L := innerSL ℝ x
  have hmap : (stdGaussian E).map L = (gaussianReal 0 1).map (‖x‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, gaussianReal_map_const_mul,
      integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    simp [L, Real.toNNReal_of_nonneg (sq_nonneg ‖x‖)]
  have hi : (∫ u, |⟪u, x⟫| ∂(stdGaussian E)) =
      ‖x‖ * ∫ t : ℝ, |t| ∂(gaussianReal 0 1) := by
    calc
      _ = ∫ t : ℝ, |t| ∂((stdGaussian E).map L) := by
        rw [integral_map L.continuous.aemeasurable (by fun_prop)]
        simp only [L, innerSL_apply_apply, real_inner_comm x]
      _ = ∫ t : ℝ, |‖x‖ * t| ∂(gaussianReal 0 1) := by
        rw [hmap, integral_map (by fun_prop) (by fun_prop)]
      _ = _ := by simp [abs_mul, integral_const_mul]
  rw [hi, mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]

private theorem twice_range_of_three (a b c : ℝ) :
    2 * (max a (max b c) + max (-a) (max (-b) (-c))) =
      |a - b| + |b - c| + |c - a| := by
  grind [abs_eq_max_neg]

private theorem integral_precomp_neg (f : E → ℝ) (hf : AEStronglyMeasurable f (stdGaussian E)) :
    (∫ u, f (-u) ∂(stdGaussian E)) = ∫ u, f u ∂(stdGaussian E) := by
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have he := stdGaussian_map e
  calc
    _ = ∫ u, f u ∂((stdGaussian E).map e) :=
      (integral_map e.continuous.aemeasurable (by simpa only [he] using hf)).symm
    _ = _ := by rw [he]

/-- The Gaussian mean width of three vertices equals their half-perimeter, allowing
repeated or collinear vertices. -/
theorem meanWidth_triangle [DecidableEq E] (a b c : E) :
    meanWidth {a, b, c} (Finset.insert_nonempty _ _) =
      (dist a b + dist b c + dist c a) / 2 := by
  let f (u : E) := max ⟪u, a⟫ (max ⟪u, b⟫ ⟪u, c⟫)
  have hproj (v : E) : Integrable (fun u : E ↦ ⟪u, v⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const v
  have hf : Integrable f (stdGaussian E) := (hproj a).sup ((hproj b).sup (hproj c))
  have hf' : Integrable (fun u ↦ f (-u)) (stdGaussian E) := by
    simp only [f, inner_neg_left]
    exact (hproj a).neg.sup ((hproj b).neg.sup (hproj c).neg)
  have hwidth (u : E) :
      2 * (f u + f (-u)) = |⟪u, a - b⟫| + |⟪u, b - c⟫| + |⟪u, c - a⟫| := by
    simpa only [f, inner_neg_left, inner_sub_right] using
      twice_range_of_three ⟪u, a⟫ ⟪u, b⟫ ⟪u, c⟫
  have heq := congrArg (fun g : E → ℝ ↦ ∫ u, g u ∂(stdGaussian E)) (funext hwidth)
  rw [integral_const_mul, integral_add hf hf', integral_precomp_neg f hf.aestronglyMeasurable,
    integral_add ((hproj (a - b)).abs.fun_add (hproj (b - c)).abs) (hproj (c - a)).abs,
    integral_add (hproj (a - b)).abs (hproj (b - c)).abs] at heq
  have hs : support {a, b, c} (Finset.insert_nonempty _ _) = f := by
    funext u
    simp only [support, Finset.sup'_insert (Finset.insert_nonempty _ _),
      Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton, f]
  unfold meanWidth
  rw [hs]
  simp only [dist_eq_norm]
  linarith only [congrArg (Real.sqrt (2 * Real.pi) * ·) heq,
    normalized_integral_abs_inner (a - b), normalized_integral_abs_inner (b - c),
    normalized_integral_abs_inner (c - a)]

/-- A segment has normalized mean width equal to its length. -/
theorem meanWidth_pair [DecidableEq E] (a b : E) :
    meanWidth {a, b} (Finset.insert_nonempty _ _) = dist a b := by
  simpa [dist_comm b a] using meanWidth_triangle a b b

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sunflowers in set families and in word families -/

namespace OAI
namespace Combinatorics
namespace Sunflower

variable {ι I α β : Type*}

theorem WordAdmissible.isConstant_of_repeat {w : ι → I → β} (h : WordAdmissible w)
    {i j : ι} (hne : i ≠ j) (hw : w i = w j) : IsConstant w := by
  intro a b
  funext c
  rcases h c with hc | hc
  · exact hc a b
  · exact (hne (hc (congrFun hw c))).elim

theorem WordAdmissible.injective_of_not_isConstant {w : ι → I → β}
    (h : WordAdmissible w) (hn : ¬ IsConstant w) : Function.Injective w := by
  intro i j heq
  by_contra hne
  exact hn (h.isConstant_of_repeat hne heq)

theorem hasSunflower_of_indexed [DecidableEq α] {r : ℕ} {F : Finset (Finset α)}
    {w : Fin r → Finset α} (hmem : ∀ i, w i ∈ F) (hinj : Function.Injective w)
    {K : Finset α} (hcore : ∀ i j, i ≠ j → w i ∩ w j = K) : HasSunflower r F := by
  let e : Fin r ↪ Finset α := ⟨w, hinj⟩
  refine ⟨Finset.univ.map e, ?_, by simp, K, ?_⟩
  · intro A hA
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hA
    exact hmem i
  · intro A hA B hB hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hB
    exact hcore i j (fun heq => hne (congrArg e heq))

/-- A zero-uniform family of distinct finite sets has at most one member. -/
theorem zero_uniform_card_le_one {F : Finset (Finset α)} (hF : ∀ A ∈ F, A.card = 0) :
    F.card ≤ 1 :=
  Finset.card_le_one.mpr fun A hA B hB =>
    (Finset.card_eq_zero.mp (hF A hA)).trans (Finset.card_eq_zero.mp (hF B hB)).symm

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Binary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pair names for the binary equality filter

For a nonzero direction, eliminate one pivot coordinate by adding a multiple of the
direction. Deleting this coordinate then names the coset of the two-element subgroup.
-/

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Binary

theorem pairName_eq_iff {b : ℕ} (p : Direction (b + 1)) (x y : Word (b + 1)) :
    pairName p x = pairName p y ↔ x = y ∨ p.val = x + y := by
  constructor
  · intro he
    have hn (i) : x i + x (pivot p) * p.val i = y i + y (pivot p) * p.val i := by
      rcases (pivot p).eq_self_or_eq_succAbove i with rfl | ⟨j, rfl⟩
      · rw [pivot_bit]
        exact (show ∀ a b : ZMod 2, a + a * 1 = b + b * 1 by decide) _ _
      · exact congrFun he j
    by_cases hs : x (pivot p) = y (pivot p)
    · exact Or.inl (funext fun i => add_right_cancel ((hs ▸ hn i) : _))
    · exact Or.inr (funext fun i =>
        (show ∀ a b c d e : ZMod 2, a ≠ b → c + a * e = d + b * e → e = c + d by decide)
          _ _ _ _ _ hs (hn i))
  · rintro (rfl | he)
    · rfl
    · have hp : 1 = x (pivot p) + y (pivot p) := (pivot_bit p).symm.trans (congrFun he _)
      funext i
      simp only [pairName, he, Pi.add_apply]
      exact (show ∀ a b c d : ZMod 2, 1 = a + b →
        c + a * (c + d) = d + b * (c + d) by decide) _ _ _ _ hp

end Binary
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_BroadcastCode
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Binary.instNonemptyDirectionHAddNatOfNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite codes for broadcasting a common label -/

namespace OAI
namespace Combinatorics
namespace Sunflower

namespace BroadcastCode

private theorem exists_constant_embedding {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty β] {N : ℕ} (f : α → β)
    (h : Fintype.card β * N ≤ Fintype.card α) :
    ∃ e : Fin N ↪ α, ∀ x y, f (e x) = f (e y) := by
  classical
  obtain ⟨v, hv⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f h
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin N) (by simpa using hv)
  have hf (x : Fin N) : f (e x) = v := by
    simpa using he (Set.mem_range_self x)
  exact ⟨e, fun x y => (hf x).trans (hf y).symm⟩

private theorem dot_le {m q : ℕ} (a b : Fin m → Fin q) :
    dot a b ≤ m * (q - 1) ^ 2 := by
  have hab (j : Fin m) : (a j : ℕ) * (b j : ℕ) ≤ (q - 1) ^ 2 := by
    have ha := (a j).isLt
    have hb := (b j).isLt
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  calc
    _ ≤ ∑ _j : Fin m, (q - 1) ^ 2 := Finset.sum_le_sum fun j _ => hab j
    _ = _ := by simp

/-- Squared norms and inner products take at most `1 + m * (q-1)^2`
values each. The product bound guarantees enough labels even when both are
prescribed by a common fiber. -/
theorem nonempty_of_card {m q N : ℕ}
    (h : (1 + m * (q - 1) ^ 2) ^ 2 * N ≤ q ^ m) :
    Nonempty (BroadcastCode m q N) := by
  let B := 1 + m * (q - 1) ^ 2
  have hB : 0 < B := by dsimp [B]; omega
  let : NeZero B := ⟨Nat.ne_of_gt hB⟩
  let val (a b : Fin m → Fin q) : Fin B := ⟨dot a b, by
    have := dot_le a b
    dsimp [B]
    omega⟩
  let radius (b : Fin m → Fin q) := val b b
  have h₂ : Fintype.card (Fin B × Fin B) * N ≤ Fintype.card (Fin m → Fin q) := by
    simpa [B, pow_two] using h
  obtain ⟨H, hH⟩ := exists_constant_embedding
    (fun b : Fin m → Fin q => (radius b, radius b)) h₂
  have hV (x : Fin N) := exists_constant_embedding
    (fun b : Fin m → Fin q => (radius b, val (H x) b)) h₂
  choose V hV using hV
  refine ⟨⟨H, V, ?_, ?_, ?_⟩⟩
  · intro x y
    simpa [radius, val, dot, pow_two] using
      congrArg (fun z : Fin B × Fin B => z.1.val) (hH x y)
  · intro x y z
    simpa [radius, val, dot, pow_two] using
      congrArg (fun p : Fin B × Fin B => p.1.val) (hV x y z)
  · intro x y z
    exact congrArg (fun p : Fin B × Fin B => p.2.val) (hV x y z)

end BroadcastCode
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_BroadcastParameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameter bounds for broadcasting a shared label

For the qualitative sunflower theorem, the broadcast slope may exceed one by
any prescribed positive amount.  Fix the box dimension `h + 6` in advance,
then increase its side length with the number of bits.  This gives slope
`1 + 6 / h` with an additive constant independent of the alphabet.
-/

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace BroadcastParameters

theorem modulus_pos (h b sites : ℕ) : 0 < modulus h b sites := by
  unfold modulus
  positivity

theorem side_pos (h b : ℕ) : 0 < side h b := by
  unfold side
  positivity

theorem modulus_pow_dim (h b sites : ℕ) :
    modulus h b sites ^ dim h = 2 ^ bits h b sites := by
  rw [modulus, bits, pow_mul]

theorem no_wrap (h b sites : ℕ) :
    sites * (side h b - 1) < modulus h b sites := by
  rw [modulus, pow_add, mul_comm (2 ^ depth h b)]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le (side h b) 1))
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := sites)) (side_pos h b))

private theorem box_bucket_bound (h b : ℕ) :
    1 + dim h * (side h b - 1)^2 ≤ (side h b)^3 := by
  let m := dim h
  let q := side h b
  have hmq : m + 1 ≤ q := by
    have hmd : m ≤ depth h b :=
      (Nat.le_add_left m (b / h)).trans (Nat.le_add_right _ 2)
    have hd := Nat.lt_two_pow_self (n := depth h b)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hmd hd)
  have hq : 0 < q := side_pos h b
  have sq : 1 ≤ q^2 := Nat.succ_le_of_lt (pow_pos hq 2)
  calc
    1 + m * (q - 1)^2 ≤ q^2 + m * q^2 := by
      gcongr
      exact Nat.sub_le _ _
    _ = (m + 1) * q^2 := by ring
    _ ≤ q * q^2 := Nat.mul_le_mul_right _ hmq
    _ = q^3 := by ring

theorem code_capacity {h : ℕ} (hh : 0 < h) (b : ℕ) :
    (1 + dim h * (side h b - 1)^2)^2 * 2^b ≤ side h b ^ dim h := by
  have hb : b ≤ depth h b * h := by
    have hr := Nat.mod_lt b hh
    have hdiv := Nat.div_add_mod b h
    unfold depth
    rw [Nat.add_mul, Nat.add_mul, mul_comm (b / h)]
    omega
  have hcap : 2^b ≤ side h b ^ h := by
    rw [side, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hb
  calc
    _ ≤ ((side h b)^3)^2 * side h b ^ h := by
      gcongr
      exact box_bucket_bound h b
    _ = side h b ^ (h + 6) := by rw [← pow_mul, pow_add, mul_comm]

/-- A size bound on the exponent of the diagonal resource. The overhead is
independent of the bit length once the slope parameter and sites are fixed. -/
theorem bits_le {h : ℕ} (hh : 0 < h) (b sites : ℕ) :
    (bits h b sites : ℝ) ≤ (1 + 6 / (h : ℝ)) * b +
      (dim h : ℝ) * ((dim h : ℝ) + 2 + sites) := by
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have hdiv : ((b / h : ℕ) : ℝ) ≤ b / h := Nat.cast_div_le
  unfold bits depth
  push_cast
  calc
    _ ≤ ((b : ℝ) / h + dim h + 2 + sites) * dim h := by gcongr
    _ = _ := by
      unfold dim
      push_cast
      field_simp
      ring

end BroadcastParameters
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Tensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coefficient calculus for simultaneous local maps

A local matrix is indexed by its output basis followed by its input basis.
The coefficient formulas retain the matrices, which allows each site to choose
its matrix as a function of a control.
-/

open scoped BigOperators Classical
open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower

noncomputable section

variable {S K : Type*} [Fintype S]
variable {A B C D : S → Type*}

/-- Expand a tensor given as a sum of coordinate basis tensors before applying local matrices. -/
theorem contract_basisTensor [CommSemiring K] [∀ i, Fintype (A i)]
    {L : Type*} [Fintype L] (M : ∀ i, B i → A i → K) (f : L → ∀ i, A i) (x : ∀ i, B i) :
    contract M (Crossing.basisTensor f) x =
      ∑ l, ∏ i, M i (x i) (f l i) := by
  unfold contract Crossing.basisTensor
  simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- A common label is summed once, also when only a subset of the sites holds it. -/
theorem contract_maskDiagonal [Field K] (P : Finset S) (L : Type) [Fintype L]
    (M : ∀ i, B i → (Raw.maskDiagonal K P L).Leg i → K) (x : ∀ i, B i) :
    contract M (Raw.maskDiagonal K P L).coeff x =
      ∑ l : L, ∏ i, M i (x i) (fun _ => l) :=
  contract_basisTensor M (fun (l : L) _ _ => l) x

/-- Independent resources transform under the Kronecker products of their local matrices. -/
theorem contract_mul [CommSemiring K] [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
    (M : ∀ i, B i → A i → K) (N : ∀ i, D i → C i → K)
    (T : (∀ i, A i) → K) (U : (∀ i, C i) → K) (x : ∀ i, B i × D i) :
    contract (fun i (v : B i × D i) (a : A i × C i) => M i v.1 a.1 * N i v.2 a.2)
        (fun a => T (fun i => (a i).1) * U (fun i => (a i).2)) x =
      contract M T (fun i => (x i).1) * contract N U (fun i => (x i).2) := by
  unfold contract
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow S A C) _ _ fun a => ?_
  simp only [Finset.prod_mul_distrib]
  ac_rfl

/-- Map each diagonal block into the same target and add its image. -/
theorem contract_addBlocks [CommSemiring K] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (M : ∀ i, C i → A i → K) (N : ∀ i, C i → B i → K)
    (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) :
    contract (fun i c => Sum.elim (M i c) (N i c)) (sumCoeff T U) =
      contract M T + contract N U := by
  funext x
  simp only [contract, sumCoeff, add_mul, Finset.sum_add_distrib, sum_pushCoeff_mul,
    Pi.add_apply, Sum.elim_inl, Sum.elim_inr]

/-- Multiplying a single site's matrix by a scalar scales the output. -/
theorem contract_scaleAt [CommSemiring K] [∀ i, Fintype (A i)]
    (j : S) (z : K) (M : ∀ i, B i → A i → K) (T : (∀ i, A i) → K) (x : ∀ i, B i) :
    contract (fun i b a => (if i = j then z else 1) * M i b a) T x = z * contract M T x := by
  simp only [contract, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
    ite_true, if_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

/-- Subtract the second block by changing the sign at one site. -/
theorem contract_subBlocks [CommRing K] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (j : S) (M : ∀ i, C i → A i → K) (N : ∀ i, C i → B i → K)
    (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) (x : ∀ i, C i) :
    contract (fun i c => Sum.elim (M i c) (fun b => (if i = j then -1 else 1) * N i c b))
        (sumCoeff T U) x =
      contract M T x - contract N U x := by
  rw [contract_addBlocks, Pi.add_apply, contract_scaleAt]
  ring

end

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Control
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A local matrix may be chosen by a symbol at the same site. A symbol carried
as a basis index can itself select such a matrix while being retained. -/

open scoped BigOperators Classical
open OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Control

noncomputable section

variable {I : Type*} {C D A B E : I → Type*}

/-- Only the selected rows influence an output coefficient. -/
theorem eval_congr_at [Fintype I] [∀ i, Fintype (A i)]
    {M : Map C A B} {N : Map D A B} {c : ∀ i, C i} {d : ∀ i, D i}
    (X : (∀ i, A i) → ℂ) {b : ∀ i, B i}
    (h : ∀ i a, M i (c i) (b i) a = N i (d i) (b i) a) :
    eval M c X b = eval N d X b := by
  simp only [eval, contract, h]

/-- A block diagonal matrix acts on each slice with precisely its own controls.
The input tensor may correlate the retained labels with the auxiliary indices. -/
theorem eval_retainMap [Fintype I] [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
    (M : Map (fun i => D i × C i) A B) (d : ∀ i, D i)
    (X : (∀ i, C i × A i) → ℂ) (y : ∀ i, C i × B i) :
    eval (retainMap M) d X y =
      eval M (fun i => (d i, (y i).1))
        (fun a => X (fun i => ((y i).1, a i))) (fun i => (y i).2) := by
  classical
  change (∑ x, X x * ∏ i, (if (x i).1 = (y i).1 then M i (d i, (y i).1) (y i).2 (x i).2 else 0)) = _
  let e := Equiv.arrowProdEquivProdArrow I C A
  calc
    _ = ∑ p : (∀ i, C i) × (∀ i, A i),
        X (fun i => (p.1 i,p.2 i)) *
          ∏ i, (if p.1 i = (y i).1 then M i (d i,(y i).1) (y i).2 (p.2 i) else 0) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [Fintype.prod_ite_zero, ← funext_iff, mul_ite, mul_zero]
      simp [eval, contract]

theorem eval_prodMap [Fintype I] {A' B' : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (A' i)]
    (M : Map C A B) (N : Map C A' B') (c : ∀ i, C i)
    (X : (∀ i, A i) → ℂ) (Y : (∀ i, A' i) → ℂ) (b : ∀ i, B i × B' i) :
    eval (prodMap M N) c (fun a => X (fun i => (a i).1) * Y (fun i => (a i).2)) b =
      eval M c X (fun i => (b i).1) * eval N c Y (fun i => (b i).2) :=
  contract_mul (fun i => M i (c i)) (fun i => N i (c i)) X Y b

theorem eval_diffMap [Fintype I] {A' : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (A' i)]
    (j : I) (M : Map C A B) (N : Map C A' B) (c : ∀ i, C i)
    (X : (∀ i, A i) → ℂ) (Y : (∀ i, A' i) → ℂ) (b : ∀ i, B i) :
    eval (diffMap j M N) c (sumCoeff X Y) b = eval M c X b - eval N c Y b :=
  contract_subBlocks j (fun i => M i (c i)) (fun i => N i (c i)) X Y b

end
end Control
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Fourier
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.spectralValue_add _root_.OAI.Combinatorics.Sunflower.spectralValue_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Character matrices for a shared-label resource

A mask diagonal with the character group as labels implements a zero-sum
constraint. Each matrix can depend on a local control and a local output index.
-/

namespace OAI
namespace Combinatorics
namespace Sunflower

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped BigOperators Classical

noncomputable section

variable {I : Type*} [Fintype I]

/-- Contracting matrices with a partial diagonal only sums over its shared label. -/
theorem maskDiagonal_apply {α : Type} [Fintype α] (K : Finset I)
    (M : ∀ i, MaskLeg K α i → ℂ) :
    (∑ a : ∀ i, (Raw.maskDiagonal ℂ K α).Leg i,
      (Raw.maskDiagonal ℂ K α).coeff a * ∏ i, M i (a i)) =
      ∑ t : α, ∏ i, M i (fun _ ↦ t) :=
  contract_maskDiagonal (K := ℂ) (B := fun _ ↦ Unit) K α (fun i _ ↦ M i) (fun _ ↦ ())

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {C B : I → Type*}

omit [Fintype Γ] in
private theorem char_sum {ι : Type*} (s : Finset ι) (f : ι → Γ) (χ : AddChar Γ ℂ) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]

/-- Fourier contraction implements the indicator that the sum of the local
contributions in the mask vanishes. -/
theorem fourierMatrix_apply (K : Finset I) (i₀ : I) (phase : ∀ i, C i → B i → Γ)
    (c : ∀ i, C i) (x : ∀ i, B i) :
    (∑ a : ∀ i, (Raw.maskDiagonal ℂ K (AddChar Γ ℂ)).Leg i,
      (Raw.maskDiagonal ℂ K (AddChar Γ ℂ)).coeff a *
        ∏ i, fourierMatrix K i₀ phase i (c i) (x i) (a i)) =
      if (∑ i ∈ K, phase i (c i) (x i)) = 0 then (1 : ℂ) else 0 := by
  classical
  rw [maskDiagonal_apply]
  have hterm (χ : AddChar Γ ℂ) :
      (∏ i, fourierMatrix K i₀ phase i (c i) (x i) (fun _ ↦ χ)) =
        (Fintype.card Γ : ℂ)⁻¹ * χ (∑ i ∈ K, phase i (c i) (x i)) := by
    simp only [fourierMatrix, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
      ite_true, if_true, char_sum]
    congr 1
    simp [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [hterm]
  rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
  split_ifs <;> simp [Fintype.card_ne_zero]

/-- The controlled-map form used for composing the zero-sum predicate with
other restrictions. -/
theorem eval_fourierMatrix (K : Finset I) (i₀ : I) (phase : ∀ i, C i → B i → Γ)
    (c : ∀ i, C i) (x : ∀ i, B i) :
    @Control.eval I C (Raw.maskDiagonal ℂ K (AddChar Γ ℂ)).Leg B _
        (Raw.maskDiagonal ℂ K (AddChar Γ ℂ)).finiteLeg
        (fourierMatrix K i₀ phase) c (Raw.maskDiagonal ℂ K (AddChar Γ ℂ)).coeff x =
      if (∑ i ∈ K, phase i (c i) (x i)) = 0 then (1 : ℂ) else 0 :=
  fourierMatrix_apply K i₀ phase c x

end

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Prices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal prices and the equality-filter cost recurrence -/

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower

noncomputable section

variable {I F : Type*} [Fintype I] [Nonempty I] [Field F]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I F → _ → Prop))

/-- Naming the labels by any finite nonempty alphabet preserves the price formula. -/
theorem rawLogPrice_maskDiagonal_card (c : ℝ) (S : Finset I) (hS : S.Nonempty)
    (α : Type) [Fintype α] [Nonempty α] :
    rawLogPrice φ c (Raw.maskDiagonal F S α) =
      maskDiagonalPrice φ c S * Real.logb 2 (Fintype.card α) := by
  classical
  have he := ofRaw_maskDiagonal_equiv (K := F) S hS (Fintype.equivFin α)
  calc
    _ = rawLogPrice φ c (Raw.maskDiagonal F S (Fin (Fintype.card α))) :=
      congrArg (fun z ↦ c * Real.logb 2 (φ.val z : ℝ)) he
    _ = _ := rawLogPrice_maskDiagonal φ c S hS Fintype.card_pos

/-- The value before taking logarithms, for an arbitrary finite alphabet. -/
theorem spectralValue_maskDiagonal_card (S : Finset I) (hS : S.Nonempty)
    (α : Type) [Fintype α] [Nonempty α] :
    (φ.val (ofRaw (Raw.maskDiagonal F S α)) : ℝ) =
      (Fintype.card α : ℝ) ^ maskDiagonalPrice φ 1 S := by
  classical
  have hp : 0 < (φ.val (ofRaw (Raw.maskDiagonal F S α)) : ℝ) := by
    exact_mod_cast zero_lt_one.trans_le
      (one_le_raw_spectralValue φ _ (Raw.maskDiagonal_ne_zero S hS α))
  have hc : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).injOn hp
    (Real.rpow_pos_of_pos hc _)
  rw [Real.logb_rpow_eq_mul_logb_of_pos hc]
  simpa only [rawLogPrice, one_mul] using rawLogPrice_maskDiagonal_card φ 1 S hS α

/-- The full support costs one unit per shared bit at every normalized point. -/
@[simp] theorem maskDiagonalPrice_univ (c : ℝ) :
    maskDiagonalPrice φ c (Finset.univ : Finset I) = c := by
  have hv := map_natCast (normalizedSpectrum.toRingHom φ) 2
  change φ.val (2 : TensorClass.{0} I F) = 2 at hv
  simp [maskDiagonalPrice, rawLogPrice, ofRaw_maskDiagonal_univ, hv]

theorem maskDiagonalPrice_le_one (S : Finset I) : maskDiagonalPrice φ 1 S ≤ 1 := by
  classical
  simpa only [maskDiagonalPrice_univ] using
    maskDiagonalPrice_mono φ (zero_le_one : (0 : ℝ) ≤ 1) (Finset.subset_univ S)

theorem spectralValue_pos {X : Raw.{0} I F} (h : X.coeff ≠ 0) : 0 < spectralValue φ X := by
  exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue φ X h)

/-- The exact ratio recurrence for one equality-filter step, with `D` the
diagonal bearing the nonzero matching index. The direct sum is taken on the
whole set of sites, so the denominator retains the ambient price of `D`. -/
theorem spectralRatio_filter_step (R Q U V D : Raw.{0} I F)
    (hQ : Q.coeff ≠ 0) (hV : V.coeff ≠ 0) (hD : D.coeff ≠ 0) :
    spectralValue φ ((R.mul (V.mul D)).add (Q.mul U)) /
        spectralValue φ (Q.mul (V.mul D)) =
      spectralValue φ R / spectralValue φ Q +
        spectralValue φ U / (spectralValue φ V * spectralValue φ D) := by
  simp only [spectralValue_add, spectralValue_mul]
  field_simp [(spectralValue_pos φ hQ).ne', (spectralValue_pos φ hV).ne',
    (spectralValue_pos φ hD).ne']

end
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Rigidity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Rigidity of the integer relation used to broadcast a shared label. -/
namespace OAI
namespace Combinatorics
namespace Sunflower

open Finset

private theorem sphere_rigidity_int {D Z : Type*} [Fintype D] [Fintype Z]
    (u : D → ℤ) (w : Z → D → ℤ)
    (hn : ∀ z, ∑ i, (w z i)^2 = ∑ i, (u i)^2)
    (hd : ∑ z, ∑ i, u i * w z i = Fintype.card Z * ∑ i, (u i)^2) :
    ∀ z, w z = u := by
  classical
  have hdist (z : Z) :
      ∑ i, (w z i - u i)^2 = 2 * ((∑ i, (u i)^2) - ∑ i, u i * w z i) := by
    calc
      _ = ∑ i, ((w z i)^2 + (u i)^2 - 2 * (u i * w z i)) :=
        sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hn]; ring
  have hz : ∑ z, ∑ i, (w z i - u i)^2 = 0 := by
    simp_rw [hdist]
    rw [← mul_sum, sum_sub_distrib, hd, sum_const, card_univ, nsmul_eq_mul]
    ring
  intro z
  have hz' := (sum_eq_zero_iff_of_nonneg (fun z _ => sum_nonneg
    fun i _ => sq_nonneg (w z i - u i))).mp hz z (mem_univ _)
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w z i - u i))).mp
    hz' i (mem_univ _)
  exact sub_eq_zero.mp ((sq_eq_zero_iff).mp hi)

private theorem sphere_rigidity {D Z : Type*} [Fintype D] [Fintype Z]
    (u : D → ℕ) (w : Z → D → ℕ)
    (hn : ∀ z, ∑ i, (w z i)^2 = ∑ i, (u i)^2)
    (hd : ∑ z, ∑ i, u i * w z i = Fintype.card Z * ∑ i, (u i)^2) :
    ∀ z, w z = u := by
  classical
  have he := sphere_rigidity_int (fun i => (u i : ℤ)) (fun z i => (w z i : ℤ))
    (fun z => by exact_mod_cast hn z) (by exact_mod_cast hd)
  intro z
  funext i
  exact_mod_cast congrFun (he z) i

private theorem dot_sum {D Z : Type*} [Fintype D] [Fintype Z]
    (u : D → ℕ) (w : Z → D → ℕ) :
    ∑ i, u i * (∑ z, w z i) = ∑ z, ∑ i, u i * w z i := by
  simp_rw [mul_sum]
  exact sum_comm

private theorem dot_multiple {D : Type*} [Fintype D]
    (u v : D → ℕ) (c : ℕ) :
    ∑ i, u i * (c * v i) = c * ∑ i, u i * v i := by
  rw [mul_sum]
  exact sum_congr rfl fun i _ => Nat.mul_left_comm _ _ _

/-- On a common sphere for targets and a common spherical slice for sources,
the integer broadcast relation picks out the desired diagonal exactly.
The distinguished source has value `v₀` and the other sources are indexed by `J`. -/
theorem broadcast_relation_iff {D Z J : Type*} [Fintype D] [Fintype Z] [Fintype J]
    (u v₀ : D → ℕ) (g : Z → D → ℕ) (v : J → D → ℕ)
    (hg : ∀ z, ∑ i, (g z i)^2 = ∑ i, (u i)^2)
    (hv : ∀ j, ∑ i, (v j i)^2 = ∑ i, (v₀ i)^2)
    (huv : ∀ j, ∑ i, u i * v j i = ∑ i, u i * v₀ i) :
    (∀ i, (∑ z, g z i) + Fintype.card J * v₀ i = Fintype.card Z * u i + ∑ j, v j i) ↔
      (∀ z, g z = u) ∧ ∀ j, v j = v₀ := by
  classical
  constructor
  · intro h
    have hpair := sum_congr (s₁ := (univ : Finset D)) rfl
      (fun i _ => congrArg (u i * ·) (h i))
    simp only [Nat.mul_add, sum_add_distrib, dot_sum, dot_multiple] at hpair
    simp_rw [huv] at hpair
    simp only [sum_const, card_univ, nsmul_eq_mul] at hpair
    have htarget : ∀ z, g z = u := by
      apply sphere_rigidity u g hg
      simpa only [sq, Nat.cast_id, Nat.add_right_cancel_iff] using hpair
    have hsource (i : D) : (∑ j, v j i) = Fintype.card J * v₀ i := by
      simpa only [htarget, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, Nat.add_left_cancel_iff]
        using (h i).symm
    refine ⟨htarget, sphere_rigidity v₀ v hv ?_⟩
    simp_rw [sq]
    rw [← dot_sum, ← dot_multiple]
    simp_rw [hsource]
  · rintro ⟨ht, hs⟩ i
    simp [ht, hs]

private theorem sum_box_le {q : ℕ} {I : Type*} [Fintype I] (f : I → ℕ) (hf : ∀ x, f x ≤ q - 1) :
    ∑ x, f x ≤ Fintype.card I * (q - 1) := by
  simpa [nsmul_eq_mul] using sum_le_sum (s := (univ : Finset I))
    (g := fun _ => q - 1) (fun x _ => hf x)

/-- The same test inside a product of cyclic groups. The modulus exceeds
both sides of the coordinatewise integer equation. -/
theorem broadcast_mod_relation_iff {D Z J : Type*} [Fintype D] [Fintype Z] [Fintype J]
    {q L : ℕ} (hL : (Fintype.card Z + Fintype.card J) * (q - 1) < L)
    (u v₀ : D → ℕ) (g : Z → D → ℕ) (v : J → D → ℕ)
    (bu : ∀ i, u i ≤ q - 1) (bv₀ : ∀ i, v₀ i ≤ q - 1)
    (bg : ∀ z i, g z i ≤ q - 1) (bv : ∀ j i, v j i ≤ q - 1)
    (hg : ∀ z, ∑ i, (g z i)^2 = ∑ i, (u i)^2)
    (hv : ∀ j, ∑ i, (v j i)^2 = ∑ i, (v₀ i)^2)
    (huv : ∀ j, ∑ i, u i * v j i = ∑ i, u i * v₀ i) :
    ((∑ z, fun i => (g z i : ZMod L)) + Fintype.card J • (fun i => (v₀ i : ZMod L)) =
       Fintype.card Z • (fun i => (u i : ZMod L)) + ∑ j, fun i => (v j i : ZMod L)) ↔
      (∀ z, g z = u) ∧ ∀ j, v j = v₀ := by
  classical
  rw [← broadcast_relation_iff u v₀ g v hg hv huv]
  rw [add_mul] at hL
  constructor
  · intro h i
    have h₁ := lt_of_le_of_lt (Nat.add_le_add (sum_box_le (g · i) (bg · i))
      (Nat.mul_le_mul_left _ (bv₀ i))) hL
    have h₂ := lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ (bu i))
      (sum_box_le (v · i) (bv · i))) hL
    have e : (((∑ z, g z i) + Fintype.card J * v₀ i : ℕ) : ZMod L) =
        ((Fintype.card Z * u i + ∑ j, v j i : ℕ) : ZMod L) := by
      simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul,
        Pi.mul_apply, Pi.natCast_apply, Nat.cast_mul, Nat.cast_add, Nat.cast_sum] using congrFun h i
    simpa only [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂] using
      congrArg ZMod.val e
  · intro h
    funext i
    simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul,
      Pi.mul_apply, Pi.natCast_apply, Nat.cast_mul, Nat.cast_add, Nat.cast_sum] using
      congrArg (Nat.cast (R := ZMod L)) (h i)

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Broadcast
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Binary.instNonemptyDirectionHAddNatOfNat _root_.OAI.Combinatorics.Sunflower.Placement.instNontrivialSiteQ552
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Controlled broadcasting by character orthogonality -/

namespace OAI
namespace Combinatorics
namespace Sunflower

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped BigOperators Classical

noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

omit [Fintype I] [Fintype A] in
private theorem sum_phase {Γ : Type} [AddCommGroup Γ] (P T : Finset I)
    (hPT : Disjoint P T) (s : I) (hs : s ∈ P)
    (H : A → Γ) (V : A → A → Γ) (a : A) (c : I → A)
    (hc : ∀ i ∈ P, c i = a) (y : ∀ i, MaskLeg P A i × MaskLeg T A i) :
    (∑ i ∈ P ∪ T, phase P T s H V i (c i) (y i)) = 0 ↔
      (∑ z : T, H ((y z).2 z.property)) + (P.erase s).card • V a ((y s).1 hs) =
        T.card • H a + ∑ j : P.erase s, V a ((y j).1 (Finset.mem_of_mem_erase j.property)) := by
  classical
  let f (i : I) := phase P T s H V i (c i) (y i)
  have hex : (∑ i ∈ P.erase s, f i) =
      -(∑ j : P.erase s, V a ((y j).1 (Finset.mem_of_mem_erase j.property))) := by
    rw [← Finset.sum_coe_sort, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h := Finset.mem_erase.mp j.property
    simp [f, phase, h.1, h.2, hc j h.2]
  have htar : (∑ i ∈ T, f i) = ∑ z : T, H ((y z).2 z.property) := by
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro z _
    have hz : (z : I) ∉ P := fun hp => Finset.disjoint_left.mp hPT hp z.property
    simp [f, phase, hz, z.property]
  have hsrc : f s = (P.erase s).card • V a ((y s).1 hs) - T.card • H a := by
    simp [f, phase, hs, hc s hs]
  change (∑ i ∈ P ∪ T, f i) = 0 ↔ _
  rw [Finset.sum_union hPT, ← Finset.sum_erase_add P f hs, hex, hsrc, htar]
  constructor
  · intro h
    apply sub_eq_zero.mp
    convert h using 1 <;> first | (with_reducible_and_instances rfl) | (abel)
  · intro h
    convert sub_eq_zero.mpr h using 1 <;> first | (with_reducible_and_instances rfl) | (abel)

omit [Fintype I] [Fintype A] in
private theorem zero_sum_agrees {m q N L : ℕ} (d : BroadcastCode m q N) (e : A ≃ Fin N)
    (P T : Finset I) (hPT : Disjoint P T) (s : I) (hs : s ∈ P)
    (hL : (T.card + (P.erase s).card) * (q-1) < L)
    (a : A) (c : I → A) (hc : ∀ i ∈ P, c i = a)
    (y : ∀ i, MaskLeg P A i × MaskLeg T A i) :
    (∑ i ∈ P ∪ T, phase P T s
      (fun x j => ((d.H (e x) j : ℕ) : ZMod L))
      (fun x t j => ((d.V (e x) (e t) j : ℕ) : ZMod L)) i (c i) (y i)) = 0 ↔
      (∀ i (hi : i ∈ P), (y i).1 hi = (y s).1 hs) ∧
      ((fun i => (y i).2) = (fun _ _ => a)) := by
  classical
  rw [sum_phase P T hPT s hs _ _ a c hc]
  let h (x : A) (i : Fin m) : ℕ := d.H (e x) i
  let v (x : A) (i : Fin m) : ℕ := d.V (e a) (e x) i
  let idx (j : P.erase s) := (y j).1 (Finset.mem_of_mem_erase j.property)
  let tar (z : T) := (y z).2 z.property
  let t₀ := (y s).1 hs
  have hinj : Function.Injective h := by
    intro x z he
    exact e.injective (d.H.injective (funext fun i => Fin.ext (congrFun he i)))
  have vinj : Function.Injective v := by
    intro x z he
    exact e.injective ((d.V (e a)).injective (funext fun i => Fin.ext (congrFun he i)))
  have hb (x : Fin q) : x.val ≤ q - 1 := by have := x.isLt; omega
  have rel := broadcast_mod_relation_iff (D := Fin m) (Z := T) (J := P.erase s)
    (q := q) (L := L) (by simpa using hL) (h a) (v t₀)
    (fun z => h (tar z)) (fun j => v (idx j))
    (fun i => hb _) (fun i => hb _) (fun z i => hb _) (fun j i => hb _)
    (fun z => d.H_norm _ _) (fun j => d.V_norm _ _ _) (fun j => d.dot_eq _ _ _)
  simp only [Fintype.card_coe] at rel
  refine rel.trans ?_
  constructor
  · rintro ⟨ht,hp⟩
    constructor
    · intro i hi
      by_cases hsame : i = s
      · subst i; rfl
      · exact vinj (hp ⟨i, Finset.mem_erase.mpr ⟨hsame, hi⟩⟩)
    · funext i hi
      exact hinj (ht ⟨i, hi⟩)
  · rintro ⟨hp, ht⟩
    exact ⟨fun z => congrArg h (congrFun (congrFun ht z) z.property),
      fun j => congrArg v (hp j (Finset.mem_of_mem_erase j.property))⟩

private theorem broadcasts_code {m q N L : ℕ} [NeZero L]
    (d : BroadcastCode m q N) (e : A ≃ Fin N) (P T : Finset I) (hPT : Disjoint P T)
    (s : I) (hs : s ∈ P) (hL : (T.card + (P.erase s).card) * (q-1) < L) :
    Broadcasts P T A (Raw.maskDiagonal ℂ (P ∪ T) (AddChar (Fin m → ZMod L) ℂ))
      (Raw.maskDiagonal ℂ P A) := by
  classical
  let H (x : A) (j : Fin m) : ZMod L := (d.H (e x) j : ℕ)
  let V (x t : A) (j : Fin m) : ZMod L := (d.V (e x) (e t) j : ℕ)
  refine ⟨fourierMatrix (P ∪ T) s (phase P T s H V), ?_⟩
  intro a c hc y
  change ∀ i, MaskLeg P A i × MaskLeg T A i at y
  refine (eval_fourierMatrix (P ∪ T) s (phase P T s H V) c y).trans ?_
  rw [Raw.maskDiagonal_coeff_at (K := ℂ) P hs (fun i => (y i).1)]
  have hz : (∑ i ∈ P ∪ T, phase P T s H V i (c i) (y i)) = 0 ↔ _ :=
    zero_sum_agrees d e P T hPT s hs hL a c hc y
  rw [hz]
  split_ifs <;> simp_all

/-- On a shared control, broadcast its label to every target and recover a
fixed tensor at the sources. Increasing the fixed parameter h makes the excess
slope arbitrarily small, uniformly in b. -/
theorem exists_broadcast [Nonempty I] [Nonempty A]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    (P T : Finset I) (hP : P.Nonempty) (_hT : T.Nonempty) (hPT : Disjoint P T)
    {h : ℕ} (hh : 0 < h) (b : ℕ) (hA : Fintype.card A = 2^b) :
    ∃ R Q : Raw.{0} I ℂ, R.coeff ≠ 0 ∧ Q.coeff ≠ 0 ∧ Broadcasts P T A R Q ∧
      rawLogPrice φ 1 R - rawLogPrice φ 1 Q ≤
        (maskDiagonalPrice φ 1 (P ∪ T) - maskDiagonalPrice φ 1 P + 6/(h:ℝ)) * b +
          broadcastOverhead (Fintype.card I) h := by
  classical
  obtain ⟨s, hs⟩ := hP
  let sites := Fintype.card I
  let L := BroadcastParameters.modulus h b sites
  let m := BroadcastParameters.dim h
  let q := BroadcastParameters.side h b
  let : NeZero L := ⟨(BroadcastParameters.modulus_pos _ _ _).ne'⟩
  obtain ⟨code⟩ := BroadcastCode.nonempty_of_card (BroadcastParameters.code_capacity hh b)
  let e : A ≃ Fin (2^b) := Fintype.equivOfCardEq (by simpa using hA)
  have hcard : T.card + (P.erase s).card ≤ sites := by
    have hle := (P ∪ T).card_le_univ
    rw [Finset.card_union_of_disjoint hPT] at hle
    have he := Finset.card_erase_le (s := P) (a := s)
    omega
  have hn : (T.card + (P.erase s).card) * (q-1) < L :=
    (Nat.mul_le_mul_right _ hcard).trans_lt (BroadcastParameters.no_wrap h b sites)
  let D := AddChar (Fin m → ZMod L) ℂ
  have hk : (P ∪ T).Nonempty := ⟨s, Finset.mem_union_left _ hs⟩
  refine ⟨Raw.maskDiagonal ℂ (P ∪ T) D, Raw.maskDiagonal ℂ P A,
    Raw.maskDiagonal_ne_zero _ hk _, Raw.maskDiagonal_ne_zero _ ⟨s,hs⟩ _,
    broadcasts_code code e P T hPT s hs hn, ?_⟩
  have dcard : Fintype.card D = 2 ^ BroadcastParameters.bits h b sites := by
    simp [D, AddChar.card_eq, ZMod.card, L, m, BroadcastParameters.modulus_pow_dim]
  rw [rawLogPrice_maskDiagonal_card φ 1 _ hk D,
    rawLogPrice_maskDiagonal_card φ 1 _ ⟨s, hs⟩ A, dcard, hA]
  push_cast
  simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : 1 < (2:ℝ)), mul_one]
  have wpos := maskDiagonalPrice_nonneg φ (by norm_num : 0 ≤ (1:ℝ)) (P ∪ T)
  have wle := maskDiagonalPrice_le_one φ (P ∪ T)
  have hbits := BroadcastParameters.bits_le hh b sites
  change _ ≤ _ + broadcastOverhead sites h
  have costnn : 0 ≤ broadcastOverhead sites h := by unfold broadcastOverhead; positivity
  have hover : 0 ≤ 6 / (h : ℝ) * (b : ℝ) + broadcastOverhead sites h := by positivity
  have hu := mul_le_mul_of_nonneg_left hbits wpos
  have hv := mul_le_mul_of_nonneg_right wle hover
  unfold broadcastOverhead at *
  linarith only [hu, hv]

end
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_ColorCount
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Binary.instNonemptyDirectionHAddNatOfNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Counting rainbow members of uniform set families -/

open Finset

namespace OAI
namespace Combinatorics
namespace Sunflower

/-- Fixing a bijection on a member of the family leaves all colors on its complement free. -/
private theorem card_good_colors {α : Type*} [DecidableEq α] {k : ℕ} (hk : 0 < k)
    (A U : Finset α) (hAU : A ⊆ U) (hA : A.card = k) :
    k.factorial * k ^ U.card ≤
      (univ.filter (fun f : U → Fin k =>
        Function.Bijective (fun x : A => extendColor hk U f x))).card * k ^ k := by
  classical
  let Good := fun f : U → Fin k => Function.Bijective (fun x : A => extendColor hk U f x)
  let join : (A ≃ Fin k) × ((U \ A : Finset α) → Fin k) → (U → Fin k) :=
    fun p u => if h : u.val ∈ A then p.1 ⟨u, h⟩
      else p.2 ⟨u, mem_sdiff.mpr ⟨u.property, h⟩⟩
  have hjoin (p) : Good (join p) := by
    change Function.Bijective (fun x : A => extendColor hk U (join p) x)
    convert p.1.bijective using 1
    all_goals try with_reducible_and_instances rfl
    funext x
    simp [extendColor, join, x.property, hAU x.property]
  have hinj : Function.Injective join := by
    intro p q h
    apply Prod.ext
    · apply Equiv.ext
      intro x
      have he := congrFun h (⟨x, hAU x.property⟩ : U)
      simpa [join, x.property] using he
    · funext x
      obtain ⟨hxU, hxA⟩ := mem_sdiff.mp x.property
      have he := congrFun h (⟨x, hxU⟩ : U)
      simpa [join, hxA] using he
  have hcount := Fintype.card_le_of_injective
    (fun p => (⟨join p, hjoin p⟩ : {f // Good f})) (fun _ _ h => hinj (congrArg Subtype.val h))
  have e : A ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hA)
  rw [Fintype.card_prod, Fintype.card_equiv e, Fintype.card_fun] at hcount
  simp only [Fintype.card_coe, hA, Fintype.card_fin] at hcount
  rw [Fintype.card_of_subtype (univ.filter Good) (by simp)] at hcount
  have hsum : (U \ A).card + k = U.card := hA ▸ card_sdiff_add_card_eq_card hAU
  calc
    k.factorial * k ^ U.card =
        (k.factorial * k ^ (U \ A).card) * k ^ k := by rw [← hsum, pow_add, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ hcount

/-- Some coloring retains at least the fraction `k! / k^k` of a finite uniform family. -/
theorem exists_rainbow_subfamily {α : Type*} {k : ℕ} (hk : 0 < k)
    (F : Finset (Finset α)) (hF : ∀ A ∈ F, A.card = k) :
    ∃ (c : α → Fin k) (G : Finset (Finset α)), G ⊆ F ∧
      (∀ A ∈ G, Function.Bijective (fun x : A => c x)) ∧
      F.card * k.factorial ≤ G.card * k ^ k := by
  classical
  let U : Finset α := F.biUnion id
  let Good := fun (c : U → Fin k) (A : Finset α) =>
    Function.Bijective (fun x : A => extendColor hk U c x)
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨c, _, hc⟩ := (univ : Finset (U → Fin k)).exists_max_image
    (fun c => (F.filter (Good c)).card) univ_nonempty
  refine ⟨extendColor hk U c, F.filter (Good c), filter_subset _ _, ?_, ?_⟩
  · exact fun _ hA => (mem_filter.mp hA).2
  · have hcount (A) (hA : A ∈ F) := card_good_colors hk A U
        (subset_biUnion_of_mem id hA) (hF A hA)
    have hswap :
        ∑ A ∈ F, (univ.filter (fun c => Good c A)).card =
          ∑ f : U → Fin k, (F.filter (Good f)).card := by
      simp only [card_filter]
      rw [sum_comm]
    have allColors : Fintype.card (U → Fin k) = k ^ U.card := by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have htotal :
        F.card * (k.factorial * k ^ U.card) ≤
          (k ^ U.card * (F.filter (Good c)).card) * k ^ k := calc
      _ = ∑ _A ∈ F, k.factorial * k ^ U.card := by simp
      _ ≤ ∑ A ∈ F, (univ.filter (fun c => Good c A)).card * k ^ k :=
        sum_le_sum hcount
      _ = (∑ f : U → Fin k, (F.filter (Good f)).card) * k ^ k := by rw [← sum_mul, hswap]
      _ ≤ (∑ _f : U → Fin k, (F.filter (Good c)).card) * k ^ k :=
        Nat.mul_le_mul_right _ (sum_le_sum hc)
      _ = _ := by simp [allColors]
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < k ^ U.card from Nat.pow_pos hk)
    · simpa only [mul_left_comm, mul_assoc, mul_comm] using htotal

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Rules
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two-anchor implication system -/

namespace OAI
namespace Combinatorics
namespace Sunflower

variable {G I α : Type*}

theorem Rule.not_holds_iff (q : Rule G) (f : G → α) :
    ¬ q.Holds f ↔ f q.left = f q.right ∧ f q.left ≠ f q.target := by
  classical
  simp [Rule.Holds]

theorem IsAnchorRule.distinct [Preorder G] {A B : G} {q : Rule G}
    (hq : IsAnchorRule A B q) (hAB : A ≠ B) :
    q.left ≠ q.right ∧ q.left ≠ q.target ∧ q.right ≠ q.target := by
  cases hq with
  | anchors i hiA hiB => exact ⟨hAB, hiA.symm, hiB.symm⟩
  | left i hiA hiB => exact ⟨hiA.symm, hAB, hiB⟩
  | right i hiA hiB => exact ⟨hiB.symm, hAB.symm, hiA⟩
  | satellites i j hiA _ hjA _ hij => exact ⟨ne_of_lt hij, hiA, hjA⟩

/-- With groups numbered by `Fin (n+2)`, the four geometric constructions
suffice to discharge a property of every rule. -/
theorem anchorRules_fin_cases {n : ℕ} {P : Rule (Fin (n + 2)) → Prop}
    (ab : ∀ i : Fin n, P ⟨0, 1, i.succ.succ⟩)
    (az : ∀ i : Fin n, P ⟨0, i.succ.succ, 1⟩)
    (bz : ∀ i : Fin n, P ⟨1, i.succ.succ, 0⟩)
    (zz : ∀ i j : Fin n, i < j → P ⟨i.succ.succ, j.succ.succ, 0⟩)
    {q : Rule (Fin (n + 2))} (hq : q ∈ anchorRules 0 1) : P q := by
  have satellite (i : Fin (n + 2)) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
      ∃ j : Fin n, j.succ.succ = i := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi0
    have hj : j ≠ 0 := fun h => hi1 (h ▸ Fin.succ_zero_eq_one)
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    exact ⟨j', rfl⟩
  cases mem_anchorRules.mp hq with
  | anchors i hiA hiB =>
    obtain ⟨i, rfl⟩ := satellite i hiA hiB
    exact ab i
  | left i hiA hiB =>
    obtain ⟨i, rfl⟩ := satellite i hiA hiB
    exact az i
  | right i hiA hiB =>
    obtain ⟨i, rfl⟩ := satellite i hiA hiB
    exact bz i
  | satellites i j hiA hiB hjA hjB hij =>
    obtain ⟨i, rfl⟩ := satellite i hiA hiB
    obtain ⟨j, rfl⟩ := satellite j hjA hjB
    exact zz i j (by simpa using hij)

/-- For unequal anchor symbols, every remaining group has a symbol different from either
anchor, and the satellite-pair rules make these remaining symbols pairwise different. -/
theorem admissible_of_isAnchorRule [LinearOrder G] {A B : G} (f : G → α)
    (hr : ∀ q, IsAnchorRule A B q → q.Holds f) : Admissible f := by
  classical
  by_cases hab : f A = f B
  · left
    have hall (i : G) : f A = f i := by
      by_cases hiA : i = A
      · rw [hiA]
      by_cases hiB : i = B
      · simpa only [hiB] using hab
      exact hr _ (.anchors i hiA hiB) hab
    exact fun i j => (hall i).symm.trans (hall j)
  · right
    have left_ne {i : G} (hiA : i ≠ A) : f A ≠ f i := by
      by_cases hiB : i = B
      · simpa only [hiB] using hab
      exact fun h => hab (hr _ (.left i hiA hiB) h)
    have right_ne {i : G} (hiB : i ≠ B) : f B ≠ f i := by
      by_cases hiA : i = A
      · simpa only [hiA] using (Ne.symm hab)
      exact fun h => hab (hr _ (.right i hiA hiB) h).symm
    intro i j hij
    by_contra hne
    by_cases hiA : i = A
    · subst i
      exact left_ne (Ne.symm hne) hij
    by_cases hjA : j = A
    · subst j
      exact left_ne hne hij.symm
    by_cases hiB : i = B
    · subst i
      exact right_ne (Ne.symm hne) hij
    by_cases hjB : j = B
    · subst j
      exact right_ne hne hij.symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact left_ne hiA (hr _ (.satellites i j hiA hiB hjA hjB hlt) hij).symm
    · exact left_ne hjA (hr _ (.satellites j i hjA hjB hiA hiB hgt) hij.symm).symm

theorem admissible_of_anchorRules [Fintype G] [LinearOrder G] {A B : G} (_hAB : A ≠ B)
    (f : G → α) (h : ∀ q ∈ anchorRules A B, q.Holds f) : Admissible f :=
  admissible_of_isAnchorRule f fun q hq => h q (mem_anchorRules.mpr hq)

/-- A nonconstant assignment of words from a free family must violate some rule at some
coordinate. This gives the zero factor in the expansion of the controlled restriction. -/
theorem exists_violated_anchorRule {r : ℕ} {W : Finset (I → α)} (hfree : WordFree r W)
    {A B : Fin r} (hAB : A ≠ B) (w : Fin r → I → α) (hmem : ∀ i, w i ∈ W)
    (h : ¬ IsConstant w) :
    ∃ c q, q ∈ anchorRules A B ∧ ¬ q.Holds (fun i => w i c) := by
  classical
  by_contra hn
  apply h
  apply hfree w hmem
  intro c
  apply admissible_of_anchorRules hAB
  intro q hq
  by_contra hv
  exact hn ⟨c, q, hq, hv⟩

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Comparison
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.maskDiagonalPrice_univ _root_.OAI.Combinatorics.Sunflower.spectralValue_add _root_.OAI.Combinatorics.Sunflower.spectralValue_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Comparing a word family with the full diagonal

The input word indices agree inside each group of sites. Keeping these
indices while applying the local tests leaves exactly the full diagonal.
-/

noncomputable section
open scoped Classical BigOperators
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Comparison

variable {S G : Type*} [Fintype S]

theorem fiber_nonempty {group : S → G} (h : Function.Surjective group) (j : G) :
    (fiber group j).Nonempty := by
  obtain ⟨s, hs⟩ := h j
  exact ⟨s, mem_fiber.mpr hs⟩

omit [Fintype S] in
theorem groupTensor_ne_zero (group : S → G) (J : Finset G)
    (L : Type) [Fintype L] [Nonempty L] : (groupTensor group J L).coeff ≠ 0 := by
  classical
  let l : L := Classical.choice inferInstance
  intro h
  have H := congrFun h (fun _ => l)
  change (if Compatible group J (fun _ => l) then (1 : ℂ) else 0) = 0 at H
  simp [Compatible] at H

theorem groupTensor_insert_restricts_mul [DecidableEq S] [DecidableEq G]
    (group : S → G) (hsur : Function.Surjective group) (j : G) (J : Finset G)
    (L : Type) [Fintype L] :
    (groupTensor group (insert j J) L).Restricts
      ((groupTensor group J L).mul (Raw.maskDiagonal ℂ (fiber group j) L)) := by
  classical
  obtain ⟨s₀, hs₀⟩ := fiber_nonempty hsur j
  apply Raw.restrict_by_read (fun s x => (x, fun _ => x))
  intro (x : S → L)
  change (if Compatible group (insert j J) x then (1 : ℂ) else 0) =
    (if Compatible group J x then 1 else 0) *
      (Raw.maskDiagonal ℂ (fiber group j) L).coeff (fun s _ => x s)
  rw [Raw.maskDiagonal_coeff_at (K := ℂ) (α := L) _ hs₀ (fun s _ => x s)]
  have hh : Compatible group (insert j J) x ↔ Compatible group J x ∧
      ∀ s, s ∈ fiber group j → x s = x s₀ := by
    constructor
    · intro H
      exact ⟨fun s t hs hst => H s t (Finset.mem_insert_of_mem hs) hst,
        fun s hs => H s s₀ (by simp [mem_fiber.mp hs])
          ((mem_fiber.mp hs).trans (mem_fiber.mp hs₀).symm)⟩
    · rintro ⟨H, Hj⟩ s t hs hst
      rcases Finset.mem_insert.mp hs with he | he
      · exact (Hj s (mem_fiber.mpr he)).trans (Hj t (mem_fiber.mpr (hst.symm.trans he))).symm
      · exact H s t he hst
  split_ifs <;> simp_all

theorem groupTensor_price_le [DecidableEq S] [Nonempty S] [DecidableEq G]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} S ℂ → _ → Prop))
    (group : S → G) (hsur : Function.Surjective group) (J : Finset G)
    (L : Type) [Fintype L] [Nonempty L] :
    rawLogPrice φ 1 (groupTensor group J L) ≤
      ∑ j ∈ J, rawLogPrice φ 1 (Raw.maskDiagonal ℂ (fiber group j) L) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have h : (groupTensor group ∅ L).Restricts (Raw.one S ℂ) := by
      apply Raw.restrict_by_read (fun _ _ => PUnit.unit)
      intro x
      simp [groupTensor, Compatible, Raw.one]
    simpa [rawLogPrice, ofRaw_one, φ.property.2.1] using
      rawLogPrice_mono φ (by norm_num : (0 : ℝ) ≤ 1) h
  | @insert j J hj ih =>
    have h := rawLogPrice_mono φ (by norm_num : (0 : ℝ) ≤ 1)
      (groupTensor_insert_restricts_mul group hsur j J L)
    rw [rawLogPrice_mul φ 1 _ _ (groupTensor_ne_zero _ _ _)
      (Raw.maskDiagonal_ne_zero _ (fiber_nonempty hsur j) L)] at h
    rw [Finset.sum_insert hj, add_comm]
    exact h.trans (add_le_add_left ih _)


variable {C : Type*}

variable [Nonempty S]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} S ℂ → _ → Prop))

omit [Nonempty S] in
theorem Device.out_parallel (D E : Device S C) (c : S → C)
    (b : ∀ s, D.Q.Leg s × E.Q.Leg s) :
    (D.parallel E).out c b = D.out c (fun s => (b s).1) * E.out c (fun s => (b s).2) :=
  contract_mul _ _ _ _ _

theorem Device.cost_parallel (D E : Device S C) :
    (D.parallel E).cost φ = D.cost φ + E.cost φ := by
  unfold Device.cost
  change rawLogPrice _ _ (D.R.mul E.R) - rawLogPrice _ _ (D.Q.mul E.Q) = _
  rw [rawLogPrice_mul _ _ _ _ D.R_ne E.R_ne, rawLogPrice_mul _ _ _ _ D.Q_ne E.Q_ne]
  ring

omit [Nonempty S] in
theorem Device.out_unit (c : S → C) : (Device.unit S C).out c = (Raw.one S ℂ).coeff := by
  funext b
  change (∑ _ : S → PUnit, (1 : ℂ) * ∏ _ : S, (1 : ℂ)) = 1
  simp

/-- Parallel execution of the tests preserves the return tensor on all good
controls. A single failed test annihilates the entire output. -/
theorem parallel_tests {J : Type*} (ids : Finset J)
    (D : J → Device S C) (good : (S → C) → Prop) (bad : J → (S → C) → Prop)
    (hgood : ∀ j ∈ ids, ∀ c, good c → (D j).out c = (D j).Q.coeff)
    (hbad : ∀ j ∈ ids, ∀ c, bad j c → (D j).out c = 0) :
    ∃ T : Device S C, T.cost φ = ∑ j ∈ ids, (D j).cost φ ∧
      (∀ c, good c → T.out c = T.Q.coeff) ∧
      ∀ j ∈ ids, ∀ c, bad j c → T.out c = 0 := by
  classical
  induction ids using Finset.induction_on with
  | empty =>
    exact ⟨Device.unit S C, by simp [Device.cost, Device.unit],
      fun c _ => Device.out_unit c, by simp⟩
  | @insert j ids hj ih =>
    obtain ⟨T, hcost, hpres, hkill⟩ := ih
      (fun k hk => hgood k (Finset.mem_insert_of_mem hk))
      (fun k hk => hbad k (Finset.mem_insert_of_mem hk))
    refine ⟨(D j).parallel T, by rw [Device.cost_parallel, hcost, Finset.sum_insert hj], ?_, ?_⟩
    · intro c hc
      funext b
      rw [Device.out_parallel (D j) T c b, hgood j (Finset.mem_insert_self ..) c hc, hpres c hc]
      rfl
    · intro k hk c hc
      funext b
      rw [Device.out_parallel (D j) T c b]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [hbad k (Finset.mem_insert_self ..) c hc]
        simp
      · rw [hkill k hk c hc]
        simp

omit [Fintype S] in
private theorem diagonal_coeff (L : Type) [Fintype L] (x : S → L) :
    (Raw.diagonal S ℂ L).coeff x = if IsConstant x then 1 else 0 := by
  classical
  let s : S := Classical.choice inferInstance
  simp only [Raw.diagonal]
  rw [Finset.sum_eq_single (x s)]
  · have he : x = (fun _ => x s) ↔ IsConstant x :=
      ⟨fun h i j => (congrFun h i).trans (congrFun h j).symm, fun h => funext fun i => h i s⟩
    simp [he]
  · intro b _ hbs
    exact ite_eq_right (fun h => (hbs (congrFun h s).symm).elim)
  · simp

/-- The retained word indices give an ordinary local restriction. A coefficient
of the input already vanishes if its indices disagree within a group. On all
remaining nonconstant indices at least one local test gives zero. -/
theorem diagonal_restricts_filtered [Fintype G] (group : S → G)
    {L : Type} [Fintype L] (D : Device S L)
    (hpres : ∀ c, IsConstant c → D.out c = D.Q.coeff)
    (hkill : ∀ c, Compatible group Finset.univ c → ¬ IsConstant c → D.out c = 0) :
    ((Raw.diagonal S ℂ L).mul D.Q).Restricts ((groupTensor group Finset.univ L).mul D.R) := by
  classical
  let N : Control.Map (fun _ : S => Unit × L) D.R.Leg D.Q.Leg := fun i p => D.M i p.2
  refine ⟨fun s => Control.retainMap N s (), ?_⟩
  intro (y : ∀ s, L × D.Q.Leg s)
  let c : S → L := fun s => (y s).1
  let b : ∀ s, D.Q.Leg s := fun s => (y s).2
  change (Raw.diagonal S ℂ L).coeff c * D.Q.coeff b =
    Control.eval (Control.retainMap N) (fun _ => ())
      ((groupTensor group Finset.univ L).mul D.R).coeff y
  rw [Control.eval_retainMap N (fun _ => ()) ((groupTensor group Finset.univ L).mul D.R).coeff y]
  change _ = ∑ a, ((if Compatible group Finset.univ c then (1 : ℂ) else 0) * D.R.coeff a) *
    ∏ s, D.M s (c s) (b s) (a s)
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  change _ = (if Compatible group Finset.univ c then (1 : ℂ) else 0) * D.out c b
  rw [diagonal_coeff]
  by_cases he : IsConstant c
  · have hm : Compatible group Finset.univ c := fun s t _ _ => he s t
    simp [he, hm, hpres c he]
  · by_cases hm : Compatible group Finset.univ c
    · simp [he, hm, hkill c hm he]
    · simp [he, hm]

/-- Monotonicity of the spectral point applied to the restriction, followed by
the log-price laws for word labels and independent resources. -/
theorem diagonal_price_bound [Fintype G] [DecidableEq S] [DecidableEq G]
    (group : S → G) (hsur : Function.Surjective group)
    {L : Type} [Fintype L] [Nonempty L] (D : Device S L)
    (hpres : ∀ c, IsConstant c → D.out c = D.Q.coeff)
    (hkill : ∀ c, Compatible group Finset.univ c → ¬ IsConstant c → D.out c = 0) :
    (1 - ∑ j, maskDiagonalPrice φ 1 (fiber group j)) * Real.logb 2 (Fintype.card L) ≤
      D.cost φ := by
  classical
  have h := rawLogPrice_mono φ (by norm_num : (0 : ℝ) ≤ 1)
    (diagonal_restricts_filtered group D hpres hkill)
  have dne : (Raw.diagonal S ℂ L).coeff ≠ 0 := by
    let l : L := Classical.choice inferInstance
    intro hz
    have H := congrFun hz (fun _ => l)
    change (Raw.diagonal S ℂ L).coeff (fun _ => l) = 0 at H
    rw [diagonal_coeff] at H
    simp [IsConstant] at H
  rw [rawLogPrice_mul φ 1 _ _ dne D.Q_ne, rawLogPrice_mul φ 1 _ _
    (groupTensor_ne_zero group Finset.univ L) D.R_ne] at h
  have hdf : rawLogPrice φ 1 (Raw.diagonal S ℂ L) = Real.logb 2 (Fintype.card L) := by
    have hv := map_natCast (normalizedSpectrum.toRingHom φ) (Fintype.card L)
    change φ.val (Fintype.card L : TensorClass.{0} S ℂ) = (Fintype.card L : NNReal) at hv
    simp [rawLogPrice, ofRaw_diagonal_eq_natCast, hv]
  rw [hdf] at h
  have hm := groupTensor_price_le φ group hsur Finset.univ L
  have price (j : G) : rawLogPrice φ 1 (Raw.maskDiagonal ℂ (fiber group j) L) =
      maskDiagonalPrice φ 1 (fiber group j) * Real.logb 2 (Fintype.card L) := by
    have hh := ofRaw_maskDiagonal_equiv (K := ℂ) (fiber group j) (fiber_nonempty hsur j)
      (Fintype.equivFin L)
    calc
      _ = rawLogPrice φ 1 (Raw.maskDiagonal ℂ (fiber group j) (Fin (Fintype.card L))) :=
        congrArg (fun x => (1 : ℝ) * Real.logb 2 (φ.val x : ℝ)) hh
      _ = _ := rawLogPrice_maskDiagonal φ 1 _ (fiber_nonempty hsur j) Fintype.card_pos
  simp_rw [price] at hm
  rw [← Finset.sum_mul] at hm
  unfold Device.cost
  linarith


/-- Proposition 2.1 for the two-anchor forcing rules. One fixed device for
each rule is used once at each coordinate. The index type for the diagonal
is small even when the coordinate alphabet lies in a higher universe. -/
theorem wordComparison [DecidableEq S] {r k : ℕ} {α : Type*}
    (group : S → Fin r) (hsur : Function.Surjective group)
    (A B : Fin r) (hAB : A ≠ B) (W : Finset (Fin k → α))
    (hW : W.Nonempty) (hfree : WordFree r W) (cost : Rule (Fin r) → ℝ)
    (tests : ∀ q ∈ anchorRules A B, ∃ D : Device S α, D.cost φ ≤ cost q ∧
      (∀ x, D.out (fun _ => x) = D.Q.coeff) ∧
      ∀ f : Fin r → α, ¬ q.Holds f → D.out (f ∘ group) = 0) :
    (1 - ∑ j, maskDiagonalPrice φ 1 (fiber group j)) * Real.logb 2 W.card ≤
      (k : ℝ) * ∑ q ∈ anchorRules A B, cost q := by
  classical
  let Q := ↥(anchorRules A B)
  let L := Fin W.card
  let : Nonempty L := Fin.pos_iff_nonempty.mp (Finset.card_pos.mpr hW)
  let e : L ≃ W := W.equivFin.symm
  let word (i : L) : Fin k → α := (e i).val
  have inj : Function.Injective word := Subtype.val_injective.comp e.injective
  have hw (i : L) : word i ∈ W := (e i).property
  choose D hcost hpres hkill using fun q : Q => tests q.val q.property
  let test (z : Fin k × Q) : Device S L := (D z.2).pre (fun a => word a z.1)
  let bad (z : Fin k × Q) (c : S → L) := ∃ v : Fin r → L,
      c = v ∘ group ∧ ¬ z.2.val.Holds (fun i => word (v i) z.1)
  have hg (z : Fin k × Q) (c : S → L) (hc : IsConstant c) :
      (test z).out c = (test z).Q.coeff := by
    let s₀ : S := Classical.choice inferInstance
    change (D z.2).out (fun s => word (c s) z.1) = (D z.2).Q.coeff
    have he : (fun s => word (c s) z.1) = (fun _ => word (c s₀) z.1) :=
      funext fun s => congrArg (fun x => word x z.1) (hc s s₀)
    rw [he, hpres]
  have hb (z : Fin k × Q) (c : S → L) (hc : bad z c) : (test z).out c = 0 := by
    obtain ⟨v, rfl, hv⟩ := hc
    exact hkill z.2 (fun i => word (v i) z.1) hv
  obtain ⟨T, hprice, hpass, hfail⟩ := parallel_tests φ Finset.univ test IsConstant bad
    (fun z _ => hg z) (fun z _ => hb z)
  have hd (c : S → L) (hm : Compatible group Finset.univ c) (hc : ¬ IsConstant c) :
      T.out c = 0 := by
    choose rep hrep using hsur
    let v : Fin r → L := c ∘ rep
    have he : c = v ∘ group := funext fun s =>
      hm s (rep (group s)) (Finset.mem_univ _) (hrep _).symm
    have hnc : ¬ IsConstant (fun i => word (v i)) := by
      intro hconstant
      apply hc
      intro s t
      rw [congrFun he s, congrFun he t]
      exact inj (hconstant (group s) (group t))
    obtain ⟨i, q, hq, hqv⟩ := exists_violated_anchorRule hfree hAB (fun g => word (v g))
      (fun g => hw (v g)) hnc
    exact hfail (i, ⟨q, hq⟩) (Finset.mem_univ _) c ⟨v, he, hqv⟩
  have hdiag := diagonal_price_bound φ group hsur T hpass hd
  rw [hprice] at hdiag
  have hcst : ∑ z : Fin k × Q, (test z).cost φ ≤ (k : ℝ) * ∑ q ∈ anchorRules A B, cost q := by
    calc
      _ ≤ ∑ z : Fin k × Q, cost z.2.val := Finset.sum_le_sum fun z _ => hcost z.2
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp [Q, Finset.sum_attach]
  exact (by simpa [L] using hdiag.trans hcst)

end Comparison
end Sunflower
end Combinatorics
end OAI
end
end

section
-- module Solutions.OAIQ552.Sunflower_Copy
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Placement.instNontrivialSiteQ552
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.maskDiagonalPrice_univ _root_.OAI.Combinatorics.Sunflower.spectralValue_add _root_.OAI.Combinatorics.Sunflower.spectralValue_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The single-target convex-hull copying construction. A shared binary string indexed
by the alphabet supplies a sign at each possible label. Deleting the control position
at each source leaves a shared string just one bit shorter. -/

noncomputable section
open scoped Classical BigOperators
open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Copy

private theorem sign_average {n : ℕ} (i j : Fin (n + 1)) (v : Bits n) :
    (∑ b : Bool, sign b / 2 * sign ((i.insertNth (α := fun _ ↦ Bool) b v) j)) =
      if i = j then 1 else 0 := by
  cases j using i.succAboveCases with
  | x => norm_num [Fintype.sum_bool, sign]
  | p j =>
    simp only [Fin.insertNth_apply_succAbove, Fin.ne_succAbove, ite_false, if_false, Fintype.sum_bool]
    cases v j <;> norm_num [sign]

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem basis_product {P : Finset I} {z s₀ : I} (h₀ : s₀ ∈ P)
    {n : ℕ} (control : I → Fin (n+1)) (i : Fin (n+1)) (hc : ∀ s ∈ P, control s = i)
    (x : ∀ s, (returned P n).Leg s) (t : Bits (n+1)) :
    (∏ s, matrix P z s₀ n s (control s) (x s) (fun _ ↦ t)) =
      (if x = (fun _ _ ↦ i.removeNth t) then 1 else 0) *
      (sign (t i) / 2) * sign (t (control z)) := by
  classical
  have hlocal (s : I) :
      matrix P z s₀ n s (control s) (x s) (fun _ ↦ t) =
        (if (∀ h : s ∈ P, x s h = i.removeNth t) then 1 else 0) *
        (if s = s₀ then sign (t i) / 2 else 1) *
        (if s = z then sign (t (control z)) else 1) := by
    by_cases h : s ∈ P
    · have hi := hc s h
      have h' : s ∈ insert z P := Finset.mem_insert_of_mem h
      by_cases hz : s = z
      · subst s; simp [matrix, hi, h']
      · simp [matrix, hi, h', hz]
    · have hne : s ≠ s₀ := fun he ↦ h (he ▸ h₀)
      by_cases hz : s = z
      · subst s; simp [matrix, h, hne]
      · simp [matrix, h, hne, hz]
  simp_rw [hlocal]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fintype.prod_boole]
  have hh : (∀ s (h : s ∈ P), x s h = i.removeNth t) ↔ x = (fun _ _ ↦ i.removeNth t) :=
    ⟨fun H ↦ funext fun s ↦ funext fun h ↦ H s h, fun H ↦ by rw [H]; simp⟩
  simp [hh]

private theorem sum_delete {n : ℕ} (i j : Fin (n+1)) (u : Bits n → ℂ) :
    (∑ t : Bits (n+1), u (i.removeNth t) * (sign (t i) / 2) * sign (t j)) =
      (if i = j then 1 else 0) * ∑ v, u v := by
  classical
  let term (t : Bits (n+1)) := u (i.removeNth t) * (sign (t i) / 2) * sign (t j)
  let e := Fin.insertNthEquiv (fun _ : Fin (n+1) ↦ Bool) i
  calc
    _ = ∑ bv : Bool × Bits n, term (e bv) := (e.sum_comp term).symm
    _ = ∑ v : Bits n, ∑ b : Bool, term (e (b,v)) :=
      (Fintype.sum_prod_type _).trans Finset.sum_comm
    _ = ∑ v : Bits n, u v * (if i = j then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      calc
        _ = ∑ b : Bool, u v * (sign b / 2 * sign ((i.insertNth (α := fun _ ↦ Bool) b v) j)) := by
          apply Finset.sum_congr rfl
          intro b _
          change u (i.removeNth (i.insertNth (α := fun _ ↦ Bool) b v)) *
            (sign ((i.insertNth (α := fun _ ↦ Bool) b v) i) / 2) * _ = _
          simp only [Fin.removeNth_insertNth, Fin.insertNth_apply_same, mul_assoc]
          rfl
        _ = _ := by rw [← Finset.mul_sum, sign_average]
    _ = _ := (Finset.sum_mul _ _ _).symm.trans (mul_comm _ _)

private theorem deleted_sum {P : Finset I} {z s₀ : I} (h₀ : s₀ ∈ P) {n : ℕ}
    (control : I → Fin (n+1)) (i : Fin (n+1)) (hc : ∀ s ∈ P, control s = i)
    (x : ∀ s, (returned P n).Leg s) :
    (∑ t : Bits (n+1), ∏ s, matrix P z s₀ n s (control s) (x s) (fun _ ↦ t)) =
      (if i = control z then 1 else 0) * (returned P n).coeff x := by
  classical
  calc
    _ = ∑ t : Bits (n+1), (if x = (fun _ _ ↦ i.removeNth t) then 1 else 0) *
        (sign (t i) / 2) * sign (t (control z)) :=
      Finset.sum_congr rfl (fun t _ ↦ basis_product h₀ control i hc x t)
    _ = _ := by
      simp only [returned, Raw.maskDiagonal, Crossing.basisTensor]
      convert sum_delete i (control z)
        (fun v ↦ if x = (fun (s : I) (_ : s ∈ P) ↦ v) then 1 else 0) using 1
      all_goals try with_reducible_and_instances rfl
      all_goals congr 1
      apply Finset.sum_congr
      · ext t
        simp
      · intro t _
        split_ifs with h₁ h₂ h₂
        · rfl
        · exact (h₂ (h₁.trans (by funext s h; rfl))).elim
        · exact (h₁ (h₂.trans (by funext s h; rfl))).elim
        · rfl

/-- The coefficient identity for the controlled conversion. It gives a basis vector
at the target, tensored with the returned partial diagonal, on the common-source promise. -/
theorem matrix_apply {P : Finset I} {z s₀ : I} (h₀ : s₀ ∈ P) {n : ℕ}
    (control : I → Fin (n+1)) (i : Fin (n+1)) (hc : ∀ s ∈ P, control s = i)
    (x : ∀ s, (returned P n).Leg s) :
    contract (fun s ↦ matrix P z s₀ n s (control s)) (input P z n).coeff x =
      (if i = control z then 1 else 0) * (returned P n).coeff x := by
  classical
  exact (contract_maskDiagonal (K := ℂ) (B := fun s ↦ (returned P n).Leg s)
    (insert z P) (Bits (n+1)) (fun s ↦ matrix P z s₀ n s (control s)) x).trans
      (deleted_sum h₀ control i hc x)

variable [Nonempty I]

private theorem price_bits (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    (c : ℝ) {P : Finset I} (hP : P.Nonempty) (n : ℕ) :
    rawLogPrice φ c (Raw.maskDiagonal ℂ P (Fin n → Bool)) = maskDiagonalPrice φ c P * n := by
  classical
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  let e : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq hcard
  have hp : rawLogPrice φ c (Raw.maskDiagonal ℂ P (Fin n → Bool)) =
      rawLogPrice φ c (Raw.maskDiagonal ℂ P (Fin (2 ^ n))) :=
    congrArg (fun x ↦ c * Real.logb 2 (φ.val x : ℝ)) (ofRaw_maskDiagonal_equiv P hP e)
  rw [hp, rawLogPrice_maskDiagonal φ c P hP (by positivity)]
  simp [Real.logb_pow]

/-- When adjoining the target preserves the diagonal price, testing an alphabet
of any size costs exactly the price of one extra source bit. -/
theorem cost_eq {P : Finset I} {z : I}
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop)) (hP : P.Nonempty)
    (c : ℝ) (h : maskDiagonalPrice φ c (insert z P) = maskDiagonalPrice φ c P) (n : ℕ) :
    rawLogPrice φ c (input P z n) - rawLogPrice φ c (returned P n) = maskDiagonalPrice φ c P := by
  unfold input returned
  rw [price_bits φ c (Finset.insert_nonempty z P), price_bits φ c hP, h]
  push_cast
  ring

end Copy
end Sunflower
end Combinatorics
end OAI
end
end

section
-- module Solutions.OAIQ552.Sunflower_Correction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The error correction in one equality-test step. A row of the output contains
a proposed direction at each site. At a target this row and the external symbol
determine the row to read from the first broadcast, and its direction selects
the local map of the return broadcast. -/

open scoped Classical BigOperators
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

noncomputable section

namespace OAI
namespace Combinatorics
namespace Sunflower

variable {I : Type*} [Fintype I] {A D : Type}

/-- A nonzero direction survives exactly when all its local labels agree with
the announced difference. -/
private theorem sum_label_eq_indicator [Fintype D]
    (K : Finset I) (hK : K.Nonempty) (code : D → A) (hc : Function.Injective code)
    (q : ∀ i, MaskLeg K D i) (z : A) :
    (∑ d : D, if code d = z then (if q = (fun _ _ => d) then (1 : ℂ) else 0) else 0) =
      if ∀ i (h : i ∈ K), code (q i h) = z then 1 else 0 := by
  classical
  obtain ⟨j,hj⟩ := hK
  by_cases ha : ∀ i (h : i ∈ K), code (q i h) = z
  · let d := q j hj
    have hd : code d = z := ha j hj
    have hq : q = fun _ _ => d := by
      funext i hi
      exact hc ((ha i hi).trans hd.symm)
    rw [ite_eq_left ha]
    rw [Finset.sum_eq_single d]
    · simp [hd, hq]
    · intro e _ he
      exact ite_eq_right (fun h => he (hc (h.trans hd.symm)))
    · simp
  · rw [ite_eq_right ha]
    apply Finset.sum_eq_zero
    intro d _
    by_cases hd : code d = z
    · have hn : q ≠ (fun _ _ => d) := by
        intro h
        apply ha
        intro i hi
        simpa [h] using hd
      simp [hd, hn]
    · simp [hd]

/-- Two common-label broadcasts implement the nonzero correction term.
The label decoder may omit a symbol, as it does for the omitted zero direction
in a binary matching. -/
theorem correction_maps_general [Fintype D]
    (P T : Finset I) (hT : T.Nonempty)
    (code : D → A) (hc : Function.Injective code)
    (decode : D → A → A) (delta : A → A → A)
    (hdecode : ∀ p x y, decode p y = x ↔ code p = delta x y)
    (R₁ Q₁ R₂ Q₂ : Raw.{0} I ℂ)
    (M : Control.Map (fun _ : I => A) R₁.Leg (fun i => Q₁.Leg i × MaskLeg T A i))
    (N : Control.Map (fun _ : I => A) R₂.Leg (fun i => Q₂.Leg i × MaskLeg P A i))
    (hM : ∀ x c, (∀ i ∈ P, c i = x) → ∀ o,
      Control.eval M c R₁.coeff o =
        Q₁.coeff (fun i => (o i).1) * (if (fun i => (o i).2) = (fun _ _ => x) then 1 else 0))
    (hN : ∀ x c, (∀ i ∈ T, c i = x) → ∀ o,
      Control.eval N c R₂.coeff o =
        Q₂.coeff (fun i => (o i).1) * (if (fun i => (o i).2) = (fun _ _ => x) then 1 else 0)) :
    ∃ W : Control.Map (fun _ : I => A) (R₁.mul R₂).Leg
      (fun i => (Q₁.mul Q₂).Leg i × MaskLeg (P ∪ T) D i),
      ∀ x y c, (∀ i ∈ P, c i = x) → (∀ i ∈ T, c i = y) → ∀ o,
        Control.eval W c (R₁.mul R₂).coeff o =
          (Q₁.mul Q₂).coeff (fun i => (o i).1) *
          ∑ p : D, if code p = delta x y then
            (if (fun i => (o i).2) = (fun _ _ => p) then 1 else 0) else 0 := by
  classical
  let left (i : I) (c : A) (q : MaskLeg (P ∪ T) D i) : MaskLeg T A i :=
    fun hi => decode (q (Finset.mem_union_right P hi)) c
  let right (i : I) (q : MaskLeg (P ∪ T) D i) : MaskLeg P A i :=
    fun hi => code (q (Finset.mem_union_left T hi))
  let control (i : I) (c : A) (q : MaskLeg (P ∪ T) D i) :=
    if hi : i ∈ T then code (q (Finset.mem_union_right P hi)) else c
  refine ⟨fun i c o a =>
    M i c (o.1.1, left i c o.2) a.1 *
      N i (control i c o.2) (o.1.2, right i o.2) a.2, ?_⟩
  intro x y c hP hT' o
  let q (i : I) := (o i).2
  let a₁ (i : I) := ((o i).1.1, left i (c i) (q i))
  let a₂ (i : I) := ((o i).1.2, right i (q i))
  let c₂ (i : I) := control i (c i) (q i)
  have hfac :
      Control.eval (fun i c o a =>
        M i c (o.1.1, left i c o.2) a.1 *
        N i (control i c o.2) (o.1.2, right i o.2) a.2) c (R₁.mul R₂).coeff o =
        Control.eval M c R₁.coeff a₁ * Control.eval N c₂ R₂.coeff a₂ := by
    exact contract_mul (fun i => M i (c i)) (fun i => N i (c₂ i))
      R₁.coeff R₂.coeff (fun i => (a₁ i, a₂ i))
  rw [hfac, hM x c hP]
  rw [sum_label_eq_indicator (P ∪ T) (hT.mono (Finset.subset_union_right)) code hc q]
  let z := delta x y
  have ht : ((fun i => (a₁ i).2) = fun _ _ => x) ↔
      ∀ i (hi : i ∈ T), code (q i (Finset.mem_union_right P hi)) = z := by
    constructor
    · intro hh i hi
      apply (hdecode _ x y).1
      rw [← hT' i hi]
      exact congrFun (congrFun hh i) hi
    · intro hh
      funext i hi
      change decode _ (c i) = x
      rw [hT' i hi]
      exact (hdecode _ x y).2 (hh i hi)
  have hp : ((fun i => (a₂ i).2) = fun _ _ => z) ↔
      ∀ i (hi : i ∈ P), code (q i (Finset.mem_union_left T hi)) = z := by
    constructor
    · exact fun hh i hi => congrFun (congrFun hh i) hi
    · exact fun hh => funext fun i => funext (hh i)
  have hu : (∀ i (hi : i ∈ P ∪ T), code (q i hi) = z) ↔
      ((∀ i (hi : i ∈ P), code (q i (Finset.mem_union_left T hi)) = z) ∧
        (∀ i (hi : i ∈ T), code (q i (Finset.mem_union_right P hi)) = z)) := by
    constructor
    · exact fun h => ⟨fun i hi => h i _, fun i hi => h i _⟩
    · rintro ⟨p,t⟩ i hi
      rcases Finset.mem_union.1 hi with hip | hit
      · exact p i hip
      · exact t i hit
  rw [if_congr ht rfl rfl]
  by_cases h : ∀ i (hi : i ∈ T), code (q i (Finset.mem_union_right P hi)) = z
  · have hc₂ : ∀ i ∈ T, c₂ i = z := by
      intro i hi
      simpa [c₂, control, hi] using h i hi
    rw [ite_eq_left h, hN z c₂ hc₂, if_congr hp rfl rfl]
    change _ = _ * (if ∀ i (hi : i ∈ P ∪ T), code (q i hi) = z then 1 else 0)
    rw [if_congr hu rfl rfl]
    rw [if_congr (and_iff_left h) rfl rfl]
    simp only [mul_one, mul_assoc, Raw.mul, a₁, a₂]
  · have hn : ¬ ∀ i (hi : i ∈ P ∪ T), code (q i hi) = z := fun H => h (hu.1 H).2
    rw [ite_eq_right h, ite_eq_right hn]
    simp only [mul_zero, zero_mul]

private theorem binary_decode {b : ℕ} (p : Binary.Direction b) (x y : Binary.Word b) :
    p.val + y = x ↔ p.val = x + y := by
  have bit : ∀ a v w : ZMod 2, a + w = v ↔ a = v + w := by decide
  exact ⟨fun h => funext fun i => (bit _ _ _).mp (congrFun h i),
    fun h => funext fun i => (bit _ _ _).mpr (congrFun h i)⟩

/-- Pairing the forward and return broadcasts produces the binary correction. -/
theorem correction_maps {J : Type} [Fintype J] [DecidableEq J] {b : ℕ}
    (P T : Finset J) (hT : T.Nonempty)
    (R₁ Q₁ R₂ Q₂ : Raw.{0} J ℂ)
    (h₁ : Broadcasts P T (Binary.Word (b+1)) R₁ Q₁)
    (h₂ : Broadcasts T P (Binary.Word (b+1)) R₂ Q₂) :
    CorrectionMaps P T b (R₁.mul R₂) (Q₁.mul Q₂) := by
  classical
  obtain ⟨M,hM⟩ := h₁
  obtain ⟨N,hN⟩ := h₂
  obtain ⟨W,hW⟩ := correction_maps_general (A := Binary.Word (b+1)) (D := Binary.Direction (b+1))
    P T hT Subtype.val Subtype.val_injective
    (fun p y => p.val + y) (· + ·) (binary_decode (b := b+1)) R₁ Q₁ R₂ Q₂ M N
    (fun x c hc o => by
      rw [hM x c hc o]
      split_ifs <;> rfl)
    (fun x c hc o => by
      rw [hN x c hc o]
      split_ifs <;> rfl)
  refine ⟨W, ?_⟩
  intro x y c hp ht o
  refine (hW x y c hp ht o).trans ?_
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> try rfl
  all_goals
    rename_i h₁ h₂
    first | exact False.elim (h₂ h₁) | exact False.elim (h₁ h₂)

private theorem nonzero_product {J : Type} [Fintype J] [Nonempty J] (X Y : Raw.{0} J ℂ)
    (hX : X.coeff ≠ 0) (hY : Y.coeff ≠ 0) : (X.mul Y).coeff ≠ 0 := by
  apply (ofRaw_eq_zero_iff _).not.mp
  rw [ofRaw_mul]
  exact mul_ne_zero ((ofRaw_eq_zero_iff _).not.mpr hX) ((ofRaw_eq_zero_iff _).not.mpr hY)

/-- The positive gap reduces the cost slope of the two broadcasts below the
price of the shared correction index once the fixed parameter is large enough. -/
theorem exists_correction {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J ℂ → _ → Prop))
    (P T : Finset J) (hP : P.Nonempty) (hT : T.Nonempty) (hPT : Disjoint P T)
    {h : ℕ} (hh : 0 < h) (b : ℕ) :
    ∃ U V : Raw.{0} J ℂ, U.coeff ≠ 0 ∧ V.coeff ≠ 0 ∧ CorrectionMaps P T b U V ∧
      rawLogPrice φ 1 U - rawLogPrice φ 1 V ≤
        (maskDiagonalPrice φ 1 (P ∪ T) -
          (maskDiagonalPrice φ 1 P + maskDiagonalPrice φ 1 T - maskDiagonalPrice φ 1 (P ∪ T)) +
          12 / (h : ℝ)) * (b+1 : ℕ) + 2 * broadcastOverhead (Fintype.card J) h := by
  classical
  obtain ⟨R₁,Q₁,hR₁,hQ₁,hB₁,e₁⟩ :=
    exists_broadcast (A := Binary.Word (b+1)) φ P T hP hT hPT hh _ (Binary.card_word _)
  obtain ⟨R₂,Q₂,hR₂,hQ₂,hB₂,e₂⟩ :=
    exists_broadcast (A := Binary.Word (b+1)) φ T P hT hP hPT.symm hh _ (Binary.card_word _)
  refine ⟨_, _, nonzero_product _ _ hR₁ hR₂, nonzero_product _ _ hQ₁ hQ₂,
    correction_maps P T hT R₁ Q₁ R₂ Q₂ hB₁ hB₂, ?_⟩
  rw [rawLogPrice_mul φ 1 _ _ hR₁ hR₂, rawLogPrice_mul φ 1 _ _ hQ₁ hQ₂]
  rw [Finset.union_comm T P] at e₂
  linear_combination e₁ + e₂

end Sunflower
end Combinatorics
end OAI
end
end

section
-- module Solutions.OAIQ552.Sunflower_Filter
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.spectralValue_add _root_.OAI.Combinatorics.Sunflower.spectralValue_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One recursive step of the binary equality filter

The first input block preserves a shared direction and runs the smaller filter on the
pair names in that direction. The second block removes the direction left by a mismatch.
-/

open scoped Classical BigOperators
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower

noncomputable section

open Binary Control

variable {I : Type*} [Fintype I]

private theorem matchMap_eval {P T : Finset I} {b : ℕ} {R Q : Raw.{0} I ℂ}
    (V : Raw.{0} I ℂ) (M : Map (fun _ : I => Word b) R.Leg Q.Leg)
    (hM : ∀ x y (c : I → Word b), (∀ i ∈ P, c i = x) → (∀ i ∈ T, c i = y) → ∀ o,
      eval M c R.coeff o = if x = y then Q.coeff o else 0)
    (x y : Word (b+1)) (c : I → Word (b+1))
    (hcP : ∀ i ∈ P, c i = x) (hcT : ∀ i ∈ T, c i = y) :
    let K := P ∪ T
    let D := Raw.maskDiagonal ℂ K (Direction (b+1))
    ∀ o : ∀ i, (Q.mul (V.mul D)).Leg i,
      eval (matchMap K V M) c (R.mul (V.mul D)).coeff o =
        Q.coeff (fun i => (o i).1) * V.coeff (fun i => (o i).2.1) *
        ∑ p : Direction (b+1), if pairName p x = pairName p y then
          (if (fun i => (o i).2.2) = (fun _ _ => p) then 1 else 0) else 0 := by
  classical
  intro K D o
  let dir (i : I) := readDir (K := K) i (o i).2.2
  let names (i : I) := pairName (dir i) (c i)
  let N := pre (fun i w => pairName (dir i) w) M
  have h :
      eval (matchMap K V M) c (R.mul (V.mul D)).coeff o =
        eval M names R.coeff (fun i => (o i).1) *
          (V.coeff (fun i => (o i).2.1) * D.coeff (fun i => (o i).2.2)) := by
    calc
      _ = eval (prodMap N idMap) c (R.mul (V.mul D)).coeff o := by
        apply eval_congr_at
        intros
        rfl
      _ = _ := by
        change eval (prodMap N idMap) c
          (fun a => R.coeff (fun i => (a i).1) * (V.mul D).coeff (fun i => (a i).2)) o = _
        erw [eval_prodMap N idMap c R.coeff (V.mul D).coeff o, eval_idMap]
        rfl
  rw [h]
  dsimp only [D, Raw.maskDiagonal, Crossing.basisTensor]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : (fun i => (o i).2.2) = (fun _ _ => p)
  · have hd (i) (hi : i ∈ K) : dir i = p := by
      simp [dir, readDir, hi, congrFun hp i]
    have hP (i) (hi : i ∈ P) : names i = pairName p x := by
      simp [names, hd i (Finset.mem_union_left T hi), hcP i hi]
    have hT (i) (hi : i ∈ T) : names i = pairName p y := by
      simp [names, hd i (Finset.mem_union_right P hi), hcT i hi]
    rw [hM _ _ names hP hT]
    by_cases hxy : pairName p x = pairName p y <;> simp [hp, hxy]
  · by_cases hn : pairName p x = pairName p y
    all_goals simp only [hn, ↓reduceIte]
    all_goals repeat' split
    all_goals first | contradiction | simp
    exact Or.inr (ite_eq_right hp)

/-- Zero-bit labels are all equal, so the scalar identity is the starting filter. -/
theorem equalityMaps_one (P T : Finset I) :
    EqualityMaps P T (Word 0) (Raw.one I ℂ) (Raw.one I ℂ) := by
  refine ⟨idMap, fun x y c _ _ o => ?_⟩
  simp [Subsingleton.elim x y]

/-- A direct sum runs the smaller filter in each matching direction and
subtracts its unique erroneous output on unequal inputs. -/
theorem filter_step_maps (j : I) {P T : Finset I} {b : ℕ} {R Q U V : Raw.{0} I ℂ}
    (hM : EqualityMaps P T (Word b) R Q) (hC : CorrectionMaps P T b U V) :
    let D := Raw.maskDiagonal ℂ (P ∪ T) (Direction (b+1))
    EqualityMaps P T (Word (b+1)) ((R.mul (V.mul D)).add (Q.mul U)) (Q.mul (V.mul D)) := by
  classical
  intro D
  obtain ⟨M, hM⟩ := hM
  obtain ⟨C, hC⟩ := hC
  let L := matchMap (P ∪ T) V M
  let N := prodMap (idMap (A := Q.Leg)) C
  refine ⟨diffMap j L N, fun x y c hcP hcT o => ?_⟩
  erw [eval_diffMap j L N c (R.mul (V.mul D)).coeff (Q.mul U).coeff o]
  rw [show eval L c (R.mul (V.mul D)).coeff o = _ from
    matchMap_eval V M (fun a d e h1 h2 z => by
      have h := hM a d e h1 h2 z
      by_cases h' : a = d <;> simpa [h'] using h) x y c hcP hcT o]
  change _ - eval (prodMap (idMap (A := Q.Leg)) C) c
    (fun a => Q.coeff (fun i => (a i).1) * U.coeff (fun i => (a i).2)) o = _
  erw [eval_prodMap (idMap (A := Q.Leg)) C c Q.coeff U.coeff o, eval_idMap, hC x y c hcP hcT]
  by_cases he : x = y
  · subst y
    have hn (p : Direction (b+1)) : p.val ≠ 0 := p.property
    simp only [word_add_self, hn, ↓reduceIte, Finset.sum_const_zero, mul_zero, sub_zero]
    dsimp only [Raw.mul, D, Raw.maskDiagonal, Crossing.basisTensor]
    rw [← mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    split
    · exact ite_eq_left ‹_›
    · exact ite_eq_right ‹_›

  · simp only [pairName_eq_iff, he, false_or, ite_false, if_false]
    ring

end
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Summability
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Placement.instNontrivialSiteQ552
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Summing the costs of recursive equality tests -/

namespace OAI
namespace Combinatorics
namespace Sunflower

/-- Each increment uses up at most the difference between two successive
terms of a geometrically decreasing reserve. -/
theorem filterRatio_bounded_of_affine {f : ℕ → ℝ} {A d : ℝ} (hd : 0 < d)
    (hstep : ∀ b : ℕ, f (b + 1) ≤ f b + (2 : ℝ) ^ (A - d * (b : ℝ))) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ b, f b ≤ M := by
  let q := (2 : ℝ) ^ (-d)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hd)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  let reserve := (2 : ℝ) ^ A / (1 - q)
  have hr : reserve * (1 - q) = (2 : ℝ) ^ A := by
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hq.ne')
  have hr₀ : 0 ≤ reserve := div_nonneg (Real.rpow_nonneg (by norm_num) _) (sub_nonneg.mpr hq.le)
  have budget (b : ℕ) : f b + reserve * q ^ b ≤ f 0 + reserve := by
    induction b with
    | zero => simp
    | succ b ih =>
      have h := hstep b
      rw [show A - d * (b : ℝ) = A + -d * (b : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_mul_natCast (by norm_num)] at h
      change f (b + 1) ≤ f b + (2 : ℝ) ^ A * q ^ b at h
      rw [← hr] at h
      rw [pow_succ]
      linarith only [h, ih]
  refine ⟨max 1 (f 0 + reserve), le_max_left .., fun b => ?_⟩
  exact (le_add_of_nonneg_right (mul_nonneg hr₀ (pow_nonneg hq₀ _))).trans
    ((budget b).trans (le_max_right ..))

/-- There are at least `2^b` nonzero matching indices on `b+1` bits. -/
theorem matchingIndex_log_lower (b : ℕ) :
    (b : ℝ) ≤ Real.logb 2 ((2 ^ (b + 1) - 1 : ℕ) : ℝ) := by
  have h : 2 ^ b ≤ 2 ^ (b + 1) - 1 := by
    have hp : 0 < 2 ^ b := pow_pos (by decide) _
    rw [pow_succ]
    omega
  have h' : (2 : ℝ) ^ b ≤ ((2 ^ (b + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast h
  have hp : 0 < ((2 ^ (b + 1) - 1 : ℕ) : ℝ) := (pow_pos (by norm_num) _).trans_le h'
  apply (Real.le_logb_iff_rpow_le (by norm_num) hp).2
  simpa using h'

/-- Dividing a correction by the price of all nonzero matching indices
leaves an exponentially decaying increment. The correction cost is measured
in base-two logarithms. -/
theorem filterIncrement_le_of_cost (b : ℕ) {u v θ d B : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hθ : 0 ≤ θ)
    (hc : Real.logb 2 u - Real.logb 2 v ≤ (θ - d) * ((b : ℝ) + 1) + B) :
    u / (v * ((2 ^ (b + 1) - 1 : ℕ) : ℝ) ^ θ) ≤
      (2 : ℝ) ^ ((B + θ - d) - d * (b : ℝ)) := by
  have hl : 0 < ((2 ^ (b + 1) - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega : b + 1 ≠ 0))
  have hpow := Real.rpow_pos_of_pos hl θ
  apply (Real.logb_le_iff_le_rpow (by norm_num) (div_pos hu (mul_pos hv hpow))).1
  rw [Real.logb_div hu.ne' (mul_pos hv hpow).ne', Real.logb_mul hv.ne' hpow.ne',
    Real.logb_rpow_eq_mul_logb_of_pos hl]
  linarith only [hc, mul_le_mul_of_nonneg_left (matchingIndex_log_lower b) hθ]

/-- For any strictly positive gap a single integral coding parameter makes
the two broadcast overhead slopes strictly smaller than half the gap. -/
theorem exists_broadcastParameter {θ g : ℝ} (hg : 0 < g) :
    ∃ h : ℕ, 1 ≤ h ∧ (12 / (h : ℝ)) * θ < g / 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (24 * θ / g)
  refine ⟨n + 1, by omega, ?_⟩
  have hn' : 24 * θ < (n : ℝ) * g := (div_lt_iff₀ hg).mp hn
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (↑(n + 1) : ℝ))).mpr
  push_cast
  linarith

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_FilterBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A uniform price for testing equality

The resource ratio at each step increases by the cost of one correction divided
by the value of the diagonal of all nonzero directions. A strictly positive
gap makes the resulting increments summable independently of the alphabet.
-/

open scoped Classical BigOperators
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower

noncomputable section

open Binary Control

variable {I : Type*} [Fintype I] [Nonempty I]

private theorem coeff_ne_zero_of_value_pos
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    {X : Raw.{0} I ℂ} (hX : 0 < spectralValue φ X) : X.coeff ≠ 0 := by
  intro h
  simp [spectralValue, (ofRaw_eq_zero_iff X).mpr h, φ.property.1] at hX

omit [Nonempty I] in
/-- A filter remains correct after restricting its controls to an embedded alphabet. -/
theorem EqualityMaps.precompose {P T : Finset I} {R Q : Raw.{0} I ℂ}
    {A B : Type} (e : B ↪ A) (h : EqualityMaps P T A R Q) :
    EqualityMaps P T B R Q := by
  obtain ⟨M, hM⟩ := h
  refine ⟨pre (fun _ => e) M, ?_⟩
  intro x y c hc₁ hc₂ o
  rw [eval_pre, hM (e x) (e y) (fun i => e (c i))
    (fun i hi => congrArg e (hc₁ i hi)) (fun i hi => congrArg e (hc₂ i hi))]
  simp

private theorem bounded_filter_induction
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    (P T : Finset I) (hK : (P ∪ T).Nonempty) {d B : ℝ} (hd : 0 < d)
    (hbase : EqualityMaps P T (Word 0) (Raw.one I ℂ) (Raw.one I ℂ))
    (hstep : ∀ (b : ℕ) (R Q : Raw.{0} I ℂ), EqualityMaps P T (Word b) R Q →
      ∃ U V : Raw.{0} I ℂ, U.coeff ≠ 0 ∧ V.coeff ≠ 0 ∧
        rawLogPrice φ 1 U - rawLogPrice φ 1 V ≤
          (maskDiagonalPrice φ 1 (P ∪ T) - d) * ((b : ℝ) + 1) + B ∧
        let D := Raw.maskDiagonal ℂ (P ∪ T) (Direction (b + 1))
        EqualityMaps P T (Word (b + 1))
          ((R.mul (V.mul D)).add (Q.mul U)) (Q.mul (V.mul D))) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ R Q : Raw.{0} I ℂ, R.coeff ≠ 0 ∧ Q.coeff ≠ 0 ∧
      rawLogPrice φ 1 R - rawLogPrice φ 1 Q ≤ C ∧ EqualityMaps P T (Fin n) R Q := by
  classical
  let θ := maskDiagonalPrice φ 1 (P ∪ T)
  let f : ℕ → ℝ := Nat.rec 1 (fun b f => f + (2 : ℝ) ^ ((B + θ - d) - d * (b : ℝ)))
  have hf (b : ℕ) : f (b + 1) = f b + (2 : ℝ) ^ ((B + θ - d) - d * (b : ℝ)) := rfl
  obtain ⟨M, hM, hbound⟩ := filterRatio_bounded_of_affine hd (fun b => (hf b).le)
  have hlevels (b : ℕ) : ∃ R Q : Raw.{0} I ℂ, R.coeff ≠ 0 ∧ Q.coeff ≠ 0 ∧
      spectralValue φ R / spectralValue φ Q ≤ f b ∧ EqualityMaps P T (Word b) R Q := by
    induction b with
    | zero =>
      have hn : (Raw.one.{0} I ℂ).coeff ≠ 0 := by
        exact fun he => one_ne_zero (congrFun he (fun _ => PUnit.unit))
      refine ⟨_, _, hn, hn, ?_, hbase⟩
      simp [f, (spectralValue_pos φ hn).ne']
    | succ b ih =>
      obtain ⟨R, Q, hR, hQ, hratio, hmaps⟩ := ih
      obtain ⟨U, V, hU, hV, hc, hnext⟩ := hstep b R Q hmaps
      let D := Raw.maskDiagonal ℂ (P ∪ T) (Direction (b+1))
      have hD : D.coeff ≠ 0 := Raw.maskDiagonal_ne_zero _ hK _
      have hvalD : spectralValue φ D = ((2 ^ (b+1) - 1 : ℕ) : ℝ) ^ θ := by
        simpa [D, θ] using spectralValue_maskDiagonal_card φ (P ∪ T) hK (Direction (b+1))
      have hinc := filterIncrement_le_of_cost b (d := d) (B := B) (spectralValue_pos φ hU)
        (spectralValue_pos φ hV) (maskDiagonalPrice_nonneg φ zero_le_one (P ∪ T))
        (by simpa [rawLogPrice, spectralValue] using hc)
      have hR' : 0 < spectralValue φ ((R.mul (V.mul D)).add (Q.mul U)) := by
        simp only [spectralValue_add, spectralValue_mul]
        exact add_pos (mul_pos (spectralValue_pos φ hR)
          (mul_pos (spectralValue_pos φ hV) (spectralValue_pos φ hD)))
          (mul_pos (spectralValue_pos φ hQ) (spectralValue_pos φ hU))
      have hQ' : 0 < spectralValue φ (Q.mul (V.mul D)) := by
        simp only [spectralValue_mul]
        exact mul_pos (spectralValue_pos φ hQ)
          (mul_pos (spectralValue_pos φ hV) (spectralValue_pos φ hD))
      refine ⟨_, _, coeff_ne_zero_of_value_pos φ hR', coeff_ne_zero_of_value_pos φ hQ', ?_, hnext⟩
      rw [spectralRatio_filter_step φ R Q U V D hQ hV hD, hvalD, hf]
      exact add_le_add hratio hinc
  refine ⟨Real.logb 2 M, fun n => ?_⟩
  obtain ⟨R, Q, hR, hQ, hratio, hmaps⟩ := hlevels n
  refine ⟨R, Q, hR, hQ, ?_, hmaps.precompose (alphabetEmbedding n)⟩
  have hposR := spectralValue_pos φ hR
  have hposQ := spectralValue_pos φ hQ
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (div_pos hposR hposQ) (hratio.trans (hbound n))
  simpa [rawLogPrice, spectralValue, Real.logb_div hposR.ne' hposQ.ne'] using hl

/-- Corrections with a strictly smaller slope than the price of the direction
diagonal yield bounded-cost equality filters for every finite alphabet. -/
theorem exists_equality_filter_of_corrections
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    (P T : Finset I) (hK : (P ∪ T).Nonempty) {d B : ℝ} (hd : 0 < d)
    (hcorr : ∀ b : ℕ, ∃ U V : Raw.{0} I ℂ, U.coeff ≠ 0 ∧ V.coeff ≠ 0 ∧
      rawLogPrice φ 1 U - rawLogPrice φ 1 V ≤
        (maskDiagonalPrice φ 1 (P ∪ T) - d) * ((b : ℝ) + 1) + B ∧
      CorrectionMaps P T b U V) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ R Q : Raw.{0} I ℂ, R.coeff ≠ 0 ∧ Q.coeff ≠ 0 ∧
      rawLogPrice φ 1 R - rawLogPrice φ 1 Q ≤ C ∧ EqualityMaps P T (Fin n) R Q := by
  apply bounded_filter_induction φ P T hK hd (B := B)
  · exact equalityMaps_one P T
  · intro b R Q hmaps
    obtain ⟨U, V, hU, hV, hc, hC⟩ := hcorr b
    exact ⟨U, V, hU, hV, hc, filter_step_maps (Classical.choice inferInstance) hmaps hC⟩

end
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Placement_Sites
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Placement.instNontrivialSiteQ552
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.Placement.coe_embedding _root_.OAI.Combinatorics.Sunflower.Placement.image_endsA _root_.OAI.Combinatorics.Sunflower.Placement.image_endsB _root_.OAI.Combinatorics.Sunflower.Placement.position_a _root_.OAI.Combinatorics.Sunflower.Placement.position_b _root_.OAI.Combinatorics.Sunflower.Placement.position_z
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Sites, groups, and fibers for the planar sunflower placement. -/

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Placement

variable {n : ℕ}

private theorem zero_ne_one : (0 : Fin (n + 2)) ≠ 1 := by
  intro h
  have h' := congrArg Fin.val h
  simp at h'

private theorem sat_ne_zero (i : Fin n) : i.succ.succ ≠ (0 : Fin (n + 2)) := by
  intro h
  have h' := congrArg Fin.val h
  simp at h'

private theorem sat_ne_one (i : Fin n) : i.succ.succ ≠ (1 : Fin (n + 2)) := by
  intro h
  have h' := congrArg Fin.val h
  simp at h'

theorem fiber_zero : fiber (0 : Fin (n + 2)) = Finset.univ.image a := by
  ext s
  rcases s with j | (j | i)
  · exact iff_of_true (mem_fiber.mpr (group_a j)) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  · simp [group, a, zero_ne_one.symm]
  · simp [group, a]

theorem fiber_one : fiber (1 : Fin (n + 2)) = Finset.univ.image b := by
  ext s
  rcases s with j | (j | i)
  · simp [group, b]
  · exact iff_of_true (mem_fiber.mpr (group_b j)) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  · simp [group, b, sat_ne_one]

@[simp] theorem fiber_satellite (i : Fin n) : fiber i.succ.succ = {z i} := by
  ext s
  rcases s with j | (j | k)
  · simp [group, z, (sat_ne_zero i).symm]
  · simp [group, z, (sat_ne_one i).symm]
  · simp [group, z]

theorem fiber_nonempty (g : Fin (n + 2)) : (fiber g).Nonempty := by
  refine Fin.cases ?_ (fun g' => ?_) g
  · exact ⟨a 0, mem_fiber.mpr rfl⟩
  refine Fin.cases ?_ (fun i => ?_) g'
  · exact ⟨b 0, mem_fiber.mpr rfl⟩
  · exact ⟨z i, mem_fiber.mpr rfl⟩

theorem group_surjective : Function.Surjective (@group n) :=
  fun g => let ⟨s, hs⟩ := fiber_nonempty g; ⟨s, mem_fiber.mp hs⟩

end Placement
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Planar
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.Placement.coe_embedding _root_.OAI.Combinatorics.Sunflower.Placement.image_endsA _root_.OAI.Combinatorics.Sunflower.Placement.image_endsB _root_.OAI.Combinatorics.Sunflower.Placement.position_a _root_.OAI.Combinatorics.Sunflower.Placement.position_b _root_.OAI.Combinatorics.Sunflower.Placement.position_z
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The finite planar configurations used for the anchor and satellite rules. -/

noncomputable section
open scoped Classical Pointwise
open OAI.LinearAlgebra.SpectralBooks

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Planar

theorem xy_add (x y u v : ℝ) : xy x y + xy u v = xy (x+u) (y+v) := by
  ext i
  fin_cases i <;> rfl

theorem dist_xy (x y u v : ℝ) :
    dist (xy x y) (xy u v) = Real.sqrt ((x-u)^2 + (y-v)^2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]

@[simp] theorem dist_xy_horiz (x u y : ℝ) : dist (xy x y) (xy u y) = |x-u| := by
  simp [dist_xy, Real.sqrt_sq_eq_abs]

@[simp] theorem dist_xy_vert (x y v : ℝ) : dist (xy x y) (xy x v) = |y-v| := by
  simp [dist_xy, Real.sqrt_sq_eq_abs]

theorem meanWidth_congr {S T : Finset Plane} (h : S = T) (hS : S.Nonempty) (hT : T.Nonempty) :
    meanWidth S hS = meanWidth T hT := by subst T; rfl

theorem meanWidth_rectangle (a b c d : ℝ) :
    meanWidth (rectangle a b c d) (rectangle_nonempty ..) = |a-b| + |c-d| := by
  let : DecidableEq Plane := Classical.decEq _
  let H : Finset Plane := {xy a 0,xy b 0}
  let V : Finset Plane := {xy 0 c,xy 0 d}
  have he : H + V = rectangle a b c d := by
    ext z
    simp only [H,V,rectangle,Finset.mem_add,Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, (rfl|rfl), y, (rfl|rfl), rfl⟩ <;> simp [xy_add]
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨_,Or.inl rfl,_,Or.inl rfl, by simp [xy_add]⟩
      · exact ⟨_,Or.inl rfl,_,Or.inr rfl, by simp [xy_add]⟩
      · exact ⟨_,Or.inr rfl,_,Or.inl rfl, by simp [xy_add]⟩
      · exact ⟨_,Or.inr rfl,_,Or.inr rfl, by simp [xy_add]⟩
  have h := meanWidth_add H V (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)
  have hH : H.Nonempty := Finset.insert_nonempty _ _
  have hV : V.Nonempty := Finset.insert_nonempty _ _
  refine (meanWidth_congr he.symm _ (hH.add hV)).trans ?_
  simpa only [H,V,meanWidth_pair,dist_xy_horiz,dist_xy_vert] using h

private theorem vertical_mem_of_convex {C : Set Plane} (hC : Convex ℝ C) {x a y b : ℝ}
    (ha : a ≤ y) (hb : y ≤ b) (h1 : xy x a ∈ C) (h2 : xy x b ∈ C) : xy x y ∈ C := by
  have hseg : y ∈ segment ℝ a b := by rw [segment_eq_Icc (ha.trans hb)]; exact ⟨ha,hb⟩
  obtain ⟨s,t,hs,ht,hst,hy⟩ := hseg
  have h := hC h1 h2 hs ht hst
  have he : s • xy x a + t • xy x b = xy x y := by
    ext i
    fin_cases i
    · change s*x+t*x = x
      rw [← add_mul,hst,one_mul]
    · exact hy
  rwa [he] at h

private theorem horizontal_mem_of_convex {C : Set Plane} (hC : Convex ℝ C) {a x b y : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (h1 : xy a y ∈ C) (h2 : xy b y ∈ C) : xy x y ∈ C := by
  have hseg : x ∈ segment ℝ a b := by rw [segment_eq_Icc (ha.trans hb)]; exact ⟨ha,hb⟩
  obtain ⟨s,t,hs,ht,hst,hx⟩ := hseg
  have h := hC h1 h2 hs ht hst
  have he : s • xy a y + t • xy b y = xy x y := by
    ext i
    fin_cases i
    · exact hx
    · change s*y+t*y = y
      rw [← add_mul,hst,one_mul]
  rwa [he] at h

theorem xy_mem_hull_vpair (x : ℝ) {a y b : ℝ} (ha : a ≤ y) (hb : y ≤ b) :
    xy x y ∈ convexHull ℝ (↑({xy x a, xy x b} : Finset Plane) : Set Plane) :=
  vertical_mem_of_convex (convex_convexHull ℝ _) ha hb
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))

theorem xy_mem_hull_hpair {a x b : ℝ} (y : ℝ) (ha : a ≤ x) (hb : x ≤ b) :
    xy x y ∈ convexHull ℝ (↑({xy a y, xy b y} : Finset Plane) : Set Plane) :=
  horizontal_mem_of_convex (convex_convexHull ℝ _) ha hb
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))

theorem xy_mem_hull_rectangle {a x b c y d : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hc : c ≤ y) (hd : y ≤ d) :
    xy x y ∈ convexHull ℝ (rectangle a b c d : Set Plane) := by
  apply horizontal_mem_of_convex (convex_convexHull ℝ _) ha hb
  all_goals
    apply vertical_mem_of_convex (convex_convexHull ℝ _) hc hd <;>
      apply subset_convexHull ℝ _ <;> simp [rectangle]

private theorem vertical_offset_cost {y t h : ℝ} (hy : y ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hh : t ≤ |h|) :
    y + t^2/4 ≤ Real.sqrt (h^2 + y^2) := by
  apply Real.le_sqrt_of_sq_le
  have hth : t^2 ≤ h^2 := by simpa only [sq_abs] using (sq_le_sq₀ ht0 (abs_nonneg h)).2 hh
  have htt : t^2 ≤ 1 := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hy),
    mul_nonneg (sq_nonneg t) (sub_nonneg.mpr htt)]

theorem meanWidth_triangle_vertical_lower {a z y t : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz : t ≤ |a-z|) :
    1+t^2/4 ≤ meanWidth {xy a 0,xy a 1,xy z y} (Finset.insert_nonempty _ _) := by
  rw [meanWidth_triangle, dist_xy_vert, dist_xy, dist_comm (xy z y), dist_xy]
  have h₁ := vertical_offset_cost (h := a-z) (y := 1-y) (by linarith) ht0 ht1 hz
  have h₂ := vertical_offset_cost (h := a-z) hy1 ht0 ht1 hz
  simp only [zero_sub, neg_sq, abs_neg, abs_one]
  linarith

end Planar
end Sunflower
end Combinatorics
end OAI
end
end

section
-- module Solutions.OAIQ552.Sunflower_Placement
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Placement.instNontrivialSiteQ552
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The planar anchor and satellite placement

The anchor lines are one unit tall and slightly more than one unit apart.
The satellites have evenly spaced heights.  The perturbation of the right
anchor is quadratic in the distance from the left anchor to the satellites. -/

noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks OAI.Combinatorics.Sunflower.Planar

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Placement

variable {n : ℕ}

theorem height_nonneg (j : Fin (n+2)) : 0 ≤ height j := by unfold height; positivity

theorem height_le_one (j : Fin (n+2)) : height j ≤ 1 := by
  rw [height, div_le_one (by positivity)]
  exact_mod_cast Nat.le_of_lt_succ j.isLt

theorem row_spacing {i j : Fin n} (hij : i < j) :
    offset n < height (interior j) - height (interior i) := by
  have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
  simp only [offset, height, interior, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  have d : 0 < (n:ℝ)+1 := by positivity
  field_simp
  linarith

theorem width_eq (S : Finset (Site n)) (h : S.Nonempty) :
    width S = meanWidth (S.map (embedding n)) h.map := by simp [width, h]

private theorem width_of_hull {S : Finset (Site n)} {V : Finset Plane} (hV : V.Nonempty)
    (hVS : V ⊆ S.map (embedding n))
    (hh : (↑(S.map (embedding n)) : Set Plane) ⊆ convexHull ℝ (V : Set Plane)) :
    width S = meanWidth V hV := by
  have hs : S.Nonempty := Finset.map_nonempty.mp (hV.mono hVS)
  rw [width_eq _ hs]
  have h := meanWidth_union_of_subset_convexHull hV hh
  refine (meanWidth_congr ?_ _ _).trans h
  ext p
  simp only [Finset.mem_union]
  exact ⟨Or.inr, fun hp ↦ hp.elim (fun hv ↦ hVS hv) id⟩

@[simp] theorem width_endsA (n : ℕ) : width (endsA n) = 1 := by
  rw [width_eq (endsA n) (Finset.insert_nonempty _ _)]
  simp [meanWidth_pair]
@[simp] theorem width_endsB (n : ℕ) : width (endsB n) = 1 := by
  rw [width_eq (endsB n) (Finset.insert_nonempty _ _)]
  simp [meanWidth_pair]

private theorem position_in_rect (s : Site n) :
    position s ∈ convexHull ℝ (rectangle 0 (spanX n) 0 1 : Set Plane) := by
  have h := (offset_lt_spanX n).le
  have h' := (offset_pos n).le
  rcases s with j | j | i <;> apply xy_mem_hull_rectangle <;>
    first | exact height_nonneg _ | exact height_le_one _ | linarith

private theorem rectangle_eq_ends (n : ℕ) :
    rectangle 0 (spanX n) 0 1 = ((endsA n ∪ endsB n).map (embedding n)) := by
  ext p
  simp only [rectangle, Finset.map_union, image_endsA, image_endsB, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_union]
  tauto

theorem width_of_corners {S : Finset (Site n)} (h : endsA n ∪ endsB n ⊆ S) :
    width S = 1 + spanX n := by
  have hsub : rectangle 0 (spanX n) 0 1 ⊆ S.map (embedding n) := by
    rw [rectangle_eq_ends]
    exact Finset.map_subset_map.mpr h
  have hh : (↑(S.map (embedding n)) : Set Plane) ⊆
      convexHull ℝ (rectangle 0 (spanX n) 0 1 : Set Plane) := by
    intro p hp
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hp
    exact position_in_rect s
  rw [width_of_hull (rectangle_nonempty ..) hsub hh, meanWidth_rectangle]
  simp [abs_of_pos (by linarith [one_lt_spanX n] : 0 < spanX n), add_comm]

@[simp] theorem width_univ (n : ℕ) : width (Finset.univ : Finset (Site n)) = 1 + spanX n :=
  width_of_corners (Finset.subset_univ _)


private theorem width_fiber_of_anchor (u : Fin (n+2) → Site n) (x : ℝ)
    (hu : ∀ j, position (u j) = xy x (height j)) :
    width (Finset.univ.image u) = 1 := by
  have he (j : Fin (n+2)) : xy x (height j) ∈ (Finset.univ.image u).map (embedding n) :=
    Finset.mem_map.mpr ⟨u j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hu _⟩
  have hsub : {xy x 0,xy x 1} ⊆ (Finset.univ.image u).map (embedding n) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simpa only [height_zero] using he 0
    · obtain rfl := Finset.mem_singleton.mp hp
      simpa only [height_top] using he (Fin.last (n+1))
  have hh : (↑((Finset.univ.image u).map (embedding n)) : Set Plane) ⊆
      convexHull ℝ (↑({xy x 0,xy x 1} : Finset Plane) : Set Plane) := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hs
    change position (u j) ∈ _
    rw [hu]
    exact xy_mem_hull_vpair x (height_nonneg _) (height_le_one _)
  rw [width_of_hull (Finset.insert_nonempty _ _) hsub hh, meanWidth_pair]
  simp

@[simp] theorem width_fiber_zero (n : ℕ) : width (fiber (0 : Fin (n+2))) = 1 := by
  rw [fiber_zero]
  exact width_fiber_of_anchor a 0 position_a

@[simp] theorem width_fiber_one (n : ℕ) : width (fiber (1 : Fin (n+2))) = 1 := by
  rw [fiber_one]
  exact width_fiber_of_anchor b (spanX n) position_b

@[simp] theorem width_singleton (s : Site n) : width {s} = 0 := by
  rw [width_eq _ (Finset.singleton_nonempty _)]
  simpa using meanWidth_pair (position s) (position s)

theorem width_groups_sum (n : ℕ) : ∑ g : Fin (n+2), width (fiber g) = 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  norm_num

theorem deficit_pos (n : ℕ) :
    0 < width (Finset.univ : Finset (Site n)) - ∑ g : Fin (n+2), width (fiber g) := by
  rw [width_univ, width_groups_sum]
  linarith [one_lt_spanX n]

theorem bracket_copy (i : Fin n) :
    width (bracket i ∪ {z i}) = width (bracket i) := by
  let V := (bracket i).map (embedding n)
  have hb : (bracket i).Nonempty := Finset.insert_nonempty _ _
  have hV : V.Nonempty := hb.map
  have hV' : V =
      {xy 0 (height (interior i)), xy (spanX n) (height (interior i))} := by simp [V,bracket]
  have hh : (↑(({z i} : Finset _).map (embedding n)) : Set Plane) ⊆
      convexHull ℝ (V : Set Plane) := by
    intro p hp
    have hp' : p = position (z i) := by simpa using hp
    rw [hp', position_z, hV']
    exact xy_mem_hull_hpair _ (offset_pos n).le (offset_lt_spanX n).le
  have hh' := meanWidth_union_of_subset_convexHull hV hh
  rw [width_eq _ (hb.mono Finset.subset_union_left), width_eq _ hb]
  refine (meanWidth_congr ?_ _ _).trans hh'
  ext p
  simp [V]

private theorem triangle_bound (u : Fin (n+2) → Site n) (x : ℝ) (i : Fin n)
    (hu : ∀ j, position (u j) = xy x (height j)) (hx : offset n ≤ |x-offset n|) :
    1 + (offset n)^2/4 ≤ width {z i, u 0, u (Fin.last (n+1))} := by
  rw [width_eq _ (Finset.insert_nonempty _ _)]
  have h := meanWidth_triangle_vertical_lower (a := x) (z := offset n)
    (height_nonneg (interior i)) (height_le_one _)
    (offset_pos n).le (by linarith [offset_le_quarter n]) hx
  refine h.trans_eq (meanWidth_congr ?_ _ _)
  ext p
  simp only [Finset.map_insert,Finset.map_singleton,coe_embedding,hu,height_zero,height_top,
    position_z,Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem gap_left (i : Fin n) :
    0 < width (triA i) + width (endsB n) - width (triA i ∪ endsB n) := by
  have hh : endsA n ∪ endsB n ⊆ triA i ∪ endsB n :=
    Finset.union_subset_union (Finset.subset_insert _ _) (Finset.Subset.refl _)
  rw [width_of_corners hh, width_endsB]
  have h := triangle_bound a 0 i position_a (by simpa using (le_abs_self (offset n)))
  change 1 + (offset n)^2/4 ≤ width (triA i) at h
  unfold spanX
  nlinarith [sq_pos_of_pos (offset_pos n)]

theorem gap_right (i : Fin n) :
    0 < width (triB i) + width (endsA n) - width (triB i ∪ endsA n) := by
  have hh : endsA n ∪ endsB n ⊆ triB i ∪ endsA n := by
    rw [Finset.union_comm]
    exact Finset.union_subset_union (Finset.subset_insert _ _) (Finset.Subset.refl _)
  rw [width_of_corners hh, width_endsA]
  have hx : offset n ≤ |spanX n - offset n| := by
    rw [abs_of_pos (sub_pos.mpr (offset_lt_spanX n))]
    linarith [one_lt_spanX n, offset_le_quarter n]
  have h := triangle_bound b (spanX n) i position_b hx
  change 1 + (offset n)^2/4 ≤ width (triB i) at h
  unfold spanX
  nlinarith [sq_pos_of_pos (offset_pos n)]

theorem gap_satellites {i j : Fin n} (hij : i < j) :
    0 < width (satPair i j) + width (matchPair i j) -
      width (satPair i j ∪ matchPair i j) := by
  have S : (satPair i j).Nonempty := Finset.insert_nonempty _ _
  have M : (matchPair i j).Nonempty := Finset.insert_nonempty _ _
  have hrect : (satPair i j ∪ matchPair i j).map (embedding n) =
      rectangle (offset n) 0 (height (interior i)) (height (interior j)) := by
    ext p
    simp only [satPair,matchPair,rectangle,Finset.map_union,Finset.map_insert,Finset.map_singleton,
      coe_embedding,position_z,position_a,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [width_eq _ S, width_eq _ M, width_eq _ (S.mono Finset.subset_union_left)]
  have he := meanWidth_rectangle (offset n) 0 (height (interior i)) (height (interior j))
  rw [(meanWidth_congr hrect _ (rectangle_nonempty ..)).trans he]
  simp only [satPair,matchPair,Finset.map_insert,Finset.map_singleton,
    coe_embedding,position_z,position_a,meanWidth_pair,dist_xy_vert,
    sub_zero,abs_of_pos (offset_pos n)]
  rw [abs_of_neg (by linarith [row_spacing hij,offset_pos n] :
    height (interior i) - height (interior j) < 0)]
  linarith [row_spacing hij]

end Placement
end Sunflower
end Combinatorics
end OAI
end
end

section
-- module Solutions.OAIQ552.Sunflower_Placement_RuleSites
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Placement.instNontrivialSiteQ552
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Source and target sites of an anchor rule -/

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Placement

variable {n : ℕ} {q : Rule (Fin (n + 2))}

namespace RuleSites

variable (d : RuleSites q)

theorem disjoint (hlt : q.left ≠ q.target) (hrt : q.right ≠ q.target) :
    Disjoint (d.L ∪ d.R) d.T := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx ht
  have he := mem_fiber.mp (d.target_sub ht)
  rcases Finset.mem_union.mp hx with h | h
  · exact hlt ((mem_fiber.mp (d.left_sub h)).symm.trans he)
  · exact hrt ((mem_fiber.mp (d.right_sub h)).symm.trans he)

theorem antecedent_const {α : Type*} (f : Fin (n + 2) → α) (h : f q.left = f q.right) :
    ∀ s ∈ d.L ∪ d.R, f (group s) = f q.left := by
  intro s hs
  rcases Finset.mem_union.mp hs with hL | hR
  · rw [mem_fiber.mp (d.left_sub hL)]
  · rw [mem_fiber.mp (d.right_sub hR), h]

theorem target_const {α : Type*} (f : Fin (n + 2) → α) :
    ∀ s ∈ d.T, f (group s) = f q.target :=
  fun _ hs => congrArg f (mem_fiber.mp (d.target_sub hs))

theorem works_normalize {w v : Finset (Site n) → ℝ} {D : ℝ} (hD : 0 < D)
    (h : ∀ s : Finset (Site n), s.Nonempty → v s = w s / D)
    (hw : d.Works w) : d.Works v := by
  have hp := d.hL.mono (Finset.subset_union_left (s₂ := d.R))
  rcases hw with hg | ⟨s, hs, he⟩
  · left
    rw [h _ hp, h _ d.hT, h _ (hp.mono Finset.subset_union_left), ← add_div, ← sub_div]
    exact div_pos hg hD
  · right
    exact ⟨s, hs, by rw [h _ (Finset.insert_nonempty ..), he, h _ hp]⟩

end RuleSites

end Placement
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Placement_Rules
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Binary.instNonemptyDirectionHAddNatOfNat
attribute [-simp] _root_.OAI.Combinatorics.Sunflower.maskDiagonalPrice_univ _root_.OAI.Combinatorics.Sunflower.spectralValue_add _root_.OAI.Combinatorics.Sunflower.spectralValue_mul _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.groupClass_ofRaw _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_eq_natCast _root_.OAI.LinearAlgebra.SpectralBooks.SiteTensor.ofRaw_diagonal_fin_eq_natCast
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The finite planar placement realizes the geometric condition for every anchor rule
and has a positive global comparison deficit, all in one complex spectral point. -/

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Placement

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

variable {n : ℕ}

private theorem endsA_subset_fiber (n : ℕ) : endsA n ⊆ fiber 0 := by
  simp [endsA, Finset.insert_subset_iff]

private theorem endsB_subset_fiber (n : ℕ) : endsB n ⊆ fiber 1 := by
  simp [endsB, Finset.insert_subset_iff]

theorem exists_rule_sites (q : Rule (Fin (n + 2))) (hq : q ∈ anchorRules 0 1) :
    ∃ d : RuleSites q, d.Works width := by
  apply anchorRules_fin_cases (P := fun q => ∃ d : RuleSites q, d.Works width) _ _ _ _ hq
  · intro i
    refine ⟨⟨{a (interior i)}, {b (interior i)}, {z i}, by simp, by simp, by simp,
        by simp, by simp, by simp⟩, Or.inr ⟨z i, rfl, ?_⟩⟩
    change width (insert (z i) ({a (interior i)} ∪ {b (interior i)})) =
      width ({a (interior i)} ∪ {b (interior i)})
    rw [Finset.singleton_union]
    simpa only [bracket, Finset.union_singleton] using bracket_copy i
  · intro i
    refine ⟨⟨endsA n, {z i}, endsB n, by simp [endsA], by simp, by simp [endsB],
        endsA_subset_fiber n, by simp, endsB_subset_fiber n⟩, Or.inl ?_⟩
    simpa [triA, Finset.union_singleton] using gap_left i
  · intro i
    refine ⟨⟨endsB n, {z i}, endsA n, by simp [endsB], by simp, by simp [endsA],
        endsB_subset_fiber n, by simp, endsA_subset_fiber n⟩, Or.inl ?_⟩
    simpa [triB, Finset.union_singleton] using gap_right i
  · intro i j hij
    refine ⟨⟨{z i}, {z j}, matchPair i j, by simp, by simp, by simp [matchPair],
        by simp, by simp, by simp [matchPair, Finset.insert_subset_iff]⟩, Or.inl ?_⟩
    simpa [satPair] using gap_satellites hij

/-- A fixed complex point and placement for the `n+2` groups, chosen before the
alphabet or word length. -/
theorem exists_priced_placement (n : ℕ) :
    ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Site n) ℂ → _ → Prop),
      0 < 1 - ∑ g : Fin (n + 2), maskDiagonalPrice φ 1 (fiber g) ∧
      ∀ q ∈ anchorRules (0 : Fin (n + 2)) 1,
        ∃ d : RuleSites q, d.Works (maskDiagonalPrice φ 1) := by
  classical
  obtain ⟨φ, hD, hφ⟩ := exists_planar_point (embedding n)
  let D := width (Finset.univ : Finset (Site n))
  have hD' : 0 < D := by simpa [D, width_eq _ Finset.univ_nonempty] using hD
  have price (s : Finset (Site n)) (hs : s.Nonempty) :
      maskDiagonalPrice φ 1 s = width s / D := by
    simpa [maskDiagonalPrice, rawLogPrice, D, width_eq s hs,
      width_eq _ Finset.univ_nonempty] using hφ s hs
  refine ⟨φ, ?_, ?_⟩
  · simp_rw [fun g => price (fiber g) (fiber_nonempty g)]
    rw [← Finset.sum_div, sub_pos, div_lt_one hD']
    exact sub_pos.mp (deficit_pos n)
  · intro q hq
    obtain ⟨d, hd⟩ := exists_rule_sites q hq
    exact ⟨d, d.works_normalize hD' price hd⟩

end Placement
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_PositiveFilter
attribute [-instance] _root_.OAI.Combinatorics.Sunflower.Placement.instNontrivialSiteQ552
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Alphabet-uniform filtering at a positive diagonal gap -/

open scoped Classical
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower

/-- A positive partial-diagonal gap admits equality tests at a common bounded
price for all finite alphabets. Each local matrix uses only its own control. -/
theorem exists_equality_filter {I : Type} [Fintype I] [Nonempty I] [dec : DecidableEq I]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    (P T : Finset I) (hP : P.Nonempty) (hT : T.Nonempty) (hPT : Disjoint P T)
    (hg : 0 < maskDiagonalPrice φ 1 P + maskDiagonalPrice φ 1 T - maskDiagonalPrice φ 1 (P ∪ T)) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ R Q : Raw.{0} I ℂ, R.coeff ≠ 0 ∧ Q.coeff ≠ 0 ∧
      rawLogPrice φ 1 R - rawLogPrice φ 1 Q ≤ C ∧ EqualityMaps P T (Fin n) R Q := by
  have hdec := Subsingleton.elim dec (Classical.decEq I)
  subst dec
  let g := maskDiagonalPrice φ 1 P + maskDiagonalPrice φ 1 T - maskDiagonalPrice φ 1 (P ∪ T)
  have hpos : 0 < g := hg
  obtain ⟨h, hh, he⟩ := exists_broadcastParameter (θ := 1) hpos
  rw [mul_one] at he
  apply exists_equality_filter_of_corrections φ P T
    (hP.mono Finset.subset_union_left) (half_pos hpos)
    (B := 2 * broadcastOverhead (Fintype.card I) h)
  intro b
  obtain ⟨U,V,hU,hV,hcor,hcost⟩ := exists_correction φ P T hP hT hPT (by omega : 0 < h) b
  refine ⟨U,V,hU,hV,hcost.trans ?_,hcor⟩
  push_cast
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  dsimp [g] at he ⊢
  linarith only [he]

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_RuleDevices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform controlled tests for the planar anchor rules

The local matrices read the control at their own site. Under a violated implication
the selected antecedent sites have one common symbol and the target sites another.
The same device preserves its return tensor when all controls agree.
-/

open scoped Classical
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace RuleDevices

open Comparison Placement

noncomputable section

variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]

/-- A width-preserving copy to a single target gives an equality test. The extra
unused symbol lets every finite alphabet, including the empty one, embed in the
positive-sized label set of the copying construction. -/
private theorem copyFilter
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} S ℂ → _ → Prop))
    (P : Finset S) (s : S) (hP : P.Nonempty)
    (hw : maskDiagonalPrice φ 1 (insert s P) = maskDiagonalPrice φ 1 P) :
    ∃ B : ℝ, ∀ m : ℕ, ∃ R Q : Raw.{0} S ℂ,
      R.coeff ≠ 0 ∧ Q.coeff ≠ 0 ∧ rawLogPrice φ 1 R - rawLogPrice φ 1 Q ≤ B ∧
      EqualityMaps P {s} (Fin m) R Q := by
  obtain ⟨t, ht⟩ := hP
  refine ⟨maskDiagonalPrice φ 1 P, fun m =>
    ⟨Copy.input P s m, Copy.returned P m,
      Raw.maskDiagonal_ne_zero _ (Finset.insert_nonempty ..) _,
      Raw.maskDiagonal_ne_zero _ ⟨t, ht⟩ _,
      (Copy.cost_eq φ ⟨t, ht⟩ 1 hw m).le, ?_⟩⟩
  refine ⟨fun j u => Copy.matrix P s t m j u.castSucc, ?_⟩
  intro x y c hL hT o
  have hc : c s = y := hT s (Finset.mem_singleton_self s)
  have h := Copy.matrix_apply (z := s) ht (fun j => (c j).castSucc) x.castSucc
    (fun j hj => congrArg Fin.castSucc (hL j hj)) o
  refine h.trans ?_
  by_cases he : x = y <;> simp [hc, he]

variable {n : ℕ} {q : Rule (Fin (n+2))}
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Site n) ℂ → _ → Prop))

theorem exists_rule_device (hq : q ∈ anchorRules 0 1) (d : RuleSites q)
    (hw : d.Works (maskDiagonalPrice φ 1)) : UniformRule φ q := by
  classical
  have hP := d.hL.mono (Finset.subset_union_left (s₂ := d.R))
  have hd := (mem_anchorRules.mp hq).distinct (Fin.zero_ne_one : (0 : Fin (n+2)) ≠ 1)
  have hex : ∃ B : ℝ, ∀ m : ℕ, ∃ R Q : Raw.{0} (Site n) ℂ,
      R.coeff ≠ 0 ∧ Q.coeff ≠ 0 ∧ rawLogPrice φ 1 R - rawLogPrice φ 1 Q ≤ B ∧
      EqualityMaps (d.L ∪ d.R) d.T (Fin m) R Q := by
    rcases hw with hgap | ⟨s, hT, he⟩
    · exact exists_equality_filter φ _ _ hP d.hT (d.disjoint hd.2.1 hd.2.2) hgap
    · rw [hT]
      exact copyFilter φ _ _ hP he
  obtain ⟨B, hB⟩ := hex
  refine ⟨B, fun m => ?_⟩
  obtain ⟨R, Q, hR, hQ, hcost, M, hM⟩ := hB m
  let D : Comparison.Device (Site n) (Fin m) := ⟨R, Q, hR, hQ, M⟩
  refine ⟨D, hcost, ?_, ?_⟩
  · intro u
    funext o
    exact (hM u u (fun _ => u) (fun _ _ => rfl) (fun _ _ => rfl) o).trans (by simp [D])
  · intro f hv
    obtain ⟨he, hne⟩ := (q.not_holds_iff f).mp hv
    funext o
    exact (hM _ _ (f ∘ group) (d.antecedent_const f he) (d.target_const f) o).trans
      (by simp [hne])

/-- One spectral point supplies positive group deficit and all rule tests with
bounds chosen before the alphabet size. -/
theorem exists_devices (n : ℕ) :
    ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Site n) ℂ → _ → Prop),
      0 < 1 - ∑ g, maskDiagonalPrice φ 1 (Placement.fiber g) ∧
        ∀ q ∈ anchorRules (0 : Fin (n+2)) 1, UniformRule φ q := by
  obtain ⟨φ, hdef, hgeo⟩ := exists_priced_placement n
  refine ⟨φ, hdef, fun q hq => ?_⟩
  obtain ⟨d, hw⟩ := hgeo q hq
  exact exists_rule_device φ hq d hw

end

end RuleDevices
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Rounding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exponential bounds for coloring and word comparisons -/

namespace OAI
namespace Combinatorics
namespace Sunflower

/-- A uniformly random coloring with `k` colors is rainbow on a fixed `k`-set
with probability at least `3⁻ᵏ`. -/
theorem pow_self_le_three_pow_mul_factorial (k : ℕ) :
    k ^ k ≤ 3 ^ k * k.factorial := by
  have hk : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have hExp : Real.exp k ≤ (3 : ℝ) ^ k := by
    calc
      Real.exp k = (Real.exp 1) ^ k := by simp
      _ ≤ 3 ^ k := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have h := (div_le_iff₀ hk).mp ((Real.pow_div_factorial_le_exp k (Nat.cast_nonneg k) k).trans hExp)
  exact_mod_cast h

/-- A positive coefficient of `log₂ N` in a uniform word comparison gives a
single natural base for every word length and alphabet. -/
theorem exists_natBase_of_logb_bound {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ k N : ℕ,
      (0 < N → ρ * Real.logb 2 N ≤ (k : ℝ) * c) → N ≤ D ^ k := by
  obtain ⟨D, hD⟩ := exists_nat_gt ((2 : ℝ) ^ (c / ρ))
  have hpos : 0 < (D : ℝ) := (Real.rpow_pos_of_pos (by norm_num) _).trans hD
  have hD' : 0 < D := by exact_mod_cast hpos
  refine ⟨D, hD', ?_⟩
  intro k N h
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  have hlog : Real.logb 2 N ≤ (c / ρ) * k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    simpa only [mul_comm] using h hN
  have hcard := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast hN)).mp hlog
  rw [Real.rpow_mul_natCast (by norm_num)] at hcard
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hD.le k
  exact_mod_cast hcard.trans hpow

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Transfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transferring word bounds to uniform set families -/

namespace OAI
namespace Combinatorics
namespace Sunflower

/-- Ordering each rainbow member by color gives a word. A finite alphabet suffices
even when the ground type is infinite. -/
private theorem rainbow_encoding {α : Type*} [DecidableEq α] {k : ℕ}
    (G : Finset (Finset α)) (c : α → Fin k)
    (hc : ∀ A ∈ G, Function.Bijective (fun x : A => c x)) :
    ∃ (n : ℕ) (encode : G → Fin k → Fin n) (decode : Fin n → α),
      Function.Injective decode ∧
      ∀ (A : G) (x : α), x ∈ (A : Finset α) ↔ decode (encode A (c x)) = x := by
  classical
  let U := G.biUnion id
  let e (A : G) : (A : Finset α) ≃ Fin k := Equiv.ofBijective _ (hc A A.property)
  let point (A : G) (j : Fin k) : U :=
    ⟨(e A).symm j, Finset.mem_biUnion.mpr ⟨A, A.property, ((e A).symm j).property⟩⟩
  let encode (A : G) (j : Fin k) := U.equivFin (point A j)
  let decode (u : Fin U.card) : α := U.equivFin.symm u
  have hdecode (A : G) (j : Fin k) :
      decode (encode A j) = ((e A).symm j).val := by
    simp [decode, encode, point]
  refine ⟨U.card, encode, decode, Subtype.val_injective.comp U.equivFin.symm.injective, ?_⟩
  intro A x
  rw [hdecode]
  constructor
  · intro hx
    have he : (e A) ⟨x, hx⟩ = c x := rfl
    rw [← he, Equiv.symm_apply_apply]
  · intro hx
    exact hx ▸ ((e A).symm (c x)).property

/-- A rainbow subfamily of a sunflower-free family embeds as an equally large
sunflower-free family of words over one finite alphabet. -/
theorem exists_word_family_of_rainbow {α : Type*} [DecidableEq α] {k r : ℕ}
    {G F : Finset (Finset α)} (hGF : G ⊆ F) (c : α → Fin k)
    (hc : ∀ A ∈ G, Function.Bijective (fun x : A => c x))
    (hfree : ¬ HasSunflower r F) :
    ∃ (n : ℕ) (W : Finset (Fin k → Fin n)), W.card = G.card ∧ WordFree r W := by
  classical
  obtain ⟨n, encode, decode, hd, hmem⟩ := rainbow_encoding G c hc
  have hinj : Function.Injective encode := by
    intro A B hab
    apply Subtype.ext
    ext x
    rw [hmem, hmem, hab]
  let W := Finset.univ.image encode
  refine ⟨n, W, ?_, ?_⟩
  · simp [W, Finset.card_image_of_injective _ hinj]
  intro w hw hadm
  by_contra hnc
  have hwi := hadm.injective_of_not_isConstant hnc
  have hlift (i : Fin r) : ∃ A : G, encode A = w i := by
    obtain ⟨A, _, ha⟩ := Finset.mem_image.mp (hw i)
    exact ⟨A, ha⟩
  choose A hA using hlift
  have hAinj : Function.Injective (fun i => (A i : Finset α)) := by
    intro i j hij
    apply hwi
    rw [← hA i, ← hA j, Subtype.ext hij]
  have hAmem (i : Fin r) (x : α) :
      x ∈ (A i : Finset α) ↔ decode (w i (c x)) = x := by rw [← hA, hmem]
  let K := (G.biUnion id).filter fun x => ∀ i, x ∈ (A i : Finset α)
  apply hfree
  apply hasSunflower_of_indexed (K := K) (fun i => hGF (A i).property) hAinj
  intro i j hij
  ext x
  constructor
  · intro hx
    obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨A i, (A i).property, hi⟩, ?_⟩
    have heq : w i (c x) = w j (c x) :=
      hd (((hAmem i x).mp hi).trans ((hAmem j x).mp hj).symm)
    rcases hadm (c x) with hall | hdistinct
    · intro t
      exact (hAmem t x).mpr ((congrArg decode (hall t i)).trans ((hAmem i x).mp hi))
    · exact (hij (hdistinct heq)).elim
  · intro hx
    have hAll := (Finset.mem_filter.mp hx).2
    exact Finset.mem_inter.mpr ⟨hAll i, hAll j⟩

universe u

/-- A uniform fixed base for finite word alphabets gives a uniform fixed base for
set families on every ground type in a specified universe. -/
theorem fixedBase_of_wordBound {r D : ℕ}
    (hWord : ∀ (k n : ℕ) (W : Finset (Fin k → Fin n)), WordFree r W → W.card ≤ D ^ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type u) [DecidableEq α] (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card → HasSunflower r F := by
  refine ⟨3 * max 1 D, by omega, ?_⟩
  intro k α _ F hF hlarge
  by_cases hk : k = 0
  · subst k
    simp only [pow_zero] at hlarge
    exact (hlarge.not_ge (zero_uniform_card_le_one hF)).elim
  obtain ⟨c, G, hGF, hc, hcount⟩ := exists_rainbow_subfamily (Nat.pos_of_ne_zero hk) F hF
  by_contra hfree
  obtain ⟨n, W, hcard, hW⟩ := exists_word_family_of_rainbow hGF c hc hfree
  have hG : G.card ≤ (max 1 D) ^ k :=
    hcard ▸ (hWord k n W hW).trans (Nat.pow_le_pow_left (le_max_right 1 D) _)
  apply hlarge.not_ge
  apply Nat.le_of_mul_le_mul_right (c := k.factorial) _ (Nat.factorial_pos _)
  calc
    F.card * k.factorial ≤ G.card * k ^ k := hcount
    _ ≤ (max 1 D) ^ k * (3 ^ k * k.factorial) :=
      Nat.mul_le_mul hG (pow_self_le_three_pow_mul_factorial k)
    _ = (3 * max 1 D) ^ k * k.factorial := by rw [mul_pow]; ac_rfl

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_FixedBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed-base Erdős–Rado sunflower theorem -/

open scoped Classical BigOperators
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower

/-- For each number of petals, the planar configuration gives one base for all
word lengths and all finite alphabets. -/
theorem fixedBase_words (r : ℕ) (hr : 3 ≤ r) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ (k m : ℕ) (W : Finset (Fin k → Fin m)),
      WordFree r W → W.card ≤ D ^ k := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  obtain ⟨φ, hgap, htests⟩ := RuleDevices.exists_devices n
  let rules := anchorRules (0 : Fin (n + 2)) 1
  let cost (q : Rule (Fin (n + 2))) : ℝ :=
    if h : q ∈ rules then (htests q h).choose else 0
  let ρ := 1 - ∑ j, maskDiagonalPrice φ 1 (Placement.fiber j)
  obtain ⟨D, hD, hbound⟩ := exists_natBase_of_logb_bound (ρ := ρ) hgap (∑ q ∈ rules, cost q)
  refine ⟨D, hD, fun k m W hfree => hbound k W.card (fun hpos => ?_)⟩
  have hfiber (j : Fin (n + 2)) :
      Comparison.fiber Placement.group j = Placement.fiber j := by
    ext s
    simp only [Comparison.mem_fiber, Placement.mem_fiber]
  have hc := Comparison.wordComparison φ Placement.group Placement.group_surjective 0 1
    Fin.zero_ne_one W (Finset.card_pos.mp hpos) hfree cost (by
      intro q hq
      simpa only [cost, dif_pos (show q ∈ rules from hq)] using (htests q hq).choose_spec m)
  simpa only [ρ, rules, hfiber] using hc

end Sunflower
end Combinatorics
end OAI
end

open OAI.Combinatorics.Sunflower in
theorem solution:
    TCS500.Full.D.sunflower := by
  intro r hr
  obtain ⟨D, _, hD⟩ := fixedBase_words r hr
  obtain ⟨C, hC, hsets⟩ := fixedBase_of_wordBound.{0} hD
  refine ⟨C, by exact_mod_cast hC, ?_⟩
  intro n k _ F hunif hlarge
  have hsize : C ^ k < F.card := by exact_mod_cast hlarge
  obtain ⟨G, hGF, hcard, K, hK⟩ := hsets k (Fin n) F hunif hsize
  let e : Fin r ≃ G := (G.equivFinOfCardEq hcard).symm
  have hinj : Function.Injective (fun i => (e i).val) := Subtype.val_injective.comp e.injective
  exact ⟨_, K, hinj, fun i => hGF (e i).property,
    fun i j hij => hK _ (e i).property _ (e j).property (hinj.ne hij)⟩

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
