-- Prove2me | solution 1 for Garrido.equidecomposable_of_equidecomposableToSubset_of_equidecomposableToSubset
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-09-23T19:09:38.772102+00:00
-- url     : https://prove2.me/submissions/c7a432e3-d1fb-4b7e-8ca0-ca58ddc3ab3e

import Mathlib
import Definitions.hex_66.hex_ed.Def_Garrido_Amenability
import Definitions.hex_87.hex_9b.Def_Chou_ElementaryAmenable
import Definitions.hex_b7.hex_90.Def_Garrido_Equidecomposability
import Definitions.hex_11.hex_05.Def_Garrido_Foelner
import Definitions.hex_4b.hex_ef.Def_Chou_Growth

namespace Garrido.Lib

open scoped ENNReal Pointwise Topology
open Filter Set Garrido

end Garrido.Lib

/-!
# Closure properties of amenability (Garrido, Example 2.1, Proposition 2.2(1),(3),
Corollary 2.4, and EG ⊆ AG)

Everything is proved from one pushforward lemma: if `f : G → K` satisfies, for every `k : K`,
some `g : G` with `f (g * x) = k * f x` for all `x`, then an invariant finitely additive
probability on `G` pushes forward along `f` to one on `K`. Quotient maps, isomorphisms and the
"`H`-component" map `G → H` of a right transversal all have this shape.
-/

namespace Garrido.Lib

open Garrido
open scoped ENNReal Pointwise

universe u

/-! ### Pushforward -/

/-! ### Example 2.1 -/

/-! ### Proposition 2.2(1) -/

/-! ### Proposition 2.2(3) -/


/-! ### Corollary 2.4, from Propositions 2.3 and 2.2(2) taken as hypotheses -/

section Hyp

variable (h23 : ∀ (K : Type u) [CommGroup K], IsAmenable K)
  (h222 : ∀ (K : Type u) [Group K] (N : Subgroup K) [N.Normal],
    IsAmenable N → IsAmenable (K ⧸ N) → IsAmenable K)
include h23 h222

end Hyp

end Garrido.Lib

/-!
# Means versus finitely additive measures (Garrido, Theorem 1.15 and Proposition 2.2(2))

From a finitely additive probability measure `m` on `X` we build the integral
`mean_integral m : ℓ∞(X) →ₗ[ℝ] ℝ`. It is the upper Darboux integral
`f ↦ inf { ∫ s dm : s finitely valued, f ≤ s }`, which is sublinear; Hahn–Banach gives a linear
functional below it, and uniform approximation by finitely valued functions shows that functional
equals the upper integral, so the upper integral is linear.
-/

namespace Garrido.Lib

open scoped ENNReal Pointwise
open Set


section Integral

variable {X : Type*} (m : Set X → ℝ≥0∞)

variable {m}

/-! ### The upper integral on `ℓ∞` -/

local notation "E" X => lp (fun _ : X => ℝ) ∞

/-- A finitely valued function as an element of `ℓ∞`. -/
noncomputable def meanOfFin (s : X → ℝ) (hs : (range s).Finite) : E X :=
  ⟨s, memℓp_infty_iff.2 (by
    have : (range fun i => ‖s i‖) = (fun v => ‖v‖) '' range s := by
      rw [← Set.range_comp]; rfl
    rw [this]
    exact (hs.image _).bddAbove)⟩

@[simp] theorem meanOfFin_apply (s : X → ℝ) (hs : (range s).Finite) (x : X) :
    (meanOfFin s hs : X → ℝ) x = s x := rfl

theorem mean_range_indicator (A : Set X) : (range (A.indicator (1 : X → ℝ))).Finite :=
  (Set.toFinite ({0, 1} : Set ℝ)).subset (by
    rintro _ ⟨x, rfl⟩; by_cases h : x ∈ A <;> simp [h])

/-- The indicator function of `A` as an element of `ℓ∞`. -/
noncomputable def mean_ind (A : Set X) : E X := meanOfFin _ (mean_range_indicator A)

@[simp] theorem mean_ind_apply (A : Set X) (x : X) :
    (mean_ind A : X → ℝ) x = A.indicator 1 x := rfl

end Integral

/-! ### From a mean to a measure -/

section MeanToMeasure

/-- A bounded function with values in `[0, 1]`, as an element of `ℓ∞`. -/
noncomputable def mean_ofUnit {X : Type*} (f : X → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    lp (fun _ : X => ℝ) ∞ :=
  ⟨f, memℓp_infty_iff.2 ⟨1, by
    rintro _ ⟨x, rfl⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (hf x).1]
    exact (hf x).2⟩⟩

@[simp] theorem mean_ofUnit_apply {X : Type*} (f : X → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (x : X) : (mean_ofUnit f hf : X → ℝ) x = f x := rfl

end MeanToMeasure

/-! ### Theorem 1.15 -/


/-! ### The easy half of Tarski's theorem (Theorem 1.11, ⇒) -/

/-! ### Proposition 2.2(2) -/

end Garrido.Lib

/-!
# Garrido, Theorems 2.6 and 2.7 (invariant extension property)

Construction for 2.6 (`HasInvariantMean G → HasInvariantExtensionProperty G`): with `m` a
left-invariant mean, for `b : Set X` put `f_b g := ν (g⁻¹ • b)` and
`μbar b := ofReal (m (toReal ∘ f_b))` when `f_b` is bounded by a finite constant, `∞` otherwise.
* additivity: `f_{b ∪ c} = f_b + f_c` for disjoint `b, c`; the sum is bounded iff both are,
  and otherwise both sides are `∞`;
* invariance: `f_{h • b} g = f_b (h⁻¹ * g)`, i.e. `toReal ∘ f_{h • b} = lshift h (toReal ∘ f_b)`
  (matching `lshift h f g = f (h⁻¹ * g)`);
* extension: for `s ∈ R`, `f_s` is the constant `μ s` (finite: the mean of a constant;
  infinite: unbounded, so `∞`).
-/

namespace Garrido.Lib

open Garrido
open scoped ENNReal Pointwise

universe v

/-- A function `G → ℝ≥0∞` bounded by a finite constant. -/
def ext_Bdd {G : Type*} (f : G → ℝ≥0∞) : Prop := ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ g, f g ≤ C

/-- The real-valued bounded function `toReal ∘ f`, as an element of `ℓ∞(G)`. -/
noncomputable def ext_toLp {G : Type*} (f : G → ℝ≥0∞) (hf : ext_Bdd f) :
    lp (fun _ : G => ℝ) ∞ :=
  ⟨fun g => (f g).toReal, by
    obtain ⟨C, hC, hle⟩ := hf
    refine memℓp_infty_iff.2 ⟨C.toReal, ?_⟩
    rintro _ ⟨g, rfl⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hC (hle g)⟩

@[simp] theorem ext_toLp_apply {G : Type*} (f : G → ℝ≥0∞) (hf : ext_Bdd f) (g : G) :
    (ext_toLp f hf : G → ℝ) g = (f g).toReal := rfl

end Garrido.Lib

namespace Garrido.Lib

open scoped ENNReal Pointwise symmDiff Topology
open MeasureTheory Filter Set


section Growth

variable {G : Type*} [Group G]

end Growth

end Garrido.Lib

namespace Garrido.Lib

open scoped Pointwise symmDiff ENNReal
open Finset

section Layer

variable {G : Type*} [Group G] [DecidableEq G]

end Layer

section Mean

variable {G : Type*} [Group G]

end Mean


end Garrido.Lib

namespace Garrido.Lib

open scoped ENNReal Pointwise
open Set

theorem eq_equidecomposable_union {G X : Type*} [Group G] [MulAction G X] {A B C D : Set X}
    (hAC : Disjoint A C) (hBD : Disjoint B D) (h1 : Equidecomposable G A B)
    (h2 : Equidecomposable G C D) : Equidecomposable G (A ∪ C) (B ∪ D) := by
  classical
  obtain ⟨e, rfl, rfl⟩ := h1
  obtain ⟨e', rfl, rfl⟩ := h2
  refine ⟨⟨e.toPartialEquiv.disjointUnion e'.toPartialEquiv hAC hBD,
    e.witness ∪ e'.witness, ?_⟩, rfl, rfl⟩
  intro a ha
  change a ∈ e.source ∪ e'.source at ha
  by_cases h : a ∈ e.source
  · obtain ⟨g, hg, hga⟩ := e.isDecompOn a h
    refine ⟨g, Finset.mem_union_left _ hg, ?_⟩
    change (e.source.piecewise e e') a = g • a
    rw [Set.piecewise_eq_of_mem _ _ _ h]; exact hga
  · obtain ⟨g, hg, hga⟩ := e'.isDecompOn a (ha.resolve_left h)
    refine ⟨g, Finset.mem_union_right _ hg, ?_⟩
    change (e.source.piecewise e e') a = g • a
    rw [Set.piecewise_eq_of_notMem _ _ _ h]; exact hga

theorem eq_equidecomposable_image {G X : Type*} [Group G] [MulAction G X] (e : Equidecomp X G)
    {S : Set X} (hS : S ⊆ e.source) : Equidecomposable G S (e.toPartialEquiv '' S) := by
  refine ⟨e.restr S, Equidecomp.source_restr e hS, ?_⟩
  rw [PartialEquiv.image_eq_target_inter_inv_preimage _ hS]
  rfl

/-- The back-and-forth sequence: `C 0 = A0`, `C (n+1) = g (f (C n))`. -/
def eq_bsSeq {X : Type*} (f g : X → X) (A0 : Set X) : ℕ → Set X
  | 0 => A0
  | n + 1 => g '' (f '' eq_bsSeq f g A0 n)

theorem equidecomposable_of_equidecomposableToSubset_of_equidecomposableToSubset'
    {G X : Type*} [Group G] [MulAction G X] (A B : Set X)
    (hAB : EquidecomposableToSubset G A B) (hBA : EquidecomposableToSubset G B A) :
    Equidecomposable G A B := by
  obtain ⟨C, hCB, f, hfs, hft⟩ := hAB
  obtain ⟨D, hDA, g, hgs, hgt⟩ := hBA
  set F := f.toPartialEquiv with hF
  set Gm := g.toPartialEquiv with hGm
  have hFs : F.source = A := hfs
  have hFt : F.target = C := hft
  have hGs : Gm.source = B := hgs
  have hGt : Gm.target = D := hgt
  let Cn := eq_bsSeq F Gm (A \ D)
  let K := ⋃ n, Cn n
  have hCnA : ∀ n, Cn n ⊆ A := by
    intro n
    induction n with
    | zero => exact sdiff_subset
    | succ n ih =>
      rintro _ ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      have hx' : x ∈ F.source := hFs ▸ ih hx
      have hy : F x ∈ Gm.source := hGs ▸ hCB (hFt ▸ F.map_source hx')
      exact hDA (hGt ▸ Gm.map_source hy)
  have hKA : K ⊆ A := iUnion_subset hCnA
  have hsrc : A = K ∪ (A \ K) := (union_sdiff_cancel hKA).symm
  have hAKD : A \ K ⊆ D := by
    intro x ⟨hxA, hxK⟩
    by_contra hxD
    exact hxK (mem_iUnion.2 ⟨0, ⟨hxA, hxD⟩⟩)
  have hGsymm : ∀ x ∈ D, Gm (Gm.symm x) = x := fun x hx => Gm.right_inv (hGt ▸ hx)
  have htgt : B = F '' K ∪ Gm.symm '' (A \ K) := by
    apply Subset.antisymm
    · intro y hy
      have hyG : y ∈ Gm.source := hGs ▸ hy
      have hgy : Gm y ∈ D := hGt ▸ Gm.map_source hyG
      by_cases hK : Gm y ∈ K
      · left
        obtain ⟨n, hn⟩ := mem_iUnion.1 hK
        cases n with
        | zero => exact absurd hgy hn.2
        | succ m =>
          obtain ⟨z, ⟨c, hc, rfl⟩, hz⟩ := hn
          have hc' : c ∈ F.source := hFs ▸ hCnA m hc
          have hz' : F c ∈ Gm.source := hGs ▸ hCB (hFt ▸ F.map_source hc')
          have : F c = y := Gm.injOn hz' hyG hz
          exact ⟨c, mem_iUnion.2 ⟨m, hc⟩, this⟩
      · right
        exact ⟨Gm y, ⟨hDA hgy, hK⟩, Gm.left_inv hyG⟩
    · rintro y (⟨k, hk, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact hCB (hFt ▸ F.map_source (hFs ▸ hKA hk))
      · exact hGs ▸ Gm.map_target (hGt ▸ hAKD hx)
  have hdisj : Disjoint (F '' K) (Gm.symm '' (A \ K)) := by
    rw [Set.disjoint_left]
    rintro y ⟨k, hk, rfl⟩ ⟨x, hx, hxy⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 hk
    apply hx.2
    refine mem_iUnion.2 ⟨n + 1, ?_⟩
    refine ⟨F k, ⟨k, hn, rfl⟩, ?_⟩
    rw [← hxy, hGsymm x (hAKD hx)]
  have h1 : Equidecomposable G K (F '' K) :=
    eq_equidecomposable_image f (hfs ▸ hKA)
  have h2 : Equidecomposable G (A \ K) (Gm.symm '' (A \ K)) :=
    eq_equidecomposable_image g.symm (by
      change A \ K ⊆ Gm.target
      exact hGt ▸ hAKD)
  rw [hsrc, htgt]
  exact eq_equidecomposable_union disjoint_sdiff_right hdisj h1 h2

end Garrido.Lib

namespace Garrido.Lib

open scoped ENNReal Pointwise
open Set

end Garrido.Lib

namespace Garrido.Lib

open Garrido MeasureTheory Filter Topology Set
open scoped ENNReal Pointwise

section Extension

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

open Classical

/-- The filter "eventually the list contains any given set". -/
noncomputable def leb_filter (X : Type*) : Filter (List (Set X)) :=
  Filter.map Finset.toList atTop

instance leb_filter_neBot : (leb_filter X).NeBot := by
  unfold leb_filter; infer_instance

end Extension

end Garrido.Lib

namespace Garrido.Lib

open Garrido MeasureTheory Filter Topology Set
open scoped ENNReal Pointwise

section Isometry

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

end Isometry

end Garrido.Lib

namespace Garrido.Lib

open Garrido MeasureTheory Filter Topology Set
open scoped ENNReal Pointwise

section Corollary25

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- Isometries act on the space by application. -/
@[reducible] noncomputable def leb_mulAction : MulAction ((E n) ≃ᵢ (E n)) (E n) where
  smul f x := f x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] leb_mulAction

end Corollary25

end Garrido.Lib

/-!
# Tarski's theorem (Garrido, Theorem 1.11) and Theorem 3.10(2)

Route (see `NOTES-TAR.md`): infinite Hall ⇒ "doubling ⇒ paradox"; iteration ⇒ Følner sets
inside `E` for a non-paradoxical `E`; ultrafilter limit of normalised counting measures on those
sets ⇒ a finitely additive `ν` with `ν E = 1` that is invariant for partial translations inside
`E`; a supremum over finite families of translated pieces extends `ν` to a `G`-invariant
finitely additive measure `m` with `m E = 1`.
-/

namespace Garrido.Lib

open scoped ENNReal Pointwise Classical
open Garrido Set

section Tarski

variable {G X : Type*} [Group G] [MulAction G X]

/-! ### Step 1: doubling inside `E` gives a paradoxical decomposition -/

/-! ### Step 2: expansion by a factor `(k+2)/(k+1)` gives doubling -/

/-! ### Step 3: a non-paradoxical set has Følner sets inside it -/

/-! ### Step 4: normalised counting measures on Følner sets -/

/-! ### Step 5: the limit measure -/

/-! ### Step 6: extension to a `G`-invariant measure on all of `X` -/

/-! ### The easy direction -/

end Tarski

-- Theorem 1.11 (p. 3), Tarski.

end Garrido.Lib

/-!
# Composition of the clusters

Each target below is stated exactly as published and assembled from results proved in the
cluster modules (`AB_`, `CLO_`, `MEAN_`, `EXT_`, `FOL_`, `NAM_`, `EQ_`, `LEB_`, `TAR_`).
-/

namespace Garrido.Lib

open Garrido

end Garrido.Lib

open Garrido
open scoped ENNReal Pointwise

theorem solution
    {G X : Type*} [Group G] [MulAction G X] (A B : Set X)
    (hAB : EquidecomposableToSubset G A B) (hBA : EquidecomposableToSubset G B A) :
    Equidecomposable G A B := by
  apply Garrido.Lib.equidecomposable_of_equidecomposableToSubset_of_equidecomposableToSubset' <;> assumption
