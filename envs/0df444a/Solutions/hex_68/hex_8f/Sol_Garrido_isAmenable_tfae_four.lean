-- Prove2me | solution 1 for Garrido.isAmenable_tfae_four
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-09-24T08:19:50.410173+00:00
-- url     : https://prove2.me/submissions/26e99109-9efc-4daa-82ce-92b5ececdc55

import Mathlib
import Theorems.hex_0b.hex_f3.Thm_Garrido_hasInvariantExtensionProperty_of_isAmenable
import Theorems.hex_7c.hex_b5.Thm_Garrido_isAmenable_tfae
import Definitions.hex_66.hex_ed.Def_Garrido_Amenability
import Definitions.hex_87.hex_9b.Def_Chou_ElementaryAmenable
import Definitions.hex_b7.hex_90.Def_Garrido_Equidecomposability
import Definitions.hex_11.hex_05.Def_Garrido_Foelner
import Definitions.hex_4b.hex_ef.Def_Chou_Growth

universe u v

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

/-- Theorem 2.6 from a left-invariant mean. -/
theorem ext_of_hasInvariantMean {G : Type u} [Group G] (hmean : HasInvariantMean G) :
    HasInvariantExtensionProperty.{u, v} G :=
  Garrido.hasInvariantExtensionProperty_of_isAmenable (((Garrido.isAmenable_tfae G).out 1 0).mp hmean)

/-- (4) ⇒ (1) of Theorem 2.7: apply the property to `ULift G`, `R = {∅, univ}`,
`μ = ν = ` the Dirac measure at `1`. -/
theorem ext_isAmenable_of_hasInvariantExtensionProperty {G : Type u} [Group G]
    (h4 : HasInvariantExtensionProperty.{u, v} G) : IsAmenable G := by
  classical
  let a : ULift.{v} G := ⟨1⟩
  let ν : Set (ULift.{v} G) → ℝ≥0∞ := fun s => if a ∈ s then 1 else 0
  let R : Set (Set (ULift.{v} G)) := {∅, Set.univ}
  have hR : ∀ (g : G) (s : Set (ULift.{v} G)), s ∈ R → g • s ∈ R := by
    rintro g s (rfl | rfl)
    · left; exact Set.smul_set_empty
    · right; exact Set.smul_set_univ
  have hμ : ∀ (g : G) (s : Set (ULift.{v} G)), s ∈ R → ν (g • s) = ν s := by
    rintro g s (rfl | rfl)
    · rw [Set.smul_set_empty]
    · rw [Set.smul_set_univ]
  have hν : IsFinitelyAdditiveMeasure ν := by
    refine ⟨by simp [ν], fun s t hst => ?_⟩
    by_cases hs : a ∈ s
    · have ht : a ∉ t := Set.disjoint_left.1 hst hs
      simp [ν, hs, ht]
    · by_cases ht : a ∈ t <;> simp [ν, hs, ht]
  obtain ⟨μbar, hadd, hextn, hinv⟩ := h4 (ULift.{v} G) R ν ν hR hμ (fun _ _ => rfl) hν
  refine ⟨fun s => μbar (ULift.down ⁻¹' s), ⟨?_, fun s t hst => ?_⟩, ?_, fun g s => ?_⟩
  · simpa using hadd.1
  · simp only [Set.preimage_union]
    exact hadd.2 _ _ (hst.preimage _)
  · simp only [Set.preimage_univ]
    rw [hextn _ (Or.inr rfl)]
    simp [ν]
  · simp only
    have : ULift.down ⁻¹' (g • s) = g • (ULift.down ⁻¹' s : Set (ULift.{v} G)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem]
      rfl
    rw [this, hinv]

/-- Theorem 2.7, given Theorem 1.15. -/
theorem ext_isAmenable_tfae_four (G : Type u) [Group G]
    (h115 : [IsAmenable G, HasInvariantMean G,
      ¬ IsParadoxical G (Set.univ : Set G)].TFAE) :
    [IsAmenable G,
      HasInvariantMean G,
      ¬ IsParadoxical G (Set.univ : Set G),
      HasInvariantExtensionProperty.{u, v} G].TFAE := by
  tfae_have 1 ↔ 2 := h115.out 0 1
  tfae_have 1 ↔ 3 := h115.out 0 2
  tfae_have 2 → 4 := ext_of_hasInvariantMean
  tfae_have 4 → 1 := ext_isAmenable_of_hasInvariantExtensionProperty
  tfae_finish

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

/-- Theorem 1.15: `MEAN` reduced it to Tarski's Theorem 1.11, which `TAR` proves. -/
alias isAmenable_tfae' := Garrido.isAmenable_tfae

/-- Theorem 2.7: `EXT` adds the invariant extension property to Theorem 1.15. -/
theorem isAmenable_tfae_four' (G : Type*) [Group G] :
    [IsAmenable G,
      HasInvariantMean G,
      ¬ IsParadoxical G (Set.univ : Set G),
      HasInvariantExtensionProperty G].TFAE :=
  ext_isAmenable_tfae_four G (isAmenable_tfae' G)

end Garrido.Lib

open Garrido
open scoped ENNReal Pointwise

theorem solution (G : Type*) [Group G] :
    [IsAmenable G,
      HasInvariantMean G,
      ¬ IsParadoxical G (Set.univ : Set G),
      HasInvariantExtensionProperty G].TFAE := by
  apply Garrido.Lib.isAmenable_tfae_four' <;> assumption
