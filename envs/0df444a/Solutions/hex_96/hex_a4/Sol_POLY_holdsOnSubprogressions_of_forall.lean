-- Prove2me | solution 1 for POLY.holdsOnSubprogressions_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:10:52.312941+00:00
-- url     : https://prove2.me/submissions/913b6991-8be8-47f0-b3c8-d0d83d899de4

import Mathlib.Data.Finset.Insert
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import Definitions.hex_a7.hex_56.Def_FourCubesMinimum_POLY_Irreducibility_HilbertProgression

set_option autoImplicit false


section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
-/



/-!
# Properties of integer points holding on arithmetic progressions

A property `P` of points of `ℤ^r` *holds on a progression* if it holds at every `t ≡ b (mod a)`
for some `a ≥ 1` and `b ∈ ℤ^r`, and *holds on subprogressions* if every arithmetic progression
contains one on which it holds. The second notion is stable under finite conjunctions, which is
how the conditions in Hilbert's irreducibility theorem are combined.

## Main definitions

* `POLY.HoldsOnProgression P`: `P` holds on an arithmetic progression.
* `POLY.HoldsOnSubprogressions P`: every arithmetic progression contains one on which `P` holds.

## Main results

* `POLY.holdsOnSubprogressions_forall_mem`: finitely many properties holding on
  subprogressions hold together on subprogressions.
* `POLY.holdsOnSubprogressions_of_forall`: a property whose pullbacks along all affine maps
  `t ↦ b + a t` hold on progressions holds on subprogressions.
-/


namespace POLY

section Progression

variable {r : ℕ}















/-- If, for every progression `b + a ℤ^r`, the property `P` pulled back along `t ↦ b + a t`
holds on a progression, then `P` holds on a subprogression of every progression. -/
theorem _root_.solution {P : (Fin r → ℤ) → Prop}
    (hP : ∀ a : ℕ, 1 ≤ a → ∀ b : Fin r → ℤ,
      HoldsOnProgression fun t ↦ P fun i ↦ b i + a * t i) :
    HoldsOnSubprogressions P := by
  intro a ha b
  obtain ⟨a₁, ha₁, b₁, h⟩ := hP a ha b
  refine ⟨a * a₁, Nat.mul_le_mul ha ha₁, dvd_mul_right _ _, fun i ↦ b i + a * b₁ i,
    fun i ↦ by simp [Int.ModEq], fun t ht ↦ ?_⟩
  choose k hk using fun i ↦ Int.modEq_iff_dvd.1 (ht i)
  have ht' : t = fun i ↦ b i + a * (b₁ i - a₁ * k i) := by
    ext i
    push_cast at hk
    linear_combination (-1 : ℤ) * hk i
  rw [ht']
  exact h _ fun i ↦ by simp [Int.ModEq]

end Progression

end POLY

end
