-- Prove2me | solution 1 for Gomory69.Asymptotic.Supplement.theorem_15
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:27:32.330622+00:00
-- url     : https://prove2.me/submissions/21538ad5-c361-4b45-8a0c-fa14672c9cfd

import Mathlib
import Definitions.hex_60.hex_96.Def_Gomory69_Lifting_GroupPolyhedron

open Gomory69

/-- The source subvector conclusion holds exactly for the nonzero subvectors, because
its zero-target master convention excludes the zero vector. -/
theorem solution {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (g₀ : G) (t : Gomory69.Lifting.Plus G → ℝ)
    (ht : t ∈ Set.extremePoints ℝ (Gomory69.Lifting.P G g₀))
    (s : Gomory69.Lifting.Plus G → ℕ) (hst : ∀ g, (s g : ℝ) ≤ t g) :
    Gomory69.Lifting.castVec s ∈ Set.extremePoints ℝ
      (Gomory69.Lifting.P G (∑ g : Gomory69.Lifting.Plus G, s g • (g : G))) ↔
      s ≠ 0 := by
        have hinj : Function.Injective (Gomory69.Lifting.castVec (G := G)) := by
          intro a b hab
          funext g
          have := congrFun hab g
          simpa [Gomory69.Lifting.castVec] using this
        constructor
        · intro hext hs0
          have h1 := extremePoints_convexHull_subset hext
          obtain ⟨u, hu, hu'⟩ := h1
          have : u = s := hinj hu'
          exact hu.2 (this.trans hs0)
        · intro hs0
          set h := ∑ g : Gomory69.Lifting.Plus G, s g • (g : G) with hh
          obtain ⟨t', ht'T, rfl⟩ := extremePoints_convexHull_subset ht
          have hle : ∀ g, s g ≤ t' g := by
            intro g
            have := hst g
            simp only [Gomory69.Lifting.castVec] at this
            exact_mod_cast this
          set r : Gomory69.Lifting.Plus G → ℕ := fun g => t' g - s g with hr
          have hsr : ∀ g, s g + r g = t' g := fun g => Nat.add_sub_cancel' (hle g)
          have hcast : Gomory69.Lifting.castVec t' =
              Gomory69.Lifting.castVec s + Gomory69.Lifting.castVec r := by
            funext g
            simp only [Gomory69.Lifting.castVec, Pi.add_apply]
            rw [← hsr g]; push_cast; ring
          have hsum : ∀ u : Gomory69.Lifting.Plus G → ℕ,
              ∑ g : Gomory69.Lifting.Plus G, (u + r) g • (g : G) =
                ∑ g : Gomory69.Lifting.Plus G, u g • (g : G) +
                ∑ g : Gomory69.Lifting.Plus G, r g • (g : G) := by
            intro u
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun g _ => ?_
            simp [add_smul]
          have hg0 : h + ∑ g : Gomory69.Lifting.Plus G, r g • (g : G) = g₀ := by
            rw [hh, ← hsum s, ← ht'T.1]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [Pi.add_apply, hsr g]
          have hT : ∀ u ∈ Gomory69.Lifting.T G h, u + r ∈ Gomory69.Lifting.T G g₀ := by
            intro u hu
            refine ⟨?_, ?_⟩
            · rw [hsum u, hu.1, hg0]
            · intro h0
              apply hu.2
              funext g
              have := congrFun h0 g
              simp only [Pi.add_apply, Pi.zero_apply] at this
              simp only [Pi.zero_apply]
              omega
          have htrans : ∀ a ∈ Gomory69.Lifting.P G h,
              a + Gomory69.Lifting.castVec r ∈ Gomory69.Lifting.P G g₀ := by
            intro a ha
            open Pointwise in
            have hmem : a + Gomory69.Lifting.castVec r ∈
                convexHull ℝ (Gomory69.Lifting.castVec '' Gomory69.Lifting.T G h) +
                  convexHull ℝ {Gomory69.Lifting.castVec r} := by
              rw [convexHull_singleton]
              exact Set.add_mem_add ha rfl
            rw [← convexHull_add] at hmem
            refine convexHull_mono ?_ hmem
            rintro _ ⟨_, ⟨u, hu, rfl⟩, _, rfl, rfl⟩
            refine ⟨u + r, hT u hu, ?_⟩
            funext g
            simp [Gomory69.Lifting.castVec]
          have hsT : s ∈ Gomory69.Lifting.T G h := ⟨rfl, hs0⟩
          rw [mem_extremePoints]
          refine ⟨subset_convexHull ℝ _ ⟨s, hsT, rfl⟩, ?_⟩
          intro a ha b hb hab
          have hab' : Gomory69.Lifting.castVec t' ∈ openSegment ℝ
              (a + Gomory69.Lifting.castVec r) (b + Gomory69.Lifting.castVec r) := by
            rw [hcast, add_comm (Gomory69.Lifting.castVec s), add_comm a, add_comm b,
              mem_openSegment_translate]
            exact hab
          have := (mem_extremePoints.1 ht).2 _ (htrans a ha) _ (htrans b hb) hab'
          rw [hcast] at this
          exact ⟨add_right_cancel this.1, add_right_cancel this.2⟩
