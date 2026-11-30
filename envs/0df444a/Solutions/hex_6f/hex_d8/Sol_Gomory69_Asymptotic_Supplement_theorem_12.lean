-- Prove2me | solution 1 for Gomory69.Asymptotic.Supplement.theorem_12
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:26:16.778798+00:00
-- url     : https://prove2.me/submissions/ab83056e-3d7d-4c72-9c3d-0322e16d2401

import Mathlib
import Definitions.hex_b6.hex_1e.Def_Gomory69_Asymptotic_Supplement_CoordinateSection

open Gomory69
open Gomory69.Asymptotic
open Gomory69.Asymptotic.Supplement

/-- Full-domain correction: the ordinary corner hull also contains the origin at target zero. -/
theorem solution {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (N : Finset G) (hN : 0 ∉ N) (g₀ : G) :
    zeroExtend N '' groupPolyhedron N g₀ =
      convexHull ℝ ((Gomory69.Lifting.P G g₀ ∩ coordinateSpace N) ∪
        (if g₀ = 0 then {0} else ∅)) := by
          classical
          have hne : ∀ g : N, (g : G) ≠ 0 := fun g h => hN (h ▸ g.2)
          let e : N → Gomory69.Lifting.Plus G := fun g => ⟨g.1, hne g⟩
          have he : Function.Injective e := by
            intro a b hab
            apply Subtype.ext
            exact congrArg (fun x : Gomory69.Lifting.Plus G => (x : G)) hab
          let L : (N → ℝ) →ₗ[ℝ] (Gomory69.Lifting.Plus G → ℝ) :=
            { toFun := zeroExtend N
              map_add' := by
                intro x y; funext g; simp only [zeroExtend, Pi.add_apply]; split_ifs <;> simp
              map_smul' := by
                intro c x; funext g
                simp only [zeroExtend, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
                split_ifs <;> simp }
          have hLapp : ∀ x j, L x j = zeroExtend N x j := fun x j => rfl
          set A := L '' (toReal N '' groupSolutions N g₀) with hAdef
          have himg : zeroExtend N '' groupPolyhedron N g₀ = convexHull ℝ A := by
            unfold groupPolyhedron
            rw [hAdef, ← LinearMap.image_convexHull]
            rfl
          set S := Gomory69.Lifting.castVec '' Gomory69.Lifting.T G g₀ with hS
          -- elements of A
          have hA1 : A ⊆ (S ∩ coordinateSpace N) ∪ (if g₀ = 0 then {0} else ∅) := by
            rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
            by_cases h0 : s = 0
            · right
              have hg0 : g₀ = 0 := by
                rw [← hs]; simp [h0]
              rw [if_pos hg0]
              show L (toReal N s) = 0
              have : toReal N s = 0 := by funext g; simp [toReal, h0]
              rw [this, map_zero]
            · left
              let t : Gomory69.Lifting.Plus G → ℕ :=
                fun j => if h : (j : G) ∈ N then s ⟨j, h⟩ else 0
              refine ⟨⟨t, ⟨?_, ?_⟩, ?_⟩, ?_⟩
              · rw [← hs]
                symm
                refine Fintype.sum_of_injective e he (fun i => s i • (i : G)) (fun j => t j • (j : G)) ?_ ?_
                · intro j hj
                  have : (j : G) ∉ N := by
                    intro hjN; exact hj ⟨⟨j, hjN⟩, rfl⟩
                  simp [t, this]
                · intro i
                  simp [t, e]
              · intro ht
                apply h0
                funext i
                have := congrFun ht (e i)
                simpa [t, e] using this
              · funext j
                rw [hLapp]
                simp only [Gomory69.Lifting.castVec, zeroExtend, toReal, t]
                split_ifs <;> simp
              · intro j hj
                rw [hLapp]
                simp [zeroExtend, hj]
          -- elements of S ∩ E(N) lie in A
          have hA2 : S ∩ coordinateSpace N ⊆ A := by
            rintro _ ⟨⟨t, ⟨ht, _⟩, rfl⟩, hE⟩
            have hoff : ∀ j : Gomory69.Lifting.Plus G, (j : G) ∉ N → t j = 0 := by
              intro j hj
              have := hE j hj
              simpa [Gomory69.Lifting.castVec] using this
            refine ⟨toReal N (fun i => t (e i)), ⟨fun i => t (e i), ?_, rfl⟩, ?_⟩
            · show ∑ g : N, t (e g) • (g : G) = g₀
              rw [← ht]
              refine Fintype.sum_of_injective e he (fun i => t (e i) • (i : G)) (fun j => t j • (j : G)) ?_ ?_
              · intro j hj
                have : (j : G) ∉ N := by
                  intro hjN; exact hj ⟨⟨j, hjN⟩, rfl⟩
                simp [hoff j this]
              · intro i; rfl
            · funext j
              rw [hLapp]
              by_cases hj : (j : G) ∈ N
              · simp only [zeroExtend, hj, dif_pos, toReal, Gomory69.Lifting.castVec]
                rfl
              · simp [zeroExtend, hj, Gomory69.Lifting.castVec, hoff j hj]
          -- face argument
          have hface : Gomory69.Lifting.P G g₀ ∩ coordinateSpace N ⊆ convexHull ℝ A := by
            rintro x ⟨hx, hxE⟩
            unfold Gomory69.Lifting.P at hx
            rw [convexHull_eq] at hx
            obtain ⟨ι, u, w, z, hw0, hw1, hz, rfl⟩ := hx
            rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hxE ⊢
            have hnn : ∀ i ∈ u, ∀ j, 0 ≤ z i j := by
              intro i hi j
              obtain ⟨t, _, ht⟩ := hz i hi
              rw [← ht]; exact Nat.cast_nonneg _
            have hzE : ∀ i ∈ u, w i ≠ 0 → z i ∈ coordinateSpace N := by
              intro i hi hwi j hj
              have h1 := hxE j hj
              rw [Finset.sum_apply] at h1
              simp only [Pi.smul_apply, smul_eq_mul] at h1
              have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun k hk => mul_nonneg (hw0 k hk) (hnn k hk j))).1 h1 i hi
              rcases mul_eq_zero.1 h2 with h | h
              · exact absurd h hwi
              · exact h
            rw [← Finset.sum_filter_of_ne (p := fun i => w i ≠ 0)]
            · apply (convex_convexHull ℝ A).sum_mem
              · intro i hi; exact hw0 i (Finset.mem_filter.1 hi).1
              · rw [Finset.sum_filter_ne_zero]; exact hw1
              · intro i hi
                obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
                exact subset_convexHull ℝ A (hA2 ⟨hz i hi1, hzE i hi1 hi2⟩)
            · intro i _ hne' hw
              apply hne'; simp [hw]
          rw [himg]
          apply Set.Subset.antisymm
          · exact convexHull_mono (hA1.trans (Set.union_subset_union_left _
              (Set.inter_subset_inter_left _ (subset_convexHull ℝ S))))
          · apply convexHull_min _ (convex_convexHull ℝ A)
            apply Set.union_subset hface
            split_ifs with hg0
            · rintro _ rfl
              apply subset_convexHull ℝ A
              refine ⟨0, ⟨0, ?_, ?_⟩, map_zero L⟩
              · show ∑ g : N, (0 : N → ℕ) g • (g : G) = g₀
                simp [hg0]
              · funext g; simp [toReal]
            · exact Set.empty_subset _
