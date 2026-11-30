-- Prove2me | solution 1 for Gomory69.Asymptotic.Supplement.theorem_14
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:27:18.442143+00:00
-- url     : https://prove2.me/submissions/2b9927e0-4224-418c-b04f-bd369070d701

import Mathlib
import Definitions.hex_60.hex_96.Def_Gomory69_Lifting_GroupPolyhedron

open Gomory69

theorem solution {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (g₀ : G) (π : Gomory69.Lifting.Plus G → ℝ) (π₀ : ℝ)
    (hface : Gomory69.Lifting.IsFace G g₀ π π₀) (φ : G ≃+ G) :
    Gomory69.Lifting.IsFace G (φ g₀)
      (fun g => Gomory69.Lifting.ext π (φ.symm (g : G))) π₀ := by
        classical
        let e : Gomory69.Lifting.Plus G ≃ Gomory69.Lifting.Plus G :=
          { toFun := fun h => ⟨φ h.1, by
              intro h0; exact h.2 (by simpa using congrArg φ.symm h0)⟩
            invFun := fun h => ⟨φ.symm h.1, by
              intro h0; exact h.2 (by simpa using congrArg φ h0)⟩
            left_inv := fun h => by ext; simp
            right_inv := fun h => by ext; simp }
        have he : ∀ h : Gomory69.Lifting.Plus G, ((e h : Gomory69.Lifting.Plus G) : G) = φ h := fun _ => rfl
        have hes : ∀ h : Gomory69.Lifting.Plus G, ((e.symm h : Gomory69.Lifting.Plus G) : G) = φ.symm h :=
          fun _ => rfl
        have hπ' : (fun g : Gomory69.Lifting.Plus G => Gomory69.Lifting.ext π (φ.symm (g : G))) =
            fun g => π (e.symm g) := by
          funext g
          have hne : φ.symm (g : G) ≠ 0 := (e.symm g).2
          simp only [Gomory69.Lifting.ext, dif_neg hne]
          rfl
        rw [hπ']
        obtain ⟨h1, h2, h3⟩ := hface
        have hdot : ∀ x : Gomory69.Lifting.Plus G → ℝ,
            (fun g => π (e.symm g)) ⬝ᵥ (fun g => x (e.symm g)) = π ⬝ᵥ x := by
          intro x
          simp only [dotProduct]
          exact Equiv.sum_comp e.symm (fun i => π i * x i)
        have hT : ∀ t : Gomory69.Lifting.Plus G → ℕ,
            t ∈ Gomory69.Lifting.T G g₀ ↔ (fun g => t (e.symm g)) ∈ Gomory69.Lifting.T G (φ g₀) := by
          intro t
          simp only [Gomory69.Lifting.T, Set.mem_setOf_eq]
          have hsum : ∑ g : Gomory69.Lifting.Plus G, t (e.symm g) • (g : G) =
              φ (∑ g : Gomory69.Lifting.Plus G, t g • (g : G)) := by
            rw [map_sum]
            simp only [map_nsmul]
            rw [← Equiv.sum_comp e (fun g => t (e.symm g) • (g : G))]
            apply Finset.sum_congr rfl
            intro g _
            simp [he]
          have hz : (fun g => t (e.symm g)) ≠ 0 ↔ t ≠ 0 := by
            constructor
            · intro h ht; apply h; funext g; simp [ht]
            · intro h ht; apply h; funext g
              have := congrFun ht (e g); simpa using this
          rw [hsum, hz, φ.injective.eq_iff]
        let L : (Gomory69.Lifting.Plus G → ℝ) →ₗ[ℝ] (Gomory69.Lifting.Plus G → ℝ) :=
          LinearMap.funLeft ℝ ℝ e.symm
        have hL : ∀ x, L x = fun g => x (e.symm g) := fun _ => rfl
        refine ⟨?_, ?_, ?_⟩
        · intro h; apply h1; funext g
          have := congrFun h (e g); simpa using this
        · intro t ht
          have ht' : (fun g => t (e g)) ∈ Gomory69.Lifting.T G g₀ := by
            rw [hT]; simpa using ht
          have := h2 _ ht'
          rw [← hdot] at this
          simp only [Gomory69.Lifting.castVec, Equiv.apply_symm_apply] at this ⊢
          exact this
        · have hA : Gomory69.Lifting.castVec ''
              {t | t ∈ Gomory69.Lifting.T G (φ g₀) ∧
                (fun g => π (e.symm g)) ⬝ᵥ Gomory69.Lifting.castVec t = π₀} =
              L.toAffineMap '' (Gomory69.Lifting.castVec ''
                {t | t ∈ Gomory69.Lifting.T G g₀ ∧ π ⬝ᵥ Gomory69.Lifting.castVec t = π₀}) := by
            ext y
            simp only [Set.mem_image, Set.mem_setOf_eq, LinearMap.coe_toAffineMap]
            constructor
            · rintro ⟨t, ⟨ht, hv⟩, rfl⟩
              refine ⟨Gomory69.Lifting.castVec (fun g => t (e g)), ⟨fun g => t (e g), ⟨?_, ?_⟩, rfl⟩, ?_⟩
              · rw [hT]; simpa using ht
              · rw [← hdot]
                simp only [Gomory69.Lifting.castVec, Equiv.apply_symm_apply] at hv ⊢
                exact hv
              · rw [hL]; funext g; simp [Gomory69.Lifting.castVec]
            · rintro ⟨x, ⟨t, ⟨ht, hv⟩, rfl⟩, rfl⟩
              refine ⟨fun g => t (e.symm g), ⟨(hT t).1 ht, ?_⟩, ?_⟩
              · rw [← hv, ← hdot]; rfl
              · rfl
          rw [hA, ← AffineSubspace.map_span, AffineSubspace.coe_map, h3]
          ext y
          simp only [Set.mem_image, Set.mem_setOf_eq, LinearMap.coe_toAffineMap]
          constructor
          · rintro ⟨x, hx, rfl⟩
            rw [hL, hdot]; exact hx
          · intro hy
            refine ⟨fun g => y (e g), ?_, ?_⟩
            · rw [← hdot]; simpa using hy
            · rw [hL]; funext g; simp
