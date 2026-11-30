-- Prove2me | solution 1 for Gomory69.Asymptotic.Supplement.theorem_13
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:26:39.37648+00:00
-- url     : https://prove2.me/submissions/800350ec-c123-48d1-98d4-e05d3dc288d7

import Mathlib
import Definitions.hex_2a.hex_5c.Def_Gomory69_MasterFaces_GroupPolyhedron
import Definitions.hex_b6.hex_1e.Def_Gomory69_Asymptotic_Supplement_CoordinateSection

open Gomory69
open Gomory69.Asymptotic
open Gomory69.Asymptotic.Supplement

/-- Corrected THEOREM 13. Facet extension holds except at target zero in the group of order
two; the forward vertex clause holds for every nonzero corner vertex; the vertex-restriction
criterion holds in the trivial direction always and in the converse direction at nonzero target;
and the printed reverse facet implication is refuted by an explicit example. -/
theorem solution {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (N : Finset G) (hN : 0 ∉ N) (g₀ : G) :
    ((g₀ ≠ 0 ∨ Fintype.card G ≠ 2) →
      ∀ (π : N → ℝ) (π₀ : ℝ), Gomory69.MasterFaces.IsFace N g₀ π π₀ →
        ∃ π' : Gomory69.Lifting.Plus G → ℝ,
          Gomory69.Lifting.IsFace G g₀ π' π₀ ∧
          ∀ g : N, Gomory69.Lifting.ext π' (g : G) = π g) ∧
    (∀ x : N → ℝ, x ∈ Set.extremePoints ℝ (groupPolyhedron N g₀) → x ≠ 0 →
      zeroExtend N x ∈ Set.extremePoints ℝ (Gomory69.Lifting.P G g₀)) ∧
    (∀ x ∈ Set.extremePoints ℝ (Gomory69.Lifting.P G g₀),
      (∃ y ∈ Set.extremePoints ℝ (groupPolyhedron N g₀), zeroExtend N y = x) →
        x ∈ coordinateSpace N) ∧
    (g₀ ≠ 0 → ∀ x ∈ Set.extremePoints ℝ (Gomory69.Lifting.P G g₀),
      x ∈ coordinateSpace N →
        ∃ y ∈ Set.extremePoints ℝ (groupPolyhedron N g₀), zeroExtend N y = x) ∧
    (Gomory69.Lifting.IsFace (ZMod 4) 3
        (fun g => ((g : ZMod 4).val : ℝ)) 3 ∧
      ¬ Gomory69.MasterFaces.IsFace ({2, 3} : Finset (ZMod 4)) 3
        (fun g => ((g : ZMod 4).val : ℝ)) 3) := by
          · have h24 :    (∀ x : N → ℝ, x ∈ Set.extremePoints ℝ (groupPolyhedron N g₀) → x ≠ 0 →
                zeroExtend N x ∈ Set.extremePoints ℝ (Gomory69.Lifting.P G g₀)) ∧
              (∀ x ∈ Set.extremePoints ℝ (Gomory69.Lifting.P G g₀),
                (∃ y ∈ Set.extremePoints ℝ (groupPolyhedron N g₀), zeroExtend N y = x) →
                  x ∈ coordinateSpace N) ∧
              (g₀ ≠ 0 → ∀ x ∈ Set.extremePoints ℝ (Gomory69.Lifting.P G g₀),
                x ∈ coordinateSpace N →
                  ∃ y ∈ Set.extremePoints ℝ (groupPolyhedron N g₀), zeroExtend N y = x) := by
              let e : N → Gomory69.Lifting.Plus G := fun g => ⟨g.1, fun h => hN (h ▸ g.2)⟩
              have he : Function.Injective e := by
                intro a b h
                exact Subtype.ext (by simpa [e] using congrArg Subtype.val h)
              let R : (Gomory69.Lifting.Plus G → ℝ) →ₗ[ℝ] (N → ℝ) := LinearMap.funLeft ℝ ℝ e
              have hR : ∀ x g, R x g = x (e g) := fun _ _ => rfl
              let Z : (N → ℝ) →ₗ[ℝ] (Gomory69.Lifting.Plus G → ℝ) :=
                { toFun := zeroExtend N
                  map_add' := by
                    intro a b; funext g; simp only [zeroExtend, Pi.add_apply]; split_ifs <;> simp
                  map_smul' := by
                    intro c a; funext g; simp only [zeroExtend, Pi.smul_apply, RingHom.id_apply]
                    split_ifs <;> simp }
              have hZ : ∀ y, Z y = zeroExtend N y := fun _ => rfl
              have hRZ : ∀ y, R (zeroExtend N y) = y := by
                intro y; funext g
                simp [hR, zeroExtend, e]
              have hZR : ∀ x ∈ coordinateSpace N, zeroExtend N (R x) = x := by
                intro x hx; funext g
                by_cases hg : (g : G) ∈ N
                · simp [zeroExtend, hg, hR, e]
                · simp [zeroExtend, hg, hx g hg]
              have hsum : ∀ {M : Type u_1} [AddCommMonoid M] (f : Gomory69.Lifting.Plus G → M),
                  (∀ g : Gomory69.Lifting.Plus G, (g : G) ∉ N → f g = 0) → ∑ g, f g = ∑ g : N, f (e g) := by
                intro M _ f hf
                refine (Fintype.sum_of_injective e he (fun g => f (e g)) f ?_ (fun _ => rfl)).symm
                intro g hg
                apply hf
                intro hgN
                exact hg ⟨⟨g, hgN⟩, rfl⟩
              have nonneg : ∀ x ∈ Gomory69.Lifting.P G g₀, ∀ g, 0 ≤ x g := by
                intro x hx
                have hx' : x ∈ {x : Gomory69.Lifting.Plus G → ℝ | ∀ g, 0 ≤ x g} := by
                  refine convexHull_min ?_ ?_ hx
                  · rintro _ ⟨t, -, rfl⟩ g
                    exact Nat.cast_nonneg _
                  · intro a ha b hb θa θb hθa hθb _ g
                    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                    have := ha g; have := hb g
                    positivity
                exact hx'
              -- extension of a corner solution
              let X : (N → ℕ) → (Gomory69.Lifting.Plus G → ℕ) := fun s g =>
                if h : (g : G) ∈ N then s ⟨g, h⟩ else 0
              have hX : ∀ s, zeroExtend N (toReal N s) = Gomory69.Lifting.castVec (X s) := by
                intro s; funext g
                simp only [zeroExtend, toReal, Gomory69.Lifting.castVec, X]
                split_ifs <;> simp
              have hXsum : ∀ s, ∑ g, X s g • (g : G) = ∑ g : N, s g • (g : G) := by
                intro s
                rw [hsum]
                · refine Finset.sum_congr rfl ?_
                  intro g _
                  simp [X, e]
                · intro g hg; simp [X, hg]
              have hC : ∀ a ∈ Gomory69.Lifting.P G g₀, a ∈ coordinateSpace N →
                  R a ∈ groupPolyhedron N g₀ := by
                intro a ha haE
                unfold Gomory69.Lifting.P at ha
                rw [convexHull_eq] at ha
                obtain ⟨ι, s, w, z, hw0, hw1, hz, hcm⟩ := ha
                rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
                have hzE : ∀ i ∈ s, w i ≠ 0 → z i ∈ coordinateSpace N := by
                  intro i hi hwi g hg
                  have h0 : a g = 0 := haE g hg
                  rw [← hcm, Finset.sum_apply] at h0
                  simp only [Pi.smul_apply, smul_eq_mul] at h0
                  have hnn : ∀ j ∈ s, 0 ≤ w j * z j g := by
                    intro j hj
                    obtain ⟨u, -, hu⟩ := hz j hj
                    rw [← hu]
                    exact mul_nonneg (hw0 j hj) (Nat.cast_nonneg _)
                  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 i hi
                  rcases mul_eq_zero.1 this with h | h
                  · exact absurd h hwi
                  · exact h
                have hRa : R a = (s.filter (fun i => w i ≠ 0)).centerMass w (fun i => R (z i)) := by
                  rw [Finset.centerMass_filter_ne_zero, Finset.centerMass_eq_of_sum_1 _ _ hw1, ← hcm,
                    map_sum]
                  simp only [map_smul]
                rw [hRa]
                unfold groupPolyhedron
                apply Finset.centerMass_mem_convexHull
                · intro i hi; exact hw0 i (Finset.mem_filter.1 hi).1
                · rw [Finset.sum_filter_ne_zero, hw1]; exact one_pos
                · intro i hi
                  obtain ⟨his, hwi⟩ := Finset.mem_filter.1 hi
                  have hE := hzE i his hwi
                  obtain ⟨u, huT, hu⟩ := hz i his
                  refine ⟨fun g => u (e g), ?_, ?_⟩
                  · show ∑ g : N, u (e g) • (g : G) = g₀
                    rw [← huT.1]
                    symm
                    rw [hsum]
                    · intro g hg
                      have := hE g hg
                      rw [← hu] at this
                      simp only [Gomory69.Lifting.castVec, Nat.cast_eq_zero] at this
                      simp [this]
                  · rw [← hu]; rfl
              have hA : g₀ ≠ 0 → ∀ y ∈ groupPolyhedron N g₀, zeroExtend N y ∈ Gomory69.Lifting.P G g₀ := by
                intro hg0 y hy
                rw [← hZ]
                have : Z y ∈ Z '' groupPolyhedron N g₀ := ⟨y, hy, rfl⟩
                unfold groupPolyhedron at this
                rw [LinearMap.image_convexHull] at this
                refine convexHull_mono ?_ this
                rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
                refine ⟨X s, ⟨?_, ?_⟩, (hX s).symm⟩
                · rw [hXsum]; exact hs
                · intro h0
                  apply hg0
                  rw [← hs, ← hXsum, h0]
                  simp
              refine ⟨?_, ?_, ?_⟩
              · intro x hx hx0
                obtain ⟨s, hs, rfl⟩ := extremePoints_convexHull_subset hx
                have hxT : X s ∈ Gomory69.Lifting.T G g₀ := by
                  refine ⟨?_, ?_⟩
                  · rw [hXsum]; exact hs
                  · intro h0
                    apply hx0
                    funext g
                    have := congrFun h0 (e g)
                    simpa [X, e, toReal] using this
                rw [mem_extremePoints]
                refine ⟨?_, ?_⟩
                · rw [hX]; exact subset_convexHull ℝ _ ⟨X s, hxT, rfl⟩
                · intro a ha b hb hab
                  obtain ⟨θa, θb, hθa, hθb, hθ, heq⟩ := hab
                  have haE : a ∈ coordinateSpace N := by
                    intro g hg
                    have h1 := congrFun heq g
                    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zeroExtend, hg, dite_false] at h1
                    have := nonneg a ha g; have := nonneg b hb g
                    nlinarith [mul_nonneg hθb.le (nonneg b hb g)]
                  have hbE : b ∈ coordinateSpace N := by
                    intro g hg
                    have h1 := congrFun heq g
                    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zeroExtend, hg, dite_false] at h1
                    have := nonneg a ha g; have := nonneg b hb g
                    nlinarith [mul_nonneg hθa.le (nonneg a ha g)]
                  have hseg : toReal N s ∈ openSegment ℝ (R a) (R b) := by
                    refine ⟨θa, θb, hθa, hθb, hθ, ?_⟩
                    rw [← map_smul, ← map_smul, ← map_add, heq, hRZ]
                  have := (mem_extremePoints.1 hx).2 (R a) (hC a ha haE) (R b) (hC b hb hbE) hseg
                  refine ⟨?_, ?_⟩
                  · rw [← hZR a haE, this.1]
                  · rw [← hZR b hbE, this.2]
              · rintro x - ⟨y, -, rfl⟩ g hg
                simp [zeroExtend, hg]
              · intro hg0 x hx hxE
                have hxP := (mem_extremePoints.1 hx).1
                refine ⟨R x, ?_, hZR x hxE⟩
                rw [mem_extremePoints]
                refine ⟨hC x hxP hxE, ?_⟩
                intro a ha b hb hab
                obtain ⟨θa, θb, hθa, hθb, hθ, heq⟩ := hab
                have hseg : x ∈ openSegment ℝ (zeroExtend N a) (zeroExtend N b) := by
                  refine ⟨θa, θb, hθa, hθb, hθ, ?_⟩
                  rw [← hZ, ← hZ, ← map_smul, ← map_smul, ← map_add, heq, hZ, hZR x hxE]
                have := (mem_extremePoints.1 hx).2 _ (hA hg0 a ha) _ (hA hg0 b hb) hseg
                refine ⟨?_, ?_⟩
                · rw [← hRZ a, this.1]
                · rw [← hRZ b, this.2]
            have h5 : (Gomory69.Lifting.IsFace (ZMod 4) 3
                  (fun g => ((g : ZMod 4).val : ℝ)) 3 ∧
                ¬ Gomory69.MasterFaces.IsFace ({2, 3} : Finset (ZMod 4)) 3
                  (fun g => ((g : ZMod 4).val : ℝ)) 3) := by
              have hunivP : (Finset.univ : Finset (Gomory69.Lifting.Plus (ZMod 4))) =
                  {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
              have hsumP : ∀ {M : Type} [AddCommMonoid M] (f : Gomory69.Lifting.Plus (ZMod 4) → M),
                  ∑ g, f g = f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
                intro M _ f
                rw [hunivP, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
                  Finset.sum_singleton, add_assoc]
              have hsumN : ∀ f : ↥({2, 3} : Finset (ZMod 4)) → ℝ,
                  ∑ g, f g = f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
                intro f
                have : (Finset.univ : Finset ↥({2, 3} : Finset (ZMod 4))) =
                  {⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
                rw [this, Finset.sum_insert (by decide), Finset.sum_singleton]
              have v1 : (1 : ZMod 4).val = 1 := rfl
              have v2 : (2 : ZMod 4).val = 2 := rfl
              have v3 : (3 : ZMod 4).val = 3 := rfl
              have d21 : ((2 : ZMod 4) = 1) = False := by simp only [eq_iff_iff, iff_false]; decide
              have d31 : ((3 : ZMod 4) = 1) = False := by simp only [eq_iff_iff, iff_false]; decide
              have d32 : ((3 : ZMod 4) = 2) = False := by simp only [eq_iff_iff, iff_false]; decide
              constructor
              · set π : Gomory69.Lifting.Plus (ZMod 4) → ℝ := fun g => ((g : ZMod 4).val : ℝ) with hπ
                have hdot : ∀ x : Gomory69.Lifting.Plus (ZMod 4) → ℝ,
                    π ⬝ᵥ x = x ⟨1, by decide⟩ + 2 * x ⟨2, by decide⟩ + 3 * x ⟨3, by decide⟩ := by
                  intro x
                  simp only [dotProduct]
                  rw [hsumP]
                  simp only [hπ, v1, v2, v3]
                  push_cast; ring
                refine ⟨?_, ?_, ?_⟩
                · intro h
                  have := congrFun h ⟨1, by decide⟩
                  simp only [hπ, Pi.zero_apply, v1] at this
                  norm_num at this
                · rintro t ⟨ht, -⟩
                  rw [hsumP] at ht
                  rw [hdot]
                  simp only [Gomory69.Lifting.castVec]
                  have h2 := congrArg ZMod.val ht
                  simp only [nsmul_eq_mul] at h2
                  have h3 : ((t ⟨1, by decide⟩ + 2 * t ⟨2, by decide⟩ + 3 * t ⟨3, by decide⟩ : ℕ) : ZMod 4)
                      = (t ⟨1, by decide⟩ : ZMod 4) * 1 + (t ⟨2, by decide⟩ : ZMod 4) * 2 + (t ⟨3, by decide⟩ : ZMod 4) * 3 := by
                    push_cast; ring
                  rw [← h3, ZMod.val_natCast, v3] at h2
                  have : 3 ≤ t ⟨1, by decide⟩ + 2 * t ⟨2, by decide⟩ + 3 * t ⟨3, by decide⟩ := by omega
                  exact_mod_cast this
                · ext x
                  simp only [Set.mem_setOf_eq, SetLike.mem_coe]
                  constructor
                  · intro hx
                    refine affineSpan_induction hx ?_ ?_
                    · rintro y ⟨t, ⟨-, ht⟩, rfl⟩
                      exact ht
                    · intro c u v w hu hv hw
                      simp only [vsub_eq_sub, vadd_eq_add, dotProduct_add, dotProduct_smul, dotProduct_sub,
                        hu, hv, hw, smul_eq_mul]
                      ring
                  · intro hx
                    rw [hdot] at hx
                    let mk : ℕ → ℕ → ℕ → (Gomory69.Lifting.Plus (ZMod 4) → ℕ) := fun a b c g =>
                      if (g : ZMod 4) = 1 then a else if (g : ZMod 4) = 2 then b else c
                    have hmem : ∀ a b c : ℕ, (a • (1 : ZMod 4) + b • 2 + c • 3 = 3) → a + 2 * b + 3 * c = 3 →
                        Gomory69.Lifting.castVec (mk a b c) ∈ Gomory69.Lifting.castVec ''
                          {t | t ∈ Gomory69.Lifting.T (ZMod 4) 3 ∧ π ⬝ᵥ Gomory69.Lifting.castVec t = 3} := by
                      intro a b c h1 h2
                      refine ⟨mk a b c, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
                      · rw [hsumP]; simpa [mk, d21, d31, d32] using h1
                      · intro h0
                        have e1 := congrFun h0 ⟨1, by decide⟩
                        have e2 := congrFun h0 ⟨2, by decide⟩
                        have e3 := congrFun h0 ⟨3, by decide⟩
                        simp [mk, d21, d31, d32] at e1 e2 e3
                        omega
                      · rw [hdot]; simp [mk, Gomory69.Lifting.castVec, d21, d31, d32]; exact_mod_cast h2
                    have p1 := hmem 3 0 0 (by decide) (by norm_num)
                    have p2 := hmem 1 1 0 (by decide) (by norm_num)
                    have p3 := hmem 0 0 1 (by decide) (by norm_num)
                    have key : x = (x ⟨2, by decide⟩ • (Gomory69.Lifting.castVec (mk 1 1 0) -ᵥ
                        Gomory69.Lifting.castVec (mk 3 0 0)) + x ⟨3, by decide⟩ •
                        (Gomory69.Lifting.castVec (mk 0 0 1) -ᵥ Gomory69.Lifting.castVec (mk 3 0 0))) +ᵥ
                        Gomory69.Lifting.castVec (mk 3 0 0) := by
                      funext g
                      have hg3 : g = ⟨1, by decide⟩ ∨ g = ⟨2, by decide⟩ ∨ g = ⟨3, by decide⟩ := by
                        have := Finset.mem_univ g
                        rw [hunivP] at this
                        simpa using this
                      rcases hg3 with rfl | rfl | rfl
                      · simp [mk, Gomory69.Lifting.castVec, d21, d31, d32]
                        linarith
                      · simp [mk, Gomory69.Lifting.castVec, d21, d31, d32]
                      · simp [mk, Gomory69.Lifting.castVec, d21, d31, d32]
                    rw [key]
                    refine AffineSubspace.vadd_mem_of_mem_direction ?_ (subset_affineSpan ℝ _ p1)
                    rw [direction_affineSpan]
                    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ p2 p1))
                      (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ p3 p1))
              · rintro ⟨-, -, h⟩
                let x0 : ↥({2, 3} : Finset (ZMod 4)) → ℝ := fun g => if (g : ZMod 4) = 2 then 3/2 else 0
                have hx0 : x0 ∈ (affineSpan ℝ (Gomory69.MasterFaces.tightSolutions ({2, 3} : Finset (ZMod 4)) 3
                    (fun g => ((g : ZMod 4).val : ℝ)) 3) : Set _) := by
                  rw [h]
                  simp only [Set.mem_setOf_eq, Gomory69.MasterFaces.dot]
                  rw [hsumN]
                  simp [x0, v2, v3, d32]
                  norm_num
                have : x0 ⟨2, by decide⟩ = 0 := by
                  refine affineSpan_induction hx0 ?_ ?_
                  · rintro y ⟨t, -, rfl, ht⟩
                    simp only [Gomory69.MasterFaces.dot, Gomory69.MasterFaces.castSolution] at ht ⊢
                    rw [hsumN] at ht
                    simp only [v2, v3] at ht
                    have : 2 * t ⟨2, by decide⟩ + 3 * t ⟨3, by decide⟩ = 3 := by
                      have h' : ((2 * t ⟨2, by decide⟩ + 3 * t ⟨3, by decide⟩ : ℕ) : ℝ) = 3 := by
                        push_cast at ht ⊢; linarith
                      exact_mod_cast h'
                    have : t ⟨2, by decide⟩ = 0 := by omega
                    simp [this]
                  · intro c u v w hu hv hw
                    simp [hu, hv, hw]
                simp [x0] at this
            have h1 : ((g₀ ≠ 0 ∨ Fintype.card G ≠ 2) →
                ∀ (π : N → ℝ) (π₀ : ℝ), Gomory69.MasterFaces.IsFace N g₀ π π₀ →
                  ∃ π' : Gomory69.Lifting.Plus G → ℝ,
                    Gomory69.Lifting.IsFace G g₀ π' π₀ ∧
                    ∀ g : N, Gomory69.Lifting.ext π' (g : G) = π g) := by
              intro hcase π π₀ hF
              let e : N → Gomory69.Lifting.Plus G := fun g => ⟨g.1, fun h => hN (h ▸ g.2)⟩
              have he : Function.Injective e := by
                intro a b h
                exact Subtype.ext (by simpa [e] using congrArg Subtype.val h)
              have hsum : ∀ {M : Type u_1} [AddCommMonoid M] (f : Gomory69.Lifting.Plus G → M),
                  (∀ g : Gomory69.Lifting.Plus G, (g : G) ∉ N → f g = 0) → ∑ g, f g = ∑ g : N, f (e g) := by
                intro M _ f hf
                refine (Fintype.sum_of_injective e he (fun g => f (e g)) f ?_ (fun _ => rfl)).symm
                intro g hg
                apply hf
                intro hgN
                exact hg ⟨⟨g, hgN⟩, rfl⟩
              have hsumR : ∀ (f : Gomory69.Lifting.Plus G → ℝ),
                  (∀ g : Gomory69.Lifting.Plus G, (g : G) ∉ N → f g = 0) → ∑ g, f g = ∑ g : N, f (e g) := by
                intro f hf
                refine (Fintype.sum_of_injective e he (fun g => f (e g)) f ?_ (fun _ => rfl)).symm
                intro g hg
                apply hf
                intro hgN
                exact hg ⟨⟨g, hgN⟩, rfl⟩
              set n := Fintype.card G with hn
              have hnpos : 0 < n := Fintype.card_pos
              have hng : ∀ g : G, n • g = 0 := fun g => card_nsmul_eq_zero
              have hmod : ∀ (a : ℕ) (g : G), (a % n) • g = a • g := by
                intro a g
                conv_rhs => rw [← Nat.mod_add_div a n]
                rw [add_nsmul, mul_comm, mul_nsmul, hng]; simp
              let TS : Finset (Gomory69.Lifting.Plus G) → Set (Gomory69.Lifting.Plus G → ℕ) := fun S =>
                {t | (∀ g, g ∉ S → t g = 0) ∧ ∑ g, t g • (g : G) = g₀ ∧ t ≠ 0}
              let FS : Finset (Gomory69.Lifting.Plus G) → (Gomory69.Lifting.Plus G → ℝ) → Prop := fun S p =>
                (∀ g, g ∉ S → p g = 0) ∧ (∃ g, p g ≠ 0) ∧
                (∀ t ∈ TS S, π₀ ≤ p ⬝ᵥ Gomory69.Lifting.castVec t) ∧
                ∀ x : Gomory69.Lifting.Plus G → ℝ, (∀ g, g ∉ S → x g = 0) → p ⬝ᵥ x = π₀ →
                  x ∈ affineSpan ℝ (Gomory69.Lifting.castVec ''
                    {t | t ∈ TS S ∧ p ⬝ᵥ Gomory69.Lifting.castVec t = π₀})
              have hcv_add : ∀ a b : Gomory69.Lifting.Plus G → ℕ, Gomory69.Lifting.castVec (a + b) =
                  Gomory69.Lifting.castVec a + Gomory69.Lifting.castVec b := by
                intro a b; funext g; simp [Gomory69.Lifting.castVec]
              have hcv_single : ∀ (g : Gomory69.Lifting.Plus G) (k : ℕ),
                  Gomory69.Lifting.castVec (Pi.single g k) = Pi.single g (k : ℝ) := by
                intro g k; funext g'; simp only [Gomory69.Lifting.castVec, Pi.single_apply]; split_ifs <;> simp
              have hcv_upd : ∀ (u : Gomory69.Lifting.Plus G → ℕ) (g : Gomory69.Lifting.Plus G) (k : ℕ),
                  Gomory69.Lifting.castVec (Function.update u g k) =
                    Function.update (Gomory69.Lifting.castVec u) g (k : ℝ) := by
                intro u g k; funext g'; simp only [Gomory69.Lifting.castVec, Function.update_apply]
                split_ifs <;> simp
              have hsingle : ∀ (g : Gomory69.Lifting.Plus G) (k : ℕ),
                  ∑ g', (Pi.single g k : Gomory69.Lifting.Plus G → ℕ) g' • (g' : G) = k • (g : G) := by
                intro g k
                rw [Finset.sum_eq_single g]
                · simp
                · intro b _ hb; simp [Pi.single_apply, hb]
                · simp
              have hsum_upd : ∀ (u : Gomory69.Lifting.Plus G → ℕ) (h : Gomory69.Lifting.Plus G),
                  ∑ g, u g • (g : G) = ∑ g, Function.update u h 0 g • (g : G) + u h • (h : G) := by
                intro u h
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h), ← Finset.add_sum_erase _ _ (Finset.mem_univ h)]
                simp only [Function.update_self, zero_smul, zero_add]
                rw [add_comm]; congr 1
                apply Finset.sum_congr rfl; intro g hg; rw [Function.update_of_ne (Finset.ne_of_mem_erase hg)]
              -- final conversion
              have hfinal : ∀ p, FS Finset.univ p → Gomory69.Lifting.IsFace G g₀ p π₀ := by
                intro p hp
                obtain ⟨-, ⟨g, hg⟩, hv, hs⟩ := hp
                have hT : ∀ t, t ∈ TS Finset.univ ↔ t ∈ Gomory69.Lifting.T G g₀ := by
                  intro t; simp [TS, Gomory69.Lifting.T]
                have hset : {t | t ∈ TS Finset.univ ∧ p ⬝ᵥ Gomory69.Lifting.castVec t = π₀} =
                    {t | t ∈ Gomory69.Lifting.T G g₀ ∧ p ⬝ᵥ Gomory69.Lifting.castVec t = π₀} := by
                  ext t; simp only [Set.mem_setOf_eq, hT]
                refine ⟨fun h => hg (by simp [h]), fun t ht => hv t ((hT t).2 ht), ?_⟩
                ext x
                simp only [Set.mem_setOf_eq, SetLike.mem_coe]
                constructor
                · intro hx
                  refine affineSpan_induction hx ?_ ?_
                  · rintro y ⟨t, ⟨-, ht⟩, rfl⟩
                    exact ht
                  · intro c u v w hu hv hw
                    simp only [vsub_eq_sub, vadd_eq_add, dotProduct_add, dotProduct_smul, dotProduct_sub,
                      hu, hv, hw, smul_eq_mul]
                    ring
                · intro hx
                  have := hs x (by simp) hx
                  rw [hset] at this
                  exact this

              have step : ∀ (S : Finset (Gomory69.Lifting.Plus G)) (p : Gomory69.Lifting.Plus G → ℝ)
                  (h : Gomory69.Lifting.Plus G), FS S p → h ∉ S →
                  ∃ α : ℝ, FS (insert h S) (Function.update p h α) := by
                intro S p h hFS hh
                obtain ⟨hsupp, ⟨g1, hg1⟩, hval, hspan⟩ := hFS
                have hph : p h = 0 := hsupp h hh
                have hg1S : g1 ∈ S := by
                  by_contra hc; exact hg1 (hsupp g1 hc)
                have hne : (Gomory69.Lifting.castVec ''
                    {t | t ∈ TS S ∧ p ⬝ᵥ Gomory69.Lifting.castVec t = π₀}).Nonempty := by
                  have hx := hspan (Pi.single g1 (π₀ / p g1)) (by
                      intro g hg
                      have : g ≠ g1 := fun h => hg (h ▸ hg1S)
                      simp [Pi.single_apply, this]) (by rw [dotProduct_single]; field_simp)
                  exact (affineSpan_nonempty (k := ℝ)).1 ⟨_, hx⟩
                obtain ⟨_, ⟨t0, ⟨⟨ht0S, ht0sum, ht0ne⟩, ht0tight⟩, rfl⟩⟩ := hne
                have hpnn : ∀ g, 0 ≤ p g := by
                  intro g
                  by_cases hgS : g ∈ S
                  · have hmem : t0 + Pi.single g n ∈ TS S := by
                      refine ⟨?_, ?_, ?_⟩
                      · intro g' hg'
                        have : g' ≠ g := fun h => hg' (h ▸ hgS)
                        simp [ht0S g' hg', Pi.single_apply, this]
                      · simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib, hsingle, hng, add_zero]
                        exact ht0sum
                      · intro h0; apply ht0ne; funext g'
                        have := congrFun h0 g'
                        simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
                        omega
                    have := hval _ hmem
                    rw [hcv_add, hcv_single, dotProduct_add, dotProduct_single, ht0tight] at this
                    have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
                    nlinarith
                  · rw [hsupp g hgS]
                let F : Finset ((Gomory69.Lifting.Plus G → ℕ) × ℕ) :=
                  ((Fintype.piFinset fun _ : Gomory69.Lifting.Plus G => Finset.range n) ×ˢ Finset.Icc 1 n).filter
                    (fun q => (∀ g, g ∉ S → q.1 g = 0) ∧ ∑ g, q.1 g • (g : G) + q.2 • (h : G) = g₀)
                let r : (Gomory69.Lifting.Plus G → ℕ) × ℕ → ℝ := fun q =>
                  (π₀ - p ⬝ᵥ Gomory69.Lifting.castVec q.1) / q.2
                let red : (Gomory69.Lifting.Plus G → ℕ) → (Gomory69.Lifting.Plus G → ℕ) := fun t g => t g % n
                have hred_sum : ∀ t, ∑ g, red t g • (g : G) = ∑ g, t g • (g : G) := by
                  intro t; simp only [red, hmod]
                have hred_dot : ∀ t, p ⬝ᵥ Gomory69.Lifting.castVec (red t) ≤ p ⬝ᵥ Gomory69.Lifting.castVec t := by
                  intro t; simp only [dotProduct, Gomory69.Lifting.castVec, red]
                  apply Finset.sum_le_sum; intro g _
                  apply mul_le_mul_of_nonneg_left _ (hpnn g)
                  exact_mod_cast Nat.mod_le _ _
                have hred_supp : ∀ t : Gomory69.Lifting.Plus G → ℕ, (∀ g, g ∉ S → t g = 0) →
                    ∀ g, g ∉ S → red t g = 0 := by
                  intro t ht g hg; simp [red, ht g hg]
                have hred_mem : ∀ t, red t ∈ Fintype.piFinset fun _ : Gomory69.Lifting.Plus G => Finset.range n := by
                  intro t; simp [red, Fintype.mem_piFinset, Nat.mod_lt _ hnpos]
                have hmemF : ∀ (t : Gomory69.Lifting.Plus G → ℕ) (k : ℕ), 1 ≤ k → k ≤ n →
                    (∀ g, g ∉ S → t g = 0) → ∑ g, t g • (g : G) + k • (h : G) = g₀ → (red t, k) ∈ F := by
                  intro t k hk1 hkn hts hteq
                  simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
                  exact ⟨⟨hred_mem t, hk1, hkn⟩, hred_supp t hts, by rw [hred_sum]; exact hteq⟩
                have h0F : (red t0, n) ∈ F := hmemF t0 n hnpos le_rfl ht0S (by rw [hng, add_zero, ht0sum])
                obtain ⟨q, hqF, hqmax⟩ := Finset.exists_max_image F r ⟨_, h0F⟩
                simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hqF
                obtain ⟨⟨-, hk1, hkn⟩, hqS, hqsum⟩ := hqF
                have hα0 : 0 ≤ r q := by
                  refine le_trans ?_ (hqmax _ h0F)
                  exact div_nonneg (by linarith [hred_dot t0]) (Nat.cast_nonneg _)
                refine ⟨r q, ?_⟩
                have hupd : Function.update p h (r q) = p + Pi.single h (r q) := by
                  funext g
                  rcases eq_or_ne g h with rfl | hg
                  · simp [hph]
                  · simp [hg]
                have hdot' : ∀ x : Gomory69.Lifting.Plus G → ℝ,
                    Function.update p h (r q) ⬝ᵥ x = p ⬝ᵥ x + r q * x h := by
                  intro x; rw [hupd, add_dotProduct, single_dotProduct]
                have hdot_upd : ∀ x : Gomory69.Lifting.Plus G → ℝ, p ⬝ᵥ x = p ⬝ᵥ Function.update x h 0 := by
                  intro x; simp only [dotProduct]; apply Finset.sum_congr rfl; intro g _
                  rcases eq_or_ne g h with rfl | hg
                  · simp [hph]
                  · simp [hg]
                have hqh : q.1 h = 0 := hqS h hh
                have hold : ∀ t ∈ TS S, t ∈ TS (insert h S) ∧
                    Function.update p h (r q) ⬝ᵥ Gomory69.Lifting.castVec t = p ⬝ᵥ Gomory69.Lifting.castVec t := by
                  intro t ht
                  obtain ⟨hts, htsum, htne⟩ := ht
                  refine ⟨⟨fun g hg => hts g (fun h' => hg (Finset.mem_insert_of_mem h')), htsum, htne⟩, ?_⟩
                  rw [hdot']
                  simp [Gomory69.Lifting.castVec, hts h hh]

                have hustar : Function.update q.1 h q.2 ∈ TS (insert h S) := by
                  refine ⟨?_, ?_, ?_⟩
                  · intro g hg
                    have hgh : g ≠ h := fun h' => hg (h' ▸ Finset.mem_insert_self _ _)
                    rw [Function.update_of_ne hgh]
                    exact hqS g (fun h' => hg (Finset.mem_insert_of_mem h'))
                  · rw [hsum_upd _ h, Function.update_idem, Function.update_self]
                    rw [show Function.update q.1 h 0 = q.1 from by rw [← hqh]; exact Function.update_eq_self _ _]
                    exact hqsum
                  · intro h0
                    have := congrFun h0 h
                    simp only [Function.update_self, Pi.zero_apply] at this
                    omega
                have hk : (0 : ℝ) < q.2 := by exact_mod_cast hk1
                have hustar_t : Function.update p h (r q) ⬝ᵥ
                    Gomory69.Lifting.castVec (Function.update q.1 h q.2) = π₀ := by
                  rw [hdot', hcv_upd, Function.update_self, hdot_upd, Function.update_idem,
                    ← Nat.cast_zero, ← hqh, ← hcv_upd, Function.update_eq_self]
                  simp only [r]
                  field_simp
                  ring
                refine ⟨?_, ⟨g1, ?_⟩, ?_, ?_⟩
                · intro g hg
                  have hgh : g ≠ h := fun h' => hg (h' ▸ Finset.mem_insert_self _ _)
                  rw [Function.update_of_ne hgh]
                  exact hsupp g (fun h' => hg (Finset.mem_insert_of_mem h'))
                · have : g1 ≠ h := fun h' => hh (h' ▸ hg1S)
                  rw [Function.update_of_ne this]; exact hg1
                · intro u hu
                  obtain ⟨hus, husum, hune⟩ := hu
                  rw [hdot']
                  set t := Function.update u h 0 with ht_def
                  have hts : ∀ g, g ∉ S → t g = 0 := by
                    intro g hg
                    rcases eq_or_ne g h with rfl | hgh
                    · simp [t]
                    · rw [ht_def, Function.update_of_ne hgh]
                      exact hus g (by simp [hgh, hg])
                  have hdu : p ⬝ᵥ Gomory69.Lifting.castVec u = p ⬝ᵥ Gomory69.Lifting.castVec t := by
                    rw [hdot_upd, ht_def, hcv_upd]; simp
                  have hcu : Gomory69.Lifting.castVec u h = (u h : ℝ) := rfl
                  rw [hcu, hdu]
                  rcases Nat.eq_zero_or_pos (u h) with hk0 | hkpos
                  · have htT : t ∈ TS S := by
                      refine ⟨hts, ?_, ?_⟩
                      · rw [hsum_upd u h, hk0, zero_smul, add_zero] at husum; exact husum
                      · rw [ht_def, ← hk0, Function.update_eq_self]; exact hune
                    have := hval t htT
                    rw [hk0]; simpa using this
                  · have hk'mem : (red t, (u h - 1) % n + 1) ∈ F := by
                      refine hmemF t _ (by omega) (by have := Nat.mod_lt (u h - 1) hnpos; omega) hts ?_
                      rw [add_nsmul, hmod, one_nsmul, ← succ_nsmul, Nat.sub_add_cancel hkpos, ← hsum_upd]
                      exact husum
                    have h1 := hqmax _ hk'mem
                    have hk'pos : (0 : ℝ) < ((u h - 1) % n + 1 : ℕ) := by positivity
                    simp only [r] at h1
                    rw [div_le_iff₀ hk'pos] at h1
                    have hk'le : (((u h - 1) % n + 1 : ℕ) : ℝ) ≤ u h := by
                      have := Nat.mod_le (u h - 1) n
                      exact_mod_cast (show (u h - 1) % n + 1 ≤ u h by omega)
                    have := hred_dot t
                    nlinarith
                · intro x hxs hx
                  set c := x h / q.2 with hc
                  set us := Gomory69.Lifting.castVec (Function.update q.1 h q.2) with hus
                  set v0 := Gomory69.Lifting.castVec t0 with hv0
                  have hv0h : v0 h = 0 := by simp [hv0, Gomory69.Lifting.castVec, ht0S h hh]
                  have husH : us h = q.2 := by simp [hus, Gomory69.Lifting.castVec]
                  have ht0' := hold t0 ⟨ht0S, ht0sum, ht0ne⟩
                  set y := x - c • (us - v0) with hy
                  have hyh : y h = 0 := by
                    simp only [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, husH, hv0h, hc]
                    field_simp; ring
                  have hys : ∀ g, g ∉ S → y g = 0 := by
                    intro g hg
                    rcases eq_or_ne g h with rfl | hgh
                    · exact hyh
                    · have hgi : g ∉ insert h S := by simp [hgh, hg]
                      simp only [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hus, hv0,
                        Gomory69.Lifting.castVec, Function.update_of_ne hgh, hqS g hg, ht0S g hg, hxs g hgi]
                      simp
                  have hyd : p ⬝ᵥ y = π₀ := by
                    have e1 : Function.update p h (r q) ⬝ᵥ y = π₀ := by
                      rw [hy, dotProduct_sub, dotProduct_smul, dotProduct_sub, hx, hustar_t, ht0'.2, ht0tight]
                      simp
                    rw [hdot', hyh] at e1; simpa using e1
                  have hyS := hspan y hys hyd
                  have hyS' : y ∈ affineSpan ℝ (Gomory69.Lifting.castVec ''
                      {t | t ∈ TS (insert h S) ∧ Function.update p h (r q) ⬝ᵥ Gomory69.Lifting.castVec t = π₀}) := by
                    refine affineSpan_mono ℝ ?_ hyS
                    rintro _ ⟨t, ⟨htT, htt⟩, rfl⟩
                    exact ⟨t, ⟨(hold t htT).1, by rw [(hold t htT).2, htt]⟩, rfl⟩
                  have hxeq : x = c • (us -ᵥ v0) +ᵥ y := by
                    simp only [hy, vsub_eq_sub, vadd_eq_add]; abel
                  rw [hxeq]
                  refine AffineSubspace.vadd_mem_of_mem_direction ?_ hyS'
                  rw [direction_affineSpan]
                  refine Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ ?_ ?_)
                  · exact ⟨_, ⟨hustar, hustar_t⟩, rfl⟩
                  · exact ⟨_, ⟨ht0'.1, by rw [ht0'.2, ht0tight]⟩, rfl⟩

              let S0 : Finset (Gomory69.Lifting.Plus G) := Finset.univ.filter (fun g => (g : G) ∈ N)
              let πE : Gomory69.Lifting.Plus G → ℝ := zeroExtend N π
              have hπE_e : ∀ a : N, πE (e a) = π a := by intro a; simp [πE, zeroExtend, e]
              have hπE_off : ∀ g : Gomory69.Lifting.Plus G, (g : G) ∉ N → πE g = 0 := by
                intro g hg; simp [πE, zeroExtend, hg]
              have hdotE : ∀ y : Gomory69.Lifting.Plus G → ℝ,
                  πE ⬝ᵥ y = Gomory69.MasterFaces.dot π (fun a => y (e a)) := by
                intro y
                simp only [dotProduct, Gomory69.MasterFaces.dot]
                rw [hsumR]
                · simp only [hπE_e]
                · intro g hg; simp [hπE_off g hg]
              have hind : (∃ p, FS S0 p ∧ ∀ g ∈ S0, p g = πE g) →
                  ∃ p, FS Finset.univ p ∧ ∀ g ∈ S0, p g = πE g := by
                intro hstart
                have key : ∀ S : Finset (Gomory69.Lifting.Plus G), ∃ p, FS (S0 ∪ S) p ∧ ∀ g ∈ S0, p g = πE g := by
                  intro S
                  induction S using Finset.induction_on with
                  | empty => rw [Finset.union_empty]; exact hstart
                  | insert a S ha ih =>
                    obtain ⟨p, hp, hagree⟩ := ih
                    by_cases haS : a ∈ S0 ∪ S
                    · refine ⟨p, ?_, hagree⟩
                      have : S0 ∪ insert a S = S0 ∪ S := by
                        ext x; simp only [Finset.mem_union, Finset.mem_insert]
                        constructor
                        · rintro (h | rfl | h)
                          · exact Or.inl h
                          · simpa using haS
                          · exact Or.inr h
                        · rintro (h | h)
                          · exact Or.inl h
                          · exact Or.inr (Or.inr h)
                      rw [this]; exact hp
                    · obtain ⟨α, hα⟩ := step _ p a hp haS
                      refine ⟨Function.update p a α, ?_, ?_⟩
                      · have : S0 ∪ insert a S = insert a (S0 ∪ S) := Finset.union_insert _ _ _
                        rw [this]; exact hα
                      · intro g hg
                        rw [Function.update_of_ne]
                        · exact hagree g hg
                        · rintro rfl; exact haS (Finset.mem_union_left _ hg)
                obtain ⟨p, hp, hag⟩ := key Finset.univ
                rw [Finset.union_eq_right.2 (Finset.subset_univ _)] at hp
                exact ⟨p, hp, hag⟩
              have hconclude : (∃ p, FS Finset.univ p ∧ ∀ g ∈ S0, p g = πE g) →
                  ∃ π' : Gomory69.Lifting.Plus G → ℝ,
                      Gomory69.Lifting.IsFace G g₀ π' π₀ ∧
                      ∀ g : N, Gomory69.Lifting.ext π' (g : G) = π g := by
                rintro ⟨p, hp, hag⟩
                refine ⟨p, hfinal p hp, ?_⟩
                intro a
                have hmem : e a ∈ S0 := by simp [S0, e]
                have := hag _ hmem
                rw [hπE_e] at this
                show (if hg : (a : G) = 0 then 0 else p ⟨a, hg⟩) = π a
                rw [dif_neg (show ¬ ((a : G) = 0) from (e a).2)]
                exact this
              by_cases hg0 : g₀ = 0
              · have hn2 : n ≠ 2 := by
                  rcases hcase with h | h
                  · exact absurd hg0 h
                  · exact h
                subst hg0
                obtain ⟨hπne, hFv, hFs⟩ := hF
                have hdd : ∀ x : N → ℝ, Gomory69.MasterFaces.dot π x = π ⬝ᵥ x := fun _ => rfl
                obtain ⟨a, ha⟩ := Function.ne_iff.1 hπne
                replace ha : π a ≠ 0 := ha
                have hneT : (Gomory69.MasterFaces.tightSolutions N 0 π π₀).Nonempty := by
                  have hx : Pi.single a (π₀ / π a) ∈ (affineSpan ℝ (Gomory69.MasterFaces.tightSolutions N 0 π π₀) :
                      Set (N → ℝ)) := by
                    rw [hFs]; show Gomory69.MasterFaces.dot π _ = π₀
                    rw [hdd, dotProduct_single]; field_simp
                  exact (affineSpan_nonempty (k := ℝ)).1 ⟨_, hx⟩
                obtain ⟨_, t0, ht0, rfl, ht0d⟩ := hneT
                have hsingleN : ∀ (b : N) (k : ℕ), ∑ c : N, (Pi.single b k : N → ℕ) c • (c : G) = k • (b : G) := by
                  intro b k
                  rw [Finset.sum_eq_single b]
                  · simp
                  · intro c _ hc; simp [hc]
                  · simp
                have hπnn : ∀ b, 0 ≤ π b := by
                  intro b
                  have := hFv (t0 + Pi.single b n) (by
                    show ∑ c : N, (t0 + Pi.single b n : N → ℕ) c • (c : G) = 0
                    simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib, hsingleN, hng, add_zero]
                    exact ht0)
                  have hcs : Gomory69.MasterFaces.castSolution (t0 + Pi.single b n) =
                      Gomory69.MasterFaces.castSolution t0 + Pi.single b (n : ℝ) := by
                    funext c; simp only [Gomory69.MasterFaces.castSolution, Pi.add_apply, Pi.single_apply]
                    split_ifs <;> simp
                  rw [hcs, hdd, dotProduct_add, dotProduct_single, ← hdd, ht0d] at this
                  have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
                  nlinarith
                have hdnn : ∀ t : N → ℕ, 0 ≤ Gomory69.MasterFaces.dot π (Gomory69.MasterFaces.castSolution t) := by
                  intro t
                  apply Finset.sum_nonneg; intro b _
                  exact mul_nonneg (hπnn b) (Nat.cast_nonneg _)
                have hπ0 : π₀ = 0 := by
                  have h1 := hFv 0 (by show ∑ c : N, (0 : N → ℕ) c • (c : G) = 0; simp)
                  have h2 : Gomory69.MasterFaces.dot π (Gomory69.MasterFaces.castSolution (0 : N → ℕ)) = 0 := by
                    simp [Gomory69.MasterFaces.dot, Gomory69.MasterFaces.castSolution]
                  have h3 := hdnn t0
                  linarith
                subst hπ0
                have hapos : 0 < π a := lt_of_le_of_ne (hπnn a) (Ne.symm ha)
                have hother : ∀ b, b ≠ a → π b = 0 := by
                  intro b hb
                  by_contra hπb
                  have hx : (Pi.single a (π b) - Pi.single b (π a)) ∈
                      (affineSpan ℝ (Gomory69.MasterFaces.tightSolutions N 0 π 0) : Set (N → ℝ)) := by
                    rw [hFs]; show Gomory69.MasterFaces.dot π _ = 0
                    rw [hdd, dotProduct_sub, dotProduct_single, dotProduct_single]; ring
                  have hzero : ∀ w ∈ (affineSpan ℝ (Gomory69.MasterFaces.tightSolutions N 0 π 0) : Set (N → ℝ)),
                      w a = 0 := by
                    intro w hw
                    refine affineSpan_induction hw ?_ ?_
                    · rintro _ ⟨t, -, rfl, htd⟩
                      have hnn : ∀ c ∈ Finset.univ, 0 ≤ π c * Gomory69.MasterFaces.castSolution t c :=
                        fun c _ => mul_nonneg (hπnn c) (Nat.cast_nonneg _)
                      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 htd a (Finset.mem_univ _)
                      rcases mul_eq_zero.1 this with h | h
                      · exact absurd h ha
                      · exact h
                    · intro c u v w hu hv hw
                      simp [hu, hv, hw]
                  have := hzero _ hx
                  simp [Pi.single_apply, Ne.symm hb] at this
                  exact hπb this
                have hπEnn : ∀ g, 0 ≤ πE g := by
                  intro g
                  by_cases hg : (g : G) ∈ N
                  · simp only [πE, zeroExtend, dif_pos hg]; exact hπnn _
                  · rw [hπE_off g hg]
                have hπEz : ∀ g, g ≠ e a → πE g = 0 := by
                  intro g hg
                  by_cases hgN : (g : G) ∈ N
                  · simp only [πE, zeroExtend, dif_pos hgN]
                    apply hother
                    intro h'; apply hg; apply Subtype.ext; simp [e, ← h']
                  · exact hπE_off g hgN
                have hdotEa : ∀ x : Gomory69.Lifting.Plus G → ℝ, πE ⬝ᵥ x = π a * x (e a) := by
                  intro x
                  simp only [dotProduct]
                  rw [Finset.sum_eq_single (e a)]
                  · rw [hπE_e]
                  · intro g _ hg; rw [hπEz g hg, zero_mul]
                  · simp
                obtain ⟨h0, hh0⟩ : ∃ h0 : Gomory69.Lifting.Plus G, h0 ≠ e a := by
                  by_contra hcon
                  push Not at hcon
                  have hne0 : (0 : G) ≠ (a : G) := fun h => hN (h ▸ a.2)
                  have hsub : (Finset.univ : Finset G) ⊆ {0, (a : G)} := by
                    intro g _
                    by_cases hg : g = 0
                    · simp [hg]
                    · have := congrArg Subtype.val (hcon ⟨g, hg⟩)
                      simp [e] at this
                      simp [this]
                  have h1 := Finset.card_le_card hsub
                  have h2 : ({0, (a : G)} : Finset G).card = 2 := Finset.card_pair hne0
                  have h3 := Finset.card_le_univ ({0, (a : G)} : Finset G)
                  rw [Finset.card_univ] at h1
                  omega
                have htight : ∀ (h : Gomory69.Lifting.Plus G) (k : ℕ), h ≠ e a → 1 ≤ k →
                    Pi.single h ((k * n : ℕ) : ℝ) ∈ Gomory69.Lifting.castVec ''
                      {t | t ∈ TS Finset.univ ∧ πE ⬝ᵥ Gomory69.Lifting.castVec t = 0} := by
                  intro h k hh hk
                  refine ⟨Pi.single h (k * n), ⟨⟨fun g hg => absurd (Finset.mem_univ g) hg, ?_, ?_⟩, ?_⟩,
                    hcv_single _ _⟩
                  · rw [hsingle, ← hmod, Nat.mul_mod_left, zero_smul]
                  · intro h0'
                    have := congrFun h0' h
                    simp at this
                    omega
                  · rw [hcv_single, hdotEa, Pi.single_apply, if_neg (Ne.symm hh)]; ring
                apply hconclude
                refine ⟨πE, ?_, fun _ _ => rfl⟩
                refine ⟨fun g hg => absurd (Finset.mem_univ g) hg, ⟨e a, by rw [hπE_e]; exact ha⟩, ?_, ?_⟩
                · intro t _
                  apply Finset.sum_nonneg; intro g _
                  exact mul_nonneg (hπEnn g) (Nat.cast_nonneg _)
                · intro x _ hx
                  rw [hdotEa] at hx
                  have hxa : x (e a) = 0 := by
                    rcases mul_eq_zero.1 hx with h | h
                    · exact absurd h ha
                    · exact h
                  set A := affineSpan ℝ (Gomory69.Lifting.castVec ''
                      {t | t ∈ TS Finset.univ ∧ πE ⬝ᵥ Gomory69.Lifting.castVec t = 0}) with hA
                  have hp1 := subset_affineSpan ℝ _ (htight h0 1 hh0 le_rfl)
                  have hp2 := subset_affineSpan ℝ _ (htight h0 2 hh0 (by norm_num))
                  have h0A : (0 : Gomory69.Lifting.Plus G → ℝ) ∈ A := by
                    have := AffineSubspace.vadd_mem_of_mem_direction
                      (Submodule.smul_mem _ (-1 : ℝ) (AffineSubspace.vsub_mem_direction hp2 hp1)) hp1
                    convert this using 1
                    funext g
                    simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
                      Pi.single_apply, smul_eq_mul, Pi.zero_apply]
                    split_ifs <;> push_cast <;> ring
                  have hx_eq : x = (∑ h ∈ Finset.univ.erase (e a),
                      (x h / n) • (Pi.single h (((1 * n : ℕ) : ℝ)) -ᵥ (0 : Gomory69.Lifting.Plus G → ℝ))) +ᵥ
                      (0 : Gomory69.Lifting.Plus G → ℝ) := by
                    funext g
                    simp only [vsub_eq_sub, vadd_eq_add, sub_zero, add_zero, Finset.sum_apply, Pi.smul_apply,
                      Pi.single_apply, smul_eq_mul, mul_ite, mul_zero]
                    rw [Finset.sum_ite_eq]
                    by_cases hg : g = e a
                    · subst hg; simp [hxa]
                    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
                      simp [hg] <;> field_simp
                  rw [hx_eq]
                  refine AffineSubspace.vadd_mem_of_mem_direction ?_ h0A
                  refine Submodule.sum_mem _ (fun h hh => Submodule.smul_mem _ _
                    (AffineSubspace.vsub_mem_direction ?_ h0A))
                  exact subset_affineSpan ℝ _ (htight h 1 (Finset.ne_of_mem_erase hh) le_rfl)
              · apply hconclude
                apply hind
                refine ⟨πE, ?_, fun _ _ => rfl⟩
                obtain ⟨hπne, hFv, hFs⟩ := hF
                refine ⟨?_, ?_, ?_, ?_⟩
                · intro g hg
                  apply hπE_off
                  simpa [S0] using hg
                · obtain ⟨a, ha⟩ := Function.ne_iff.1 hπne
                  exact ⟨e a, by rw [hπE_e]; exact ha⟩
                · intro t ht
                  obtain ⟨hts, htsum, -⟩ := ht
                  rw [hdotE]
                  refine hFv (fun a => t (e a)) ?_
                  show ∑ a : N, t (e a) • (a : G) = g₀
                  rw [← htsum]
                  symm
                  refine hsum (fun g => t g • (g : G)) ?_
                  intro g hg
                  rw [hts g (by simpa [S0] using hg), zero_smul]
                · intro x hxs hx
                  have hxN : ∀ g : Gomory69.Lifting.Plus G, (g : G) ∉ N → x g = 0 := by
                    intro g hg; exact hxs g (by simpa [S0] using hg)
                  have hy : (fun a => x (e a)) ∈ (affineSpan ℝ (Gomory69.MasterFaces.tightSolutions N g₀ π π₀) :
                      Set (N → ℝ)) := by
                    rw [hFs]; rw [hdotE] at hx; exact hx
                  let Z : (N → ℝ) →ₗ[ℝ] (Gomory69.Lifting.Plus G → ℝ) :=
                    { toFun := zeroExtend N
                      map_add' := by
                        intro a b; funext g; simp only [zeroExtend, Pi.add_apply]; split_ifs <;> simp
                      map_smul' := by
                        intro c a; funext g; simp only [zeroExtend, Pi.smul_apply, RingHom.id_apply]
                        split_ifs <;> simp }
                  have hZx : zeroExtend N (fun a => x (e a)) = x := by
                    funext g
                    by_cases hg : (g : G) ∈ N
                    · simp [zeroExtend, hg, e]
                    · simp [zeroExtend, hg, hxN g hg]
                  have hmap : x ∈ (affineSpan ℝ (Gomory69.MasterFaces.tightSolutions N g₀ π π₀)).map
                      Z.toAffineMap := ⟨_, hy, hZx⟩
                  rw [AffineSubspace.map_span] at hmap
                  refine affineSpan_mono ℝ ?_ hmap
                  rintro _ ⟨w, ⟨s, hs, rfl, hsd⟩, rfl⟩
                  let X : Gomory69.Lifting.Plus G → ℕ := fun g => if h : (g : G) ∈ N then s ⟨g, h⟩ else 0
                  have hXe : ∀ a, X (e a) = s a := by intro a; simp [X, e]
                  have hXoff : ∀ g : Gomory69.Lifting.Plus G, (g : G) ∉ N → X g = 0 := by
                    intro g hg; simp [X, hg]
                  have hXsum : ∑ g, X g • (g : G) = g₀ := by
                    rw [hsum (fun g => X g • (g : G)) (fun g hg => by rw [hXoff g hg, zero_smul])]
                    simp only [hXe]; exact hs
                  refine ⟨X, ⟨⟨fun g hg => hXoff g (by simpa [S0] using hg), hXsum, ?_⟩, ?_⟩, ?_⟩
                  · intro h0; apply hg0; rw [← hXsum, h0]; simp
                  · rw [hdotE]
                    convert hsd using 2
                    funext a; simp [Gomory69.Lifting.castVec, Gomory69.MasterFaces.castSolution, hXe]
                  · funext g
                    show (X g : ℝ) = zeroExtend N _ g
                    by_cases hg : (g : G) ∈ N
                    · simp [zeroExtend, hg, X, Gomory69.MasterFaces.castSolution]
                    · simp [zeroExtend, hg, X]
            exact ⟨h1, h24.1, h24.2.1, h24.2.2, h5⟩
