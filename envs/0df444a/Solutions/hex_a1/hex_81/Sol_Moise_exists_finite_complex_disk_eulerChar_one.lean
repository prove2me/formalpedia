-- Prove2me | solution 1 for Moise.exists_finite_complex_disk_eulerChar_one
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T15:30:24.726232+00:00
-- url     : https://prove2.me/submissions/983b970c-1bc5-400c-8a5d-619853de7146

import Mathlib
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_2e.hex_d8.Def_Moise_Surfaces
set_option autoImplicit false
open Moise
namespace P1
abbrev E := EuclideanSpace ℝ (Fin 2)

def mkS (V : Finset E) (hV : AffineIndependent ℝ (fun v : V => (v : E))) (s : Finset E)
    (hs : s ⊆ V) (hne : s.Nonempty) : Simplex 2 :=
  ⟨s, hne, by
    have := AffineIndependent.mono (k := ℝ) (s := (s : Set E)) (t := (V : Set E)) hV (by exact_mod_cast hs)
    exact this⟩

def K (V : Finset E) (hV : AffineIndependent ℝ (fun v : V => (v : E))) : EuclideanComplex 2 where
  simplices := {σ | σ.vertices ⊆ V}
  locallyFinite := by
    have hfin : {σ : Simplex 2 | σ.vertices ⊆ V}.Finite := by
      refine Set.Finite.of_injOn (f := Simplex.vertices) (t := (V.powerset : Set (Finset E))) ?_ ?_ V.powerset.finite_toSet
      · intro σ hσ; simpa using hσ
      · intro a _ b _ h
        cases a; cases b; simp at h; subst h; rfl
    haveI : Finite {σ : Simplex 2 | σ.vertices ⊆ V} := hfin.to_subtype
    exact locallyFinite_of_finite _
  face_closed := fun {σ τ} hσ hτ => hτ.trans hσ
  inter_face := by
    intro σ₁ σ₂ h₁ h₂ hne
    have hi := hV.convexHull_inter (t₁ := σ₁.vertices) (t₂ := σ₂.vertices) h₁ h₂
    have hne' : (σ₁.vertices ∩ σ₂.vertices).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have : (σ₁.carrier ∩ σ₂.carrier) = ∅ := by
        unfold Simplex.carrier
        rw [← hi, ← Finset.coe_inter, h]; simp
      rw [this] at hne; simp at hne
    refine ⟨mkS V hV _ (Finset.inter_subset_left.trans h₁) hne', Finset.inter_subset_left.trans h₁, Finset.inter_subset_left, Finset.inter_subset_right, ?_⟩
    unfold Simplex.carrier mkS
    simpa using hi

theorem K_finite (V) (hV) : (K V hV).IsFinite := by
  unfold EuclideanComplex.IsFinite K
  refine Set.Finite.of_injOn (f := Simplex.vertices) (t := (V.powerset : Set (Finset E))) ?_ ?_ V.powerset.finite_toSet
  · intro σ hσ; simpa using hσ
  · intro a _ b _ h
    cases a; cases b; simp at h; subst h; rfl

theorem K_poly (V : Finset E) (hV) (hne : V.Nonempty) : (K V hV).polyhedron = convexHull ℝ (V : Set E) := by
  apply Set.Subset.antisymm
  · intro x hx
    simp only [EuclideanComplex.polyhedron, Set.mem_iUnion] at hx
    obtain ⟨σ, hσ, hx⟩ := hx
    exact convexHull_mono (by exact_mod_cast hσ) hx
  · intro x hx
    simp only [EuclideanComplex.polyhedron, Set.mem_iUnion]
    exact ⟨mkS V hV V subset_rfl hne, show V ⊆ V from subset_rfl, hx⟩

theorem K_euler (V : Finset E) (hV) (hV3 : V.card = 3) : eulerChar (K V hV) = 1 := by
  have inj : Function.Injective (Simplex.vertices : Simplex 2 → Finset E) := by
    intro a b h; cases a; cases b; simp at h; subst h; rfl
  have key : ∀ d, ({σ ∈ (K V hV).simplices | σ.dim = d}.ncard) = (V.powersetCard (d+1)).card := by
    intro d
    have : Simplex.vertices '' {σ ∈ (K V hV).simplices | σ.dim = d} = ↑(V.powersetCard (d+1)) := by
      ext s
      simp only [K, Set.mem_image, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_powersetCard, Simplex.dim]
      constructor
      · rintro ⟨σ, ⟨h1, h2⟩, rfl⟩
        have := σ.nonempty.card_pos
        exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩
        have hne : s.Nonempty := by rw [← Finset.card_pos]; omega
        exact ⟨mkS V hV s h1 hne, ⟨h1, by simp [mkS]; omega⟩, rfl⟩
    rw [← Set.ncard_image_of_injective _ inj, this, Set.ncard_coe_finset]
  unfold eulerChar
  simp only [key, Finset.card_powersetCard, hV3]
  simp [Finset.sum_range_succ, Nat.choose]

noncomputable def V0 : Finset E := {0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1}

theorem V0_card : V0.card = 3 := by
  have h1 : (EuclideanSpace.single (0 : Fin 2) (1:ℝ)) ≠ (EuclideanSpace.single 1 1 : E) := by
    intro h; have := congrArg (fun x : E => x 0) h; simp at this
  have h2 : (0 : E) ≠ EuclideanSpace.single 0 1 := by
    intro h; have := congrArg (fun x : E => x 0) h; simp at this
  have h3 : (0 : E) ≠ EuclideanSpace.single 1 1 := by
    intro h; have := congrArg (fun x : E => x 1) h; simp at this
  unfold V0
  rw [Finset.card_insert_of_notMem (by simp [h2, h3]), Finset.card_insert_of_notMem (by simpa using h1)]
  simp

noncomputable def p3 : Fin 3 → E := ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]

theorem p3_ai : AffineIndependent ℝ p3 := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hs
  rw [Finset.weightedVSub_eq_linear_combination _ (by simpa using hw)] at hs
  have h0 := congrArg (fun x : E => x 0) hs
  have h1 := congrArg (fun x : E => x 1) hs
  simp [p3, Fin.sum_univ_three] at h0 h1 hw
  intro i; fin_cases i <;> simp <;> linarith

theorem p3_range : Set.range p3 = (V0 : Set E) := by
  ext x; simp [p3, V0, Fin.exists_fin_succ, or_comm, or_left_comm]
  tauto

theorem V0_ai : AffineIndependent ℝ (fun v : V0 => (v : E)) := by
  have := p3_ai.range
  rw [p3_range] at this
  exact this

theorem main : ∃ L : Moise.EuclideanComplex 2, L.IsFinite ∧
      Nonempty (L.polyhedron ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      Moise.eulerChar L = 1 := by
  have hne : V0.Nonempty := by rw [← Finset.card_pos, V0_card]; norm_num
  refine ⟨K V0 V0_ai, K_finite _ _, ?_, K_euler _ _ V0_card⟩
  rw [K_poly _ _ hne]
  set T := convexHull ℝ (V0 : Set E) with hT
  have hconv : Convex ℝ T := convex_convexHull ℝ _
  have hcl : IsClosed T := (V0.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hb : Bornology.IsBounded T := (V0.finite_toSet.isCompact_convexHull ℝ).isBounded
  have hint : (interior T).Nonempty := by
    refine (interior_convexHull_nonempty_iff_affineSpan_eq_top (s := (V0 : Set E))).2 ?_
    rw [← p3_range, p3_ai.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  obtain ⟨h, -, h2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hint hb
  rw [hcl.closure_eq] at h2
  exact ⟨(h.image T).trans (Homeomorph.setCongr h2)⟩
end P1

theorem solution :
    ∃ L : Moise.EuclideanComplex 2, L.IsFinite ∧
      Nonempty (L.polyhedron ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      Moise.eulerChar L = 1 := P1.main
