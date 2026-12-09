-- Prove2me | solution 1 for HKOT23.FiniteSampler.dense_finite_embedded_generators
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T11:25:55.914554+00:00
-- url     : https://prove2.me/submissions/e9dfc6ec-2eba-44e6-a4be-9d23e549f16f

import Mathlib

set_option autoImplicit false
set_option linter.all false

theorem solution {E K G : Type*} [Fintype E] [Group K] [TopologicalSpace K]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DecidableEq G]
    (R P : K) (denseKP : Dense ((Subgroup.closure ({R,P} : Set K) : Subgroup K) : Set K))
    (embed : E → K →* G) (hcont : ∀ i, Continuous (embed i))
    (hGenerate : ∀ H : Subgroup G, (∀ i x, embed i x ∈ H) → H = ⊤) :
    ∃ S : Finset G, (∀ x ∈ S, x⁻¹ ∈ S) ∧
      (∀ x ∈ S, ∃ i, x = embed i R ∨ x = embed i P ∨ x = embed i R⁻¹ ∨ x = embed i P⁻¹) ∧
      Dense ((Subgroup.closure (S : Set G) : Subgroup G) : Set G) := by
  classical
  let S := (Finset.univ : Finset E).biUnion fun i => {embed i R,embed i P,embed i R⁻¹,embed i P⁻¹}
  have inS (x : G) : x ∈ S ↔ ∃ i, x = embed i R ∨ x = embed i P ∨ x = embed i R⁻¹ ∨ x = embed i P⁻¹ := by
    simp [S]
  let T := Subgroup.closure (S : Set G)
  have visible (i : E) (x : K) (hx : x ∈ ({R,P} : Set K)) : embed i x ∈ T := by
    apply Subgroup.subset_closure
    change embed i x ∈ S
    apply (inS _).mpr
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨i,Or.inl rfl⟩
    · exact ⟨i,Or.inr (Or.inl rfl)⟩
  have H (i : E) : Set.MapsTo (embed i) (Subgroup.closure ({R,P} : Set K) : Set K) (T : Set G) := by
    have le : Subgroup.closure ({R,P} : Set K) ≤ T.comap (embed i) :=
      (Subgroup.closure_le (T.comap (embed i))).2 (visible i)
    exact fun _ hx => le hx
  have hTop : T.topologicalClosure = ⊤ := hGenerate _ (fun i x =>
    ((H i).closure (hcont i)) (denseKP x))
  refine ⟨S,?_,fun x hx => (inS x).mp hx,?_⟩
  · intro x hx
    obtain ⟨i,hx|hx|hx|hx⟩ := (inS x).mp hx
    all_goals subst x
    · exact (inS _).mpr ⟨i,Or.inr (Or.inr (Or.inl (map_inv _ _).symm))⟩
    · exact (inS _).mpr ⟨i,Or.inr (Or.inr (Or.inr (map_inv _ _).symm))⟩
    · exact (inS _).mpr ⟨i,Or.inl (by simp)⟩
    · exact (inS _).mpr ⟨i,Or.inr (Or.inl (by simp))⟩
  · intro g
    change g ∈ (T.topologicalClosure : Set G)
    rw [hTop]
    exact Subgroup.mem_top g
