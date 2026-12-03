-- Prove2me | solution 1 for WaitFreeTasks.Characterization.preimage_subcomplexes
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:02:03.507451+00:00
-- url     : https://prove2.me/submissions/049d65c4-bacc-491c-ae7c-0e5d443e174d

import Definitions.hex_12.hex_92.Def_WaitFreeTasks_Characterization_Refinement

set_option autoImplicit false

noncomputable section
attribute [local instance] Classical.propDecidable

open WaitFreeTasks.Characterization

theorem solution {n : ℕ} {VI VO : Type} (hn : 2 ≤ n) (T : Task n VI VO)
    (f : (VI → ℝ) → (VO → ℝ)) (hPL : IsPL T.I.real f)
    (hfin : FiniteToOne T.I.real T.O.real f) (hcar : IsCarried T f)
    (D : GCx (VI → ℝ)) (hD : IsSubdivOf D T.I) (hDf : IsAdapted T f D)
    (K : GCx (VI → ℝ)) (hK : Refines K D) :
    (∀ S ∈ T.O.faces, pre K.faces f S ⊆ K.faces ∧
      ∀ σ ∈ pre K.faces f S, ∀ σ' : Finset (VI → ℝ), σ'.Nonempty → σ' ⊆ σ →
        σ' ∈ pre K.faces f S) ∧
    (∀ σ' ∈ K.faces, ∃ S ∈ T.O.faces, f '' gs σ' ⊆ face S) ∧
    K.faces = T.O.faces.biUnion (pre K.faces f) := by
  classical
  have hcover : ∀ σ ∈ K.faces, ∃ S ∈ T.O.faces, f '' gs σ ⊆ face S := by
    intro σ hσ
    obtain ⟨τ, hτ, hστ⟩ := hK.1 σ hσ
    obtain ⟨S, hS, hτS⟩ := (hDf τ hτ).2
    exact ⟨S, hS, (Set.image_mono hστ).trans hτS⟩
  refine ⟨?_, hcover, ?_⟩
  · intro S hS
    constructor
    · intro σ hσ
      exact (Finset.mem_filter.mp hσ).1
    · intro σ hσ σ' hne hsub
      obtain ⟨hσK, himg⟩ := Finset.mem_filter.mp hσ
      apply Finset.mem_filter.mpr
      refine ⟨K.down_closed σ hσK σ' hne hsub, ?_⟩
      have hgs : gs σ' ⊆ gs σ := by
        apply convexHull_mono
        intro x hx
        exact hsub hx
      exact (Set.image_mono hgs).trans himg
  · ext σ
    constructor
    · intro hσ
      obtain ⟨S, hS, himg⟩ := hcover σ hσ
      apply Finset.mem_biUnion.mpr
      refine ⟨S, hS, ?_⟩
      change σ ∈ K.faces.filter (fun τ => f '' gs τ ⊆ face S)
      exact Finset.mem_filter.mpr ⟨hσ, himg⟩
    · intro hσ
      obtain ⟨S, hS, hpre⟩ := Finset.mem_biUnion.mp hσ
      exact (Finset.mem_filter.mp hpre).1
