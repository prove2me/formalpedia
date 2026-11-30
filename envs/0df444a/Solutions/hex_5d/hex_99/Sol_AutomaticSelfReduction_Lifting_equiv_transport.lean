-- Prove2me | solution 1 for AutomaticSelfReduction.Lifting.equiv_transport
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:22:18.372178+00:00
-- url     : https://prove2.me/submissions/09c1f5ef-76f0-40a3-ad36-a64ca82a9783

import Definitions.hex_b3.hex_49.Def_AutomaticSelfReduction_Lifting_Local
open MeasureTheory
namespace SWPAux2
open AutomaticSelfReduction.Lifting
theorem multisetDist_map {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β)
    (hf : Function.Injective f) (C D : Multiset α) :
    multisetDist (C.map f) (D.map f) = multisetDist C D := by
  unfold multisetDist
  congr 1
  rw [← Multiset.map_add, Multiset.toFinset_map, Finset.sum_image (fun x _ y _ h => hf h)]
  apply Finset.sum_congr rfl
  intro x _
  rw [Multiset.count_map_eq_count' f _ hf, Multiset.count_map_eq_count' f _ hf]
theorem distToSet_map {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (𝒞₁ : Set (Multiset α)) (𝒞₂ : Set (Multiset β))
    (h : ∀ C : Multiset α, C ∈ 𝒞₁ ↔ C.map e ∈ 𝒞₂) (C : Multiset β) :
    distToSet (C.map e.symm) 𝒞₁ = distToSet C 𝒞₂ := by
  unfold distToSet
  congr 1
  ext k
  simp only [Set.mem_image]
  constructor
  · rintro ⟨C₁, h1, rfl⟩
    refine ⟨C₁.map e, (h C₁).1 h1, ?_⟩
    rw [← multisetDist_map e e.injective, Multiset.map_map]
    simp
  · rintro ⟨C₂, h2, rfl⟩
    refine ⟨C₂.map e.symm, (h _).2 (by simpa [Multiset.map_map] using h2), ?_⟩
    rw [← multisetDist_map e e.injective, Multiset.map_map, Multiset.map_map]
    simp
end SWPAux2
open AutomaticSelfReduction.Lifting SWPAux2 in
theorem solution {S : Type} [MeasurableSpace S] (μ : Measure S) {L₁ L₂ : Type}
    [DecidableEq L₁] [DecidableEq L₂] {Δ δ T : ℕ} {P₁ : Problem L₁ Δ δ} {P₂ : Problem L₂ Δ δ}
    (e : Problem.Equiv P₁ P₂) (A : Algorithm S L₂ Δ δ T) :
    ∃ A' : Algorithm S L₁ Δ δ T, (A.WhiteValid P₂ → A'.WhiteValid P₁) ∧
      ∀ {n : ℕ} (G : Instance n Δ δ), expError P₁ μ A' G = expError P₂ μ A G := by
  let A' : Algorithm S L₁ Δ δ T :=
    { rule := fun s x i => e.toEquiv.symm (A.rule s x i)
      measurable_rule := by
        intro i ℓ
        have : {x : S × State Δ δ T | e.toEquiv.symm (A.rule x.1 x.2 i) = ℓ} =
            {x : S × State Δ δ T | A.rule x.1 x.2 i = e.toEquiv ℓ} := by
          ext x; exact Equiv.symm_apply_eq _
        rw [this]; exact A.measurable_rule i (e.toEquiv ℓ) }
  refine ⟨A', ?_, ?_⟩
  · intro hv s x
    rw [e.CW_iff]
    show Multiset.map e.toEquiv (Finset.univ.val.map fun i => e.toEquiv.symm (A.rule s x i)) ∈ P₂.CW
    rw [Multiset.map_map]
    simpa [Function.comp_def] using hv s x
  · intro n G
    unfold expError
    apply lintegral_congr
    intro ω
    have hw : whiteError P₁ G (output A' G ω) = whiteError P₂ G (output A G ω) := by
      unfold whiteError
      apply Finset.sum_congr rfl
      intro w _
      have : whiteConf G (output A' G ω) w = (whiteConf G (output A G ω) w).map e.toEquiv.symm := by
        unfold whiteConf; rw [Multiset.map_map]; rfl
      rw [this]; exact distToSet_map e.toEquiv _ _ e.CW_iff _
    have hb : blackError P₁ G (output A' G ω) = blackError P₂ G (output A G ω) := by
      unfold blackError
      apply Finset.sum_congr rfl
      intro b _
      have : blackConf G (output A' G ω) b = (blackConf G (output A G ω) b).map e.toEquiv.symm := by
        unfold blackConf; rw [Multiset.map_map]; rfl
      rw [this]; exact distToSet_map e.toEquiv _ _ e.CB_iff _
    rw [hw, hb]
