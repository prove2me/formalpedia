-- Prove2me | solution 1 for MultiwayGap2325.Main.finite_reindexing
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T03:05:44.708432+00:00
-- url     : https://prove2.me/submissions/f247bcd0-85ba-43d7-a531-1721d6fb91a4

import Definitions.hex_ac.hex_b0.Def_MultiwayGap2325_Main_FiniteGap
open MultiwayGap2325.Main

theorem solution {V : Type*} [Fintype V] {k : ℕ}
    (I : MultiwayCut.Instance V k) :
    let e := Fintype.equivFin V
    let J := reindex I e
    (∀ c : V → Fin k,
      MultiwayCut.IsFeasibleLabeling J (c ∘ e.symm) ↔
        MultiwayCut.IsFeasibleLabeling I c) ∧
    (∀ x : V → Fin k → ℝ,
      MultiwayCut.IsFeasibleEmbedding J (x ∘ e.symm) ↔
        MultiwayCut.IsFeasibleEmbedding I x) ∧
    (∀ c : V → Fin k,
      MultiwayCut.cutWeight J (c ∘ e.symm) = MultiwayCut.cutWeight I c) ∧
    (∀ x : V → Fin k → ℝ,
      MultiwayCut.relaxValue J (x ∘ e.symm) = MultiwayCut.relaxValue I x) ∧
    integralOpt J = integralOpt I ∧ fractionalOpt J = fractionalOpt I ∧
      instanceGap J = instanceGap I := by
  intro e J
  have hinj : Function.Injective (fun a : V × V => (e a.1, e a.2)) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e.injective h.1) (e.injective h.2)
  have h1 : ∀ c : V → Fin k, MultiwayCut.IsFeasibleLabeling J (c ∘ e.symm) ↔
      MultiwayCut.IsFeasibleLabeling I c := by
    intro c
    simp [MultiwayCut.IsFeasibleLabeling, J, reindex]
  have h2 : ∀ x : V → Fin k → ℝ, MultiwayCut.IsFeasibleEmbedding J (x ∘ e.symm) ↔
      MultiwayCut.IsFeasibleEmbedding I x := by
    intro x
    simp only [MultiwayCut.IsFeasibleEmbedding, J, reindex, Function.comp_apply,
      Equiv.symm_apply_apply]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨fun v => by simpa using h (e v), h'⟩
    · rintro ⟨h, h'⟩; exact ⟨fun v => h _, h'⟩
  have h3 : ∀ c : V → Fin k, MultiwayCut.cutWeight J (c ∘ e.symm) = MultiwayCut.cutWeight I c := by
    intro c
    simp only [MultiwayCut.cutWeight, J, reindex, Finset.sum_filter]
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    simp
  have h4 : ∀ x : V → Fin k → ℝ, MultiwayCut.relaxValue J (x ∘ e.symm) = MultiwayCut.relaxValue I x := by
    intro x
    simp only [MultiwayCut.relaxValue, J, reindex]
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    simp
  have h5 : integralValues J = integralValues I := by
    ext r
    simp only [integralValues, Set.mem_setOf_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨c ∘ e, ?_, ?_⟩
      · rw [← h1]; simpa [Function.comp_def] using hc
      · rw [← h3]; simp [Function.comp_def]
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c ∘ e.symm, (h1 c).2 hc, (h3 c).symm⟩
  have h6 : fractionalValues J = fractionalValues I := by
    ext r
    simp only [fractionalValues, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x ∘ e, ?_, ?_⟩
      · rw [← h2]; simpa [Function.comp_def] using hx
      · rw [← h4]; simp [Function.comp_def]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x ∘ e.symm, (h2 x).2 hx, (h4 x).symm⟩
  have h7 : integralOpt J = integralOpt I := by simp only [integralOpt, h5]
  have h8 : fractionalOpt J = fractionalOpt I := by simp only [fractionalOpt, h6]
  exact ⟨h1, h2, h3, h4, h7, h8, by simp only [instanceGap, h7, h8]⟩
