-- Prove2me | solution 1 for GlobalTheory.EisRuleProof.card_emb
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:38:29.679561+00:00
-- url     : https://prove2.me/submissions/0f2d63dc-746e-4fd0-9986-91bdb246586b

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution (F : Type) [Field F] [NumberField F] [IsTotallyReal F] : Fintype.card (F →+* ℝ) = Module.finrank ℚ F := by
  classical
  rw [IsTotallyReal.finrank, ← NumberField.InfinitePlace.card_real_embeddings (K := F)]
  refine Fintype.card_congr (Equiv.symm (Equiv.ofBijective
    (fun φ : {φ : F →+* ℂ // ComplexEmbedding.IsReal φ} => φ.2.embedding) ⟨?_, ?_⟩))
  · intro a b h
    apply Subtype.ext
    ext x
    have := congrArg (fun g : F →+* ℝ => (g x : ℂ)) h
    simpa [ComplexEmbedding.IsReal.coe_embedding_apply] using this
  · intro g
    have hr : ComplexEmbedding.IsReal ((Complex.ofRealHom).comp g) := by
      ext1 x; simp [ComplexEmbedding.conjugate]
    refine ⟨⟨_, hr⟩, ?_⟩
    ext x
    apply Complex.ofReal_injective
    simp [ComplexEmbedding.IsReal.coe_embedding_apply]
