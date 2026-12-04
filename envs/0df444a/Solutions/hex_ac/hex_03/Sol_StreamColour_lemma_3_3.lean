-- Prove2me | solution 1 for StreamColour.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T22:19:19.282318+00:00
-- url     : https://prove2.me/submissions/857f4771-4918-48e2-83fb-c107d49fd5ea

import Mathlib
import Definitions.hex_85.hex_12.Def_StreamColour_Certificate

open StreamColour

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (q : ℕ) (R : Finset V)
    (Q : V → Finset (Fin q)) (T : V → V → Bool) (E' : Finset (Sym2 V))
    (hT : ∀ u v, u ≠ v → (u ∈ R ∨ v ∈ R) → (T u v = true ↔ G.Adj u v))
    (hE' : ∀ e ∈ E', e ∈ G.edgeSet)
    (hret : ∀ u v, G.Adj u v → u ∉ R → v ∉ R → (Q u ∩ Q v).Nonempty → s(u, v) ∈ E')
    (φ : V → Fin q) (hφ : ∀ v, v ∉ R → φ v ∈ Q v) :
    check T E' R φ = true ↔ ∀ u v, G.Adj u v → φ u ≠ φ v := by
  unfold check
  rw [decide_eq_true_iff]
  constructor
  · intro hc u v hadj heq
    have h := hc u v hadj.ne heq
    split_ifs at h with hR
    · have h2 := (hT u v hadj.ne hR).2 hadj
      rw [h2] at h; exact Bool.noConfusion h
    · push_neg at hR
      obtain ⟨hu, hv⟩ := hR
      apply h
      apply hret u v hadj hu hv
      refine ⟨φ u, Finset.mem_inter.mpr ⟨hφ u hu, ?_⟩⟩
      rw [heq]; exact hφ v hv
  · intro hp u v huv heq
    split_ifs with hR
    · cases hTuv : T u v
      · rfl
      · exact absurd heq (hp u v ((hT u v huv hR).1 hTuv))
    · intro hmem
      exact hp u v ((SimpleGraph.mem_edgeSet G).mp (hE' _ hmem)) heq
