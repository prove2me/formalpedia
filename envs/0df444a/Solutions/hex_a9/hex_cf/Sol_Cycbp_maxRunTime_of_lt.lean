-- Prove2me | solution 1 for Cycbp.maxRunTime_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T23:08:17.690157+00:00
-- url     : https://prove2.me/submissions/93eeff5a-cb4d-407a-a596-7757831944f9

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

open Cycbp SimpleGraph

/-- On fewer than `k` vertices there is no path on `k` vertices, so every graph is stable and the
maximum running time is `0`. -/
theorem solution {k n : ℕ} (hnk : n < k) : maxRunTime k n = 0 := by
  have hstep : ∀ G : SimpleGraph (Fin n), step k G = G := by
    intro G
    ext x y
    constructor
    · rintro (h | ⟨_, p, hp, hl⟩)
      · exact h
      · have := hp.length_lt
        simp only [Fintype.card_fin] at this
        omega
    · exact fun h => Or.inl h
  unfold maxRunTime
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun G _ => ?_)
  have h0 : (0 : ℕ) ∈ {i | proc k G i = proc k G (i + 1)} := by
    simp [proc, hstep]
  exact Nat.sInf_le h0
