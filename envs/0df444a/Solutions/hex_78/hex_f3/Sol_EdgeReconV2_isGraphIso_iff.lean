-- Prove2me | solution 1 for EdgeReconV2.isGraphIso_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:26:00.897092+00:00
-- url     : https://prove2.me/submissions/8a385a80-a836-4184-9b2f-b650b7b10b83

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85
import Theorems.hex_8a.hex_f0.Thm_EdgeReconV2_isSubgraphEmb_iff

open EdgeReconV2 EdgeReconV2.Perm

theorem solution {n : Nat} (G H : SimpleGraph n) (π : Perm n) :
    IsGraphIso G H π = true ↔ ∀ u v : Fin n, G.adj u v = H.adj (π.fwd u) (π.fwd v) := by
  unfold IsGraphIso
  rw [Bool.and_eq_true, isSubgraphEmb_iff, isSubgraphEmb_iff]
  constructor
  · rintro ⟨h1, h2⟩ u v
    cases hG : G.adj u v with
    | true => exact (h1 u v hG).symm
    | false =>
      cases hH : H.adj (π.fwd u) (π.fwd v) with
      | false => rfl
      | true =>
        have hback := h2 (π.fwd u) (π.fwd v) hH
        simp only [Perm.symm, π.left_inv] at hback
        rw [hG] at hback; cases hback
  · intro h
    refine ⟨fun u v huv => by rw [← h u v]; exact huv, fun u v huv => ?_⟩
    simp only [Perm.symm]
    rw [h (π.inv u) (π.inv v), π.right_inv, π.right_inv]
    exact huv
