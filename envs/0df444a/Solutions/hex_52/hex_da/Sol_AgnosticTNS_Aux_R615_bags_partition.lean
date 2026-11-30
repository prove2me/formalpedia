-- Prove2me | solution 1 for AgnosticTNS.Aux.R615.bags_partition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:02:23.134132+00:00
-- url     : https://prove2.me/submissions/4e64e876-f8e0-462c-a769-5541e74d7ef6

import Mathlib
import Definitions.hex_45.hex_df.Def_AgnosticTNS_Supplement_IsEmptyBagRemoval
open AgnosticTNS AgnosticTNS.Supplement

theorem solution {n m : ℕ} (D : TreeCutDecomp n) (That : SimpleGraph (Fin m))
    (Xhat : Fin m → Finset (Fin n)) (h : IsEmptyBagRemoval D That Xhat) :
    ∑ t, (Xhat t).card = n ∧ m ≤ n := by
  obtain ⟨_, hne, hdisj, hcov, _, _⟩ := h
  have hU : Finset.univ.biUnion Xhat = Finset.univ := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]; exact hcov v
  have hsum : ∑ t, (Xhat t).card = n := by
    rw [← Finset.card_biUnion (fun s _ t _ hst => hdisj s t hst), hU, Finset.card_univ,
      Fintype.card_fin]
  refine ⟨hsum, ?_⟩
  have : ∑ _t : Fin m, 1 ≤ ∑ t, (Xhat t).card :=
    Finset.sum_le_sum fun t _ => Finset.card_pos.2 (hne t)
  simpa [hsum] using this
