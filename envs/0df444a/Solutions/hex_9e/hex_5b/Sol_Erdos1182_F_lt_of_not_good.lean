-- Prove2me | solution 1 for Erdos1182.F_lt_of_not_good
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:57:08.545016+00:00
-- url     : https://prove2.me/submissions/ae84bc47-7c5f-487e-b8ba-765a9130c410

import Mathlib
import Definitions.hex_23.hex_7f.Def_E1182_Basic

open Finset
open Erdos1182
theorem solution {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hbad : ¬ IsTriangleGood G) : F n < G.edgeSet.ncard := by
  by_contra! hle
  have hbdd : BddAbove {q : ℕ | q ≤ n.choose 2 ∧
      ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ q → IsTriangleGood G} :=
    ⟨n.choose 2, fun _ hp => hp.1⟩
  have hne : ({q : ℕ | q ≤ n.choose 2 ∧
      ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ q → IsTriangleGood G}).Nonempty
      := by
    refine ⟨0, Nat.zero_le _, fun G' hG' he => ?_⟩
    have h1 := hG'.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at h1
    lia
  have hmem := Nat.sSup_mem hne hbdd
  exact hbad (hmem.2 G hG hle)
