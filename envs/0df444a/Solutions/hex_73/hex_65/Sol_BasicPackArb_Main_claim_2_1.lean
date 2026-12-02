-- Prove2me | solution 1 for BasicPackArb.Main.claim_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:37:36.671741+00:00
-- url     : https://prove2.me/submissions/fa56f552-2c52-4dc3-8861-672077d6855c

import Mathlib.Combinatorics.Matroid.Rank.ENat
import Definitions.hex_a5.hex_fb.Def_BasicPackArb_Main_RootedDigraph

open BasicPackArb.Main

theorem solution {S : Type*} [Fintype S] (M : Matroid S) (hM : M.E = Set.univ)
    (P Q : Set S) (s : S)
    (hmod : M.eRk (P ∩ Q) + M.eRk (P ∪ Q) = M.eRk P + M.eRk Q)
    (hs : s ∈ Span M P ∩ Span M Q) :
    s ∈ Span M (P ∩ Q) := by
  change M.eRk (insert s (P ∩ Q)) = M.eRk (P ∩ Q)
  change M.eRk (insert s P) = M.eRk P ∧ M.eRk (insert s Q) = M.eRk Q at hs
  have h := M.eRk_insert_inter_add_eRk_insert_union_le (e := s) P Q
  rw [hs.1, hs.2, ← hmod] at h
  have hu := M.eRk_mono (Set.subset_insert s (P ∪ Q))
  have hi : M.eRk (insert s (P ∩ Q)) + M.eRk (P ∪ Q) ≤
      M.eRk (P ∩ Q) + M.eRk (P ∪ Q) := (add_le_add le_rfl hu).trans h
  exact le_antisymm ((ENat.add_le_add_iff_right (M.isRkFinite_set (P ∪ Q)).eRk_lt_top.ne).mp hi)
    (M.eRk_mono (Set.subset_insert s (P ∩ Q)))
