-- Prove2me | solution 1 for VHC.youngWinner_iff_certificate
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T16:59:33.308867+00:00
-- url     : https://prove2.me/submissions/3d757011-9847-4bdc-95d3-ff138bc9fb69

import Definitions.hex_dc.hex_7d.Def_VHC_Elections

open VHC

private theorem score_exists {C : Finset ℕ} {V : List (List ℕ)} {d : ℕ}
    (hd : d ∈ C) : ∃ s, IsYoungScore C V d s := by
  classical
  let feasible := fun n : ℕ =>
    ∃ U : List (List ℕ), U.Sublist V ∧ U.length = n ∧ WeakCondorcet C U d
  have hz : feasible 0 :=
    ⟨[], List.nil_sublist _, rfl, hd, fun _ _ _ => le_rfl⟩
  refine ⟨Nat.findGreatest feasible V.length,
    Nat.findGreatest_spec (Nat.zero_le _) hz, ?_⟩
  intro U hU hwin
  exact Nat.le_findGreatest hU.length_le (show feasible U.length from ⟨U, hU, rfl, hwin⟩)

theorem solution (C : Finset ℕ) (V : List (List ℕ)) (p : ℕ) :
    YoungWinner C V p ↔
      ∃ W : List (List ℕ), W.Sublist V ∧ WeakCondorcet C W p ∧
        ∀ d (U : List (List ℕ)), U.Sublist V → WeakCondorcet C U d → U.length ≤ W.length := by
  constructor
  · rintro ⟨_, s, ⟨⟨W, hW, hlen, hp⟩, _⟩, hmax⟩
    refine ⟨W, hW, hp, ?_⟩
    intro d U hU hd
    obtain ⟨t, ht⟩ := score_exists (V := V) hd.1
    exact (ht.2 U hU hd).trans ((hmax d hd.1 t ht).trans hlen.ge)
  · rintro ⟨W, hW, hp, hmax⟩
    refine ⟨hp.1, W.length, ⟨⟨W, hW, rfl, hp⟩, hmax p⟩, ?_⟩
    rintro d _ t ⟨⟨U, hU, rfl, hd⟩, _⟩
    exact hmax d U hU hd
