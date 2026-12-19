-- Prove2me | solution 1 for BoundedPrimeGap.joint_admissible_diameter
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T12:52:42.975037+00:00
-- url     : https://prove2.me/submissions/031fe2e0-538c-4f9c-b196-f519275f14fe

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_78.hex_12.Def_HexagonJointPositions

open BoundedPrimeGap

private theorem ordered : StrictMono jointPositions := by
  apply Fin.strictMono_iff_lt_succ.mpr
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem hole :
    ∀ i : Fin 36, 2 ≤ i.val → ∃ r : Fin 36, r.val < i.val ∧
      ∀ j : Fin 35, jointPositions j % i.val ≠ r.val := by
  decide +kernel

theorem solution :
    IsAdmissible jointPositions ∧ diameter jointPositions = 158 := by
  refine ⟨⟨ordered, ?_⟩, ?_⟩
  · intro p hp hs
    letI : NeZero p := ⟨hp.ne_zero⟩
    have hp35 := Fintype.card_le_of_surjective _ hs
    rw [Fintype.card_fin, ZMod.card] at hp35
    obtain ⟨r, hr, h⟩ := hole ⟨p, by omega⟩ hp.two_le
    obtain ⟨j, hj⟩ := hs (r.val : ZMod p)
    have he := congrArg ZMod.val hj
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (show r.val < p from hr)] at he
    exact h j he
  · have hmax : IsGreatest (Set.range jointPositions) (jointPositions 34) := by
      refine ⟨⟨34, rfl⟩, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact ordered.monotone (show i ≤ 34 by omega)
    have hmin : IsLeast (Set.range jointPositions) (jointPositions 0) := by
      refine ⟨⟨0, rfl⟩, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact ordered.monotone (Fin.zero_le i)
    rw [diameter, hmax.csSup_eq, hmin.csInf_eq]
    rfl
