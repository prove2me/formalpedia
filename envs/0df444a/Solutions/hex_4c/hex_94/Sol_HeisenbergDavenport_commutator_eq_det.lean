-- Prove2me | solution 1 for HeisenbergDavenport.commutator_eq_det
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:04:47.838896+00:00
-- url     : https://prove2.me/submissions/c3a8683d-b9ce-45e0-8f07-26beda8ce24d

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (k : Nat) (u v : HElem) :
    HEqMod k (hmul k (hmul k (hinv u) (hinv v)) (hmul k u v)) ⟨0, 0, det2 u v⟩ := by
  obtain ⟨ux, uy, ua⟩ := u
  obtain ⟨vx, vy, va⟩ := v
  unfold HEqMod hmod
  simp only [hmul, hinv, det2, HElem.mk.injEq]
  refine ⟨by congr 1; omega, by congr 1; omega, ?_⟩
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  exact ⟨ux * vy - uy * vx, by unfold inv2 pInt; grind⟩
