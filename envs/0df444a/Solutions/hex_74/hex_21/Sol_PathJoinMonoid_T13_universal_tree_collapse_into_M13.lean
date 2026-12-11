-- Prove2me | solution 1 for PathJoinMonoid.T13_universal_tree_collapse_into_M13
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:31:26.942736+00:00
-- url     : https://prove2.me/submissions/ee1f6c60-11d8-448b-b040-622421a3aadf

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution (n_mod4 : Nat) (f0 f1 f2 f3 : Bool) :
    let s : Int := if n_mod4 % 4 == 0 || n_mod4 % 4 == 1 then 1 else -1
    let phi_mat : Mat2 :=
      if n_mod4 % 2 == 0 then
        ⟨if f0 then s else 0, 0, 0, if f3 then -s else 0⟩
      else
        ⟨0, if f1 then s else 0, if f2 then s else 0, 0⟩
    M13.contains (psi phi_mat) = true := by
  have hm : n_mod4 % 4 = 0 ∨ n_mod4 % 4 = 1 ∨ n_mod4 % 4 = 2 ∨ n_mod4 % 4 = 3 := by omega
  rcases hm with h | h | h | h
  · have h2 : n_mod4 % 2 = 0 := by omega
    dsimp only
    rw [h, h2]
    cases f0 <;> cases f3 <;> rfl
  · have h2 : n_mod4 % 2 = 1 := by omega
    dsimp only
    rw [h, h2]
    cases f1 <;> cases f2 <;> rfl
  · have h2 : n_mod4 % 2 = 0 := by omega
    dsimp only
    rw [h, h2]
    cases f0 <;> cases f3 <;> rfl
  · have h2 : n_mod4 % 2 = 1 := by omega
    dsimp only
    rw [h, h2]
    cases f1 <;> cases f2 <;> rfl
