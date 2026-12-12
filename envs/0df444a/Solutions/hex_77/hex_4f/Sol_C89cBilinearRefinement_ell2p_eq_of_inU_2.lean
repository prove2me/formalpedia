-- Prove2me | solution 2 for C89cBilinearRefinement.ell2p_eq_of_inU
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:29:20.045627+00:00
-- url     : https://prove2.me/submissions/e500e145-0ea1-484a-a28b-e3aee06ae6d1

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution (a0 b0 : Bool) (rest : List (Bool × Bool)) (zm2 zm1 : Bool)
    (hU : inU ((a0, b0) :: rest) zm2 = true) :
    ell2p ((a0, b0) :: rest) zm2 zm1 = xor zm2 (ell2 ((a0, b0) :: rest) zm2 zm1) := by
  simp only [inU, allPairXor, Bool.and_eq_true, beq_iff_eq] at hU
  rcases hU with ⟨hpair, _⟩
  rw [← hpair]
  simp only [ell2p, ell2, xorFirsts]
  cases a0 <;> cases b0 <;> cases zm1 <;> cases xorFirsts rest <;> rfl
