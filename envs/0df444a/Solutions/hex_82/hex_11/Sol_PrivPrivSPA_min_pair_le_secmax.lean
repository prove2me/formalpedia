-- Prove2me | solution 1 for PrivPrivSPA.min_pair_le_secmax
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:07:29.029568+00:00
-- url     : https://prove2.me/submissions/f096f87d-ced5-4506-b8b2-a936a137b929

import Definitions.hex_31.hex_c2.Def_PrivPrivSPA_Auction
open PrivPrivSPA

theorem solution {N : ℕ} (b : Fin N → ℝ) (i j : Fin N) (hij : i ≠ j) :
    min (b i) (b j) ≤ secmax b := by
  let : Nonempty (Fin N) := ⟨i⟩
  apply le_ciInf
  intro k
  have upper (l : Fin N) (hl : l ≠ k) :
      b l ≤ ⨆ x : {x : Fin N // x ≠ k}, b x :=
    le_ciSup (Finite.bddAbove_range (fun x : {x : Fin N // x ≠ k} => b x)) (⟨l, hl⟩ : {x : Fin N // x ≠ k})
  by_cases h : i = k
  · subst k
    exact (min_le_right _ _).trans (upper j hij.symm)
  · exact (min_le_left _ _).trans (upper i h)
