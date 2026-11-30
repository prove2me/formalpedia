-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise516.odd_of_consec_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:56:04.926285+00:00
-- url     : https://prove2.me/submissions/e9c1b681-8a9b-4319-91df-ba89222aecc7

import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Definitions.hex_d4.hex_31.Def_Scott1980_Neighborhood_Exercise516Overlap
import Theorems.hex_8c.hex_2f.Thm_Scott1980_Neighborhood_Exercise516_tm_two_mul_ne

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood
namespace Scott1980.Neighborhood.Exercise516
theorem _root_.solution {x : ℕ} (h : tm x = tm (x + 1)) : Odd x := by
  rcases Nat.even_or_odd x with ⟨m, hm⟩ | hodd
  · exfalso; rw [hm, ← two_mul] at h; exact tm_two_mul_ne m h
  · exact hodd
end Scott1980.Neighborhood.Exercise516
