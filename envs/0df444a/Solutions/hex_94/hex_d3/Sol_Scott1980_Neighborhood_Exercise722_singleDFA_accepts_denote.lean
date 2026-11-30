-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise722.singleDFA_accepts_denote
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:40:58.601168+00:00
-- url     : https://prove2.me/submissions/9bdbd4fe-7066-4b06-b4de-859a47ddff29

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Option
import Definitions.hex_41.hex_65.Def_Scott1980_Neighborhood_Exercise722DFA
import Theorems.hex_2b.hex_2b.Thm_Scott1980_Neighborhood_Exercise722_singleDFA_accepts
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution (σ : List Bool) : (singleDFA σ).accepts = denote (.single σ) := by
  rw [singleDFA_accepts]; exact (denote_single σ).symm
end Scott1980.Neighborhood.Exercise722
