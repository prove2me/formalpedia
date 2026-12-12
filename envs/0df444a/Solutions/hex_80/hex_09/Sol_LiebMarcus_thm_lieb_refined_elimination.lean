-- Prove2me | solution 1 for LiebMarcus.thm_lieb_refined_elimination
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:41:32.702069+00:00
-- url     : https://prove2.me/submissions/c667ccbf-13e9-4a7c-b175-5c566a7c5b9f

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (D U S G Delta : Int)
    (hU : 0 ≤ U) (hB : U * G ≤ S * Delta) (hA : D ≤ Delta + G) :
    D * U ≤ (S + U) * Delta := by
  have h1 : U * D ≤ U * (Delta + G) := Int.mul_le_mul_of_nonneg_left hA hU
  rw [Int.mul_add] at h1
  have h2 : (S + U) * Delta = S * Delta + U * Delta := Int.add_mul S U Delta
  have h3 : U * D = D * U := Int.mul_comm U D
  omega
