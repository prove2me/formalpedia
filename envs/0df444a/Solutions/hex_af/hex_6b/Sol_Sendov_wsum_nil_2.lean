-- Prove2me | solution 2 for Sendov.wsum_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:23:11.244364+00:00
-- url     : https://prove2.me/submissions/48520f7c-2ab1-429b-adf7-c20837bd1145

import Mathlib
import Definitions.hex_da.hex_c3.Def_Sendov_FiniteRange_Pack
import Definitions.hex_e9.hex_ce.Def_Sendov_FiniteRange_Recurrence
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
set_option autoImplicit false
open Sendov
theorem solution (L : ℤ) (i : ℕ) : wsum L i [] = [] := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold wsum; first | rfl | simp_all | ring | omega | grind | aesop)
