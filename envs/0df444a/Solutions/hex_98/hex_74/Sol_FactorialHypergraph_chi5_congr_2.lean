-- Prove2me | solution 2 for FactorialHypergraph.chi5_congr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:51:37.945802+00:00
-- url     : https://prove2.me/submissions/fa9f87de-a012-4fee-8613-61708694cc98

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution {m n : ℕ} (h : m % 5 = n % 5) : chi5 m = chi5 n := by
  simp only [chi5, h]

