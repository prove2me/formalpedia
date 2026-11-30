-- Prove2me | solution 1 for FactorialHypergraph.chi5_congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:56:27.886796+00:00
-- url     : https://prove2.me/submissions/11b36fb1-9a53-4e25-8b4f-e49b9b69381e

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m n : ℕ} (h : m % 5 = n % 5) : chi5 m = chi5 n := by
  simp only [chi5, h]
end FactorialHypergraph
