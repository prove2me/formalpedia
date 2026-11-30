-- Prove2me | solution 1 for FactorialHypergraph.rootCount_five_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:31:55.94878+00:00
-- url     : https://prove2.me/submissions/de49b007-7a90-40b4-a542-a84e0555ad00

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Theorems.hex_c1.hex_12.Thm_FactorialHypergraph_not_twentyfive_dvd_fq


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {e : ℕ} (he : 2 ≤ e) : rootCount (5 ^ e) = 0 := by
  classical
  unfold rootCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ hcon
  refine not_twentyfive_dvd_fq a (dvd_trans ?_ hcon)
  have : (25 : ℕ) = 5 ^ 2 := by norm_num
  rw [this]
  exact pow_dvd_pow 5 he
end FactorialHypergraph
