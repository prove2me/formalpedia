-- Prove2me | solution 1 for FactorialHypergraph.Tset_exists_Ico
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:39:08.991132+00:00
-- url     : https://prove2.me/submissions/8bce5f4a-0e03-459e-bcb1-7f0a32d124dc

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Theorems.hex_5a.hex_35.Thm_FactorialHypergraph_Tset_eq_Ico

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (L m a : ℕ) (hm : 0 < m) :
    ∃ t₀ t₁ : ℕ, Tset L m a = Finset.Ico t₀ t₁ :=
  ⟨_, _, Tset_eq_Ico L m a hm⟩
end FactorialHypergraph
