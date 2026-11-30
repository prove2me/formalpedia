-- Prove2me | solution 1 for FactorialHypergraph.rootCount_le_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:54:08.818246+00:00
-- url     : https://prove2.me/submissions/7a5866b7-e1bb-4429-9d8c-77f2d17d9ac6

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Theorems.hex_de.hex_b3.Thm_FactorialHypergraph_card_le_two_of_dvd_fq_lt


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {p : ℕ} (hp : p.Prime) : rootCount p ≤ 2 := by
  classical
  refine card_le_two_of_dvd_fq_lt hp _ ?_ ?_ <;>
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      tauto
end FactorialHypergraph
