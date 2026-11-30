-- Prove2me | solution 1 for FactorialHypergraph.fq_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:26:45.415373+00:00
-- url     : https://prove2.me/submissions/058564ad-016e-47c1-b34e-6516ddabb72b

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {i j : ℕ} (h : i ≤ j) : fq i ≤ fq j := by
  simp only [fq]
  have : i ^ 2 ≤ j ^ 2 := Nat.pow_le_pow_left h 2
  omega
end FactorialHypergraph
