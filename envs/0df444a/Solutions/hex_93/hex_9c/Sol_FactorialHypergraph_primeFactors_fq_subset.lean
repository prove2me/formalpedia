-- Prove2me | solution 1 for FactorialHypergraph.primeFactors_fq_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:32:50.097149+00:00
-- url     : https://prove2.me/submissions/b12ec233-f14e-4db5-9514-7aac82763d8f

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Theorems.hex_67.hex_77.Thm_FactorialHypergraph_mem_primesLE
import Theorems.hex_98.hex_3f.Thm_FactorialHypergraph_mem_smoothSet

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {N i : ℕ} (hi : i ∈ smoothSet N) :
    (fq i).primeFactors ⊆ primesLE N := by
  classical
  intro q hq
  have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hdvd : q ∣ fq i := Nat.dvd_of_mem_primeFactors hq
  obtain ⟨⟨-, hiN⟩, -, hsm⟩ := mem_smoothSet.mp hi
  exact mem_primesLE.mpr ⟨le_trans (hsm q hq' hdvd) hiN, hq'⟩
end FactorialHypergraph
