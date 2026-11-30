-- Prove2me | solution 1 for FactorialHypergraph.vonMangoldt_sum_div_tendsto_one_of_wienerIkehara
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:40:08.775661+00:00
-- url     : https://prove2.me/submissions/85ccc032-5853-4100-bf74-d5e68c9c97cf

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper

set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev
namespace FactorialHypergraph
theorem _root_.solution (hWI : WienerIkeharaTheorem) :
    Tendsto (fun x : ℝ => (∑ n ∈ Finset.range ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) / x)
      atTop (nhds 1) := by
  have hres : (fun n : ℕ => ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) n)
      = fun n : ℕ => ArithmeticFunction.vonMangoldt n := by
    funext n
    simp [ArithmeticFunction.vonMangoldt.residueClass,
      Subsingleton.elim ((n : ZMod 1)) (0 : ZMod 1)]
  refine hWI (fun n => ArithmeticFunction.vonMangoldt n) 1
    (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (0 : ZMod 1))
    (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
    (fun s hs => ArithmeticFunction.LSeriesSummable_vonMangoldt hs) ?_
    (ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux _)
  have h := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux
    (q := 1) (a := (0 : ZMod 1)) (isUnit_of_subsingleton _)
  intro s hs
  simpa [hres] using h hs
end FactorialHypergraph
