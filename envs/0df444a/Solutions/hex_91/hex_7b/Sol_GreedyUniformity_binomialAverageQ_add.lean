-- Prove2me | solution 1 for GreedyUniformity.binomialAverageQ_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:14:30.157469+00:00
-- url     : https://prove2.me/submissions/e6a096a9-b7be-4ce7-bda1-42dee475ba27

module
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    (k : ℕ) (f g : ℕ → ℚ) :
    binomialAverageQ k (fun j => f j + g j) =
      binomialAverageQ k f + binomialAverageQ k g := by
  unfold binomialAverageQ
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  ring
end GreedyUniformity
