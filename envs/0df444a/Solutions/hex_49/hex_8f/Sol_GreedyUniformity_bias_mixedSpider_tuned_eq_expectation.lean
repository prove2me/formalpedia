-- Prove2me | solution 1 for GreedyUniformity.bias_mixedSpider_tuned_eq_expectation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:21:03.308389+00:00
-- url     : https://prove2.me/submissions/04e3f078-dd18-41aa-9e48-4581aa0a6e94

module
public import Definitions.hex_33.hex_b1.Def_GreedyUniformity_MixedSpiderProbability
public import Definitions.hex_a1.hex_aa.Def_GreedyUniformity_MixedSpiderBias
public import Theorems.hex_6e.hex_44.Thm_GreedyUniformity_bias_mixedSpider_eq_formulaBias
public import Theorems.hex_bb.hex_45.Thm_GreedyUniformity_mixedSpiderFormulaBias_tuned_eq_expectation
public import Theorems.hex_f7.hex_9d.Thm_GreedyUniformity_mixedSpiderTunedL_pos


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    {k : ℕ} (hk : 0 < k) :
    bias (mixedSpider k (mixedSpiderTunedL k)) =
      mixedSpiderTunedExpectation k := by
  rw [bias_mixedSpider_eq_formulaBias (mixedSpiderTunedL_pos k)]
  exact mixedSpiderFormulaBias_tuned_eq_expectation hk
end GreedyUniformity
