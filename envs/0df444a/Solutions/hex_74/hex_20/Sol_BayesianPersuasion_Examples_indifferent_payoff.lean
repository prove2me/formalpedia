-- Prove2me | solution 1 for BayesianPersuasion.Examples.indifferent_payoff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T09:08:52.149269+00:00
-- url     : https://prove2.me/submissions/cf09b567-7c64-407c-9732-94a731516c87

module
public import Definitions.hex_e4.hex_77.Def_BayesianPersuasion_Theorems
public import Definitions.hex_fb.hex_f4.Def_BayesianPersuasion_Examples
public import Theorems.hex_e4.hex_b6.Thm_BayesianPersuasion_Examples_judge_continuous
public import Theorems.hex_61.hex_fa.Thm_BayesianPersuasion_Examples_prosecutor_continuous
public import Theorems.hex_dc.hex_f1.Thm_BayesianPersuasion_Examples_indifferent_tieRule
public import Theorems.hex_c4.hex_80.Thm_BayesianPersuasion_Proof_senderPayoff_eq


set_option autoImplicit true
@[expose] public section
public section
open BayesianPersuasion BayesianPersuasion.Examples
open Set Finset
attribute [local instance] BayesianPersuasion.Examples._p2m_local_instance_545c504162_17
namespace BayesianPersuasion.Examples
theorem _root_.solution : senderPayoff judge prosecutor indifferent = 1 := by
  rw [Proof.senderPayoff_eq judge prosecutor judge_continuous prosecutor_continuous indifferent indifferent_tieRule]
  norm_num [expected, prosecutor, indifferent, bernoulli, Fin.sum_univ_two]
end BayesianPersuasion.Examples
