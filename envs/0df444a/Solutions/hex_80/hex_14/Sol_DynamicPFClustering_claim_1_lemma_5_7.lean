-- Prove2me | solution 1 for DynamicPFClustering.claim_1_lemma_5_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:40:07.291852+00:00
-- url     : https://prove2.me/submissions/c4e00e28-bc97-4bef-9eee-cc7280037da9

import Definitions.hex_30.hex_17.Def_DynamicPFClustering_Model

set_option autoImplicit false

open DynamicPFClustering in
theorem solution {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]
    (P : Problem Agent X) (N N' : Population Agent) (C : CenterSet X)
    (alpha : ℝ) (h : ℕ) (hsub : N' ⊆ N)
    (hpf : P.SatisfiesPF N C 1 alpha h) :
    P.SatisfiesPF N' C 1 alpha h :=
  ⟨hpf.1, hpf.2.1, fun S hS => hpf.2.2 S (hS.trans hsub)⟩
