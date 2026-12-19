-- Prove2me | solution 1 for AxiomaticProportionality.corollary_14_characterizes_pjr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T14:03:19.099307+00:00
-- url     : https://prove2.me/submissions/ad6fe0c4-eedd-4bc6-9e91-45c88ef45ee2

import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_a2.hex_d5.Def_AxiomaticProportionality_NaturalWitnesses

import Theorems.hex_0e.hex_2f.Thm_AxiomaticProportionality_lemma_9_witness_based_axioms
import Theorems.hex_28.hex_cf.Thm_AxiomaticProportionality_theorem_2_refines_pjr_plus
import Theorems.hex_a7.hex_7c.Thm_AxiomaticProportionality_theorem_13_witness_coarsens_pjr_plus

open AxiomaticProportionality

theorem solution (f : ProportionalityNotion) (w : WitnessFn)
    (hf : LowerQuotaExtension f) (hm : Monotonicity f) (hc : CohesivenessBased f w)
    (hp : MergeProofness f w) : ∀ I : Instance, f I = PJRPlus I := by
  have hw := lemma_9_witness_based_axioms f w hc.1
  have hq : LowerQuota f := by
    intro I hI
    exact (hf I hI).subset
  have left := theorem_2_refines_pjr_plus.1 f hw.1 hm (hw.2 hc) hq
  have right := theorem_13_witness_coarsens_pjr_plus f w hf hc hp
  intro I
  exact Set.Subset.antisymm (left I) (right I)
