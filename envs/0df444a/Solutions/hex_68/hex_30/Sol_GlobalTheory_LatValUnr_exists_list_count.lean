-- Prove2me | solution 1 for GlobalTheory.LatValUnr.exists_list_count
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T21:08:33.563551+00:00
-- url     : https://prove2.me/submissions/6d46aa94-0ce9-40d6-af2f-f2b0b13b95f1

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_73.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerIntegralValuationLowerBoundIffForallEmbeddiStatement
import Definitions.hex_1a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotDvdDiscrIffRamificationIdx
import Definitions.hex_fd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeValueIntegralityUnramifiedOfJetIntegralit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.LatValUnr
theorem solution {I : Type} [Fintype I] [DecidableEq I] (κ : I → ℕ) :
    ∃ u : List I, ∀ i, u.count i = κ i := by
  refine ⟨(∑ j, _root_.Multiset.replicate (κ j) j).toList, fun i => ?_⟩
  rw [← _root_.Multiset.coe_count, _root_.Multiset.coe_toList, _root_.Multiset.count_sum']
  simp [_root_.Multiset.count_replicate]
