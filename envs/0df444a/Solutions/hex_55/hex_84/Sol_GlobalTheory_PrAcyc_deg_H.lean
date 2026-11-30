-- Prove2me | solution 1 for GlobalTheory.PrAcyc.deg_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:27:33.633535+00:00
-- url     : https://prove2.me/submissions/0a413e42-4c8a-44f1-9b35-7ceb875dc290

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_19.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardSimplexFacePairsAcyclicPositiveDegree
import Theorems.hex_b5.hex_8a.Thm_GlobalTheory_PrAcyc_hz_deg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.PrAcyc
namespace GlobalTheory.PrAcyc
theorem _root_.solution {N k : ℕ} (c : Pr N →₀ ℤ) (hc : Pr.Deg (k + 1) c) : Pr.Deg (k + 2) (H N c) := by
  intro z hz'
  rw [H, Finsupp.linearCombination_apply] at hz'
  obtain ⟨w, hw, hzw⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hz')
  have := hz_deg w z (Finsupp.support_smul hzw)
  rw [this, hc w hw]
end GlobalTheory.PrAcyc
