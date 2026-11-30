-- Prove2me | solution 1 for GlobalTheory.T.standardSimplexFacePairs_acyclic_positive_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:59:18.797204+00:00
-- url     : https://prove2.me/submissions/a18aba03-f0c7-4aa7-80c0-c524cddaecfb

import Mathlib
import Definitions.hex_19.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardSimplexFacePairsAcyclicPositiveDegree
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_a1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardSimplexFacePairsAcyclicPositiveDegreeStatement
import Theorems.hex_a7.hex_6d.Thm_GlobalTheory_PrAcyc_pr_acyclic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ N k (c : Pr N →₀ ℤ), Pr.Deg (k + 1) c → Pr.d N c = 0 → ∃ e, Pr.Deg (k + 2) e ∧ Pr.d N e = c := by
  first | (exact @GlobalTheory.PrAcyc.pr_acyclic) | (exact GlobalTheory.PrAcyc.pr_acyclic) | (intros; apply GlobalTheory.PrAcyc.pr_acyclic  <;> assumption)
end _root_.GlobalTheory.T
