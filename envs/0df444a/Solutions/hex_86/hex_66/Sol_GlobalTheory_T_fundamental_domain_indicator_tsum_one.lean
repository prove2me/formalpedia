-- Prove2me | solution 1 for GlobalTheory.T.fundamental_domain_indicator_tsum_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:22:28.870897+00:00
-- url     : https://prove2.me/submissions/9656c0b3-d492-47c2-accd-58e7e689c5d4

import Mathlib
import Definitions.hex_8e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndicatorTsumOne
import Mathlib
import Definitions.hex_7b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndicatorTsumOneStatement
import Theorems.hex_10.hex_c3.Thm_GlobalTheory_fundamentalDomain_count_ae_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Pointwise
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G : Type} [Group G] [MeasurableSpace G] (μG : Measure G) (Q : Subgroup G) (𝓓 𝓓₀ : Set G),
    Countable Q → (∀ g : G, Measurable (g * ·)) → μG.IsMulLeftInvariant →
    IsFundamentalDomain Q 𝓓 μG → MeasurableSet 𝓓₀ → 𝓓₀ ⊆ 𝓓 → μG (𝓓 \ 𝓓₀) = 0 →
    ∀ᵐ y ∂μG, ∑' q : Q, 𝓓₀.indicator (1 : G → ENNReal) ((q : G) * y) = 1 := by
  first | exact @GlobalTheory.fundamentalDomain_count_ae_eq_one | exact GlobalTheory.fundamentalDomain_count_ae_eq_one | (intros; apply GlobalTheory.fundamentalDomain_count_ae_eq_one <;> assumption)
end _root_.GlobalTheory.T
