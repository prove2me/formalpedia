-- Prove2me | solution 1 for GlobalTheory.T.fundamental_domain_subgroup_measure_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:33:18.451222+00:00
-- url     : https://prove2.me/submissions/00028917-ef40-411b-9d3b-5222875b95c8

import Mathlib
import Definitions.hex_6d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSubgroupMeasureConst
import Mathlib
import Definitions.hex_52.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSubgroupMeasureConstStatement
import Theorems.hex_34.hex_d8.Thm_GlobalTheory_ae_measure_subgroup_slice_fundamentalDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant] (H : Subgroup G) (ν : Measure H) [SFinite ν] (Γ : Subgroup G) [Countable Γ], Γ ≤ H → (∀ γ ∈ Γ.subgroupOf H, MeasurePreserving (fun p : H => γ * p) ν ν) → ∀ 𝓓 : Set G, IsFundamentalDomain Γ 𝓓 μ → ∀ E : Set H, IsFundamentalDomain (Γ.subgroupOf H) E ν → ∀ᵐ g ∂μ, ν {p : H | (p : G) * g ∈ 𝓓} = ν E := by
  first | exact @GlobalTheory.ae_measure_subgroup_slice_fundamentalDomain | exact GlobalTheory.ae_measure_subgroup_slice_fundamentalDomain | (intros; apply GlobalTheory.ae_measure_subgroup_slice_fundamentalDomain <;> assumption)
end _root_.GlobalTheory.T
