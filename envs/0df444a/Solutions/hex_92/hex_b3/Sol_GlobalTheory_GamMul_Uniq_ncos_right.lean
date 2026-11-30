-- Prove2me | solution 1 for GlobalTheory.GamMul.Uniq.ncos_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:04:24.695882+00:00
-- url     : https://prove2.me/submissions/684d1490-d939-4394-9984-f89961723b15

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_05.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantIntegralUnipotentCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.Uniq
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace GlobalTheory.GamMul.Uniq
theorem _root_.solution {N P : Subgroup G} {q g : G} (hq : q ∈ P) : g * q ∈ ncos N P ↔ g ∈ ncos N P := by
  constructor
  · rintro ⟨v, hv, c, hc, e⟩
    refine ⟨v, hv, c * q⁻¹, P.mul_mem hc (P.inv_mem hq), ?_⟩
    calc g = g * q * q⁻¹ := by group
      _ = v * c * q⁻¹ := by rw [e]
      _ = v * (c * q⁻¹) := by group
  · rintro ⟨v, hv, c, hc, rfl⟩
    exact ⟨v, hv, c * q, P.mul_mem hc hq, by group⟩
end GlobalTheory.GamMul.Uniq
