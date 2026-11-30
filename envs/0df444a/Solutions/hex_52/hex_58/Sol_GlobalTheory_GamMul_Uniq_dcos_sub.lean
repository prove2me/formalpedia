-- Prove2me | solution 1 for GlobalTheory.GamMul.Uniq.dcos_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:56:13.413792+00:00
-- url     : https://prove2.me/submissions/0013d3cd-e7bc-4ae8-a0b5-2f4f29083939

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
theorem _root_.solution {N P : Subgroup G} {x y g : G} (hx : g ∈ dcos N P x) (hy : g ∈ dcos N P y) :
    dcos N P x ⊆ dcos N P y := by
  obtain ⟨u, hu, p, hp, e1⟩ := hx
  obtain ⟨v, hv, q, hq, e2⟩ := hy
  have hxe : x = u⁻¹ * v * y * q * p⁻¹ := by
    calc x = u⁻¹ * (u * x * p) * p⁻¹ := by group
      _ = u⁻¹ * (v * y * q) * p⁻¹ := by rw [← e1, e2]
      _ = u⁻¹ * v * y * q * p⁻¹ := by group
  rintro z ⟨w, hw, r, hr, rfl⟩
  refine ⟨w * u⁻¹ * v, N.mul_mem (N.mul_mem hw (N.inv_mem hu)) hv, q * p⁻¹ * r,
    P.mul_mem (P.mul_mem hq (P.inv_mem hp)) hr, ?_⟩
  rw [hxe]; group
end GlobalTheory.GamMul.Uniq
