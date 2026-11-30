-- Prove2me | solution 1 for GlobalTheory.SW.Lev.smul_map_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:32:28.740977+00:00
-- url     : https://prove2.me/submissions/44050f4a-750f-4bf9-9f72-f7540c4f48f7

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev
variable {O : Type} [CommRing O] {𝔞 𝔟 : Ideal O} {s t : O}
variable {M : Type} [AddCommGroup M] [Module O M]
namespace GlobalTheory.SW.Lev
theorem _root_.solution {L L' : Submodule O M} (f : M →ₗ[O] M) (h : ∀ v ∈ L, s • f v ∈ L') {v : M}
    (hv : v ∈ 𝔟 • L) : s • f v ∈ 𝔟 • L' := by
  refine Submodule.smul_induction_on hv (fun m hm x hx => ?_) fun x y hx hy => ?_
  · rw [map_smul, smul_comm]; exact Submodule.smul_mem_smul hm (h x hx)
  · rw [map_add, smul_add]; exact add_mem hx hy
end GlobalTheory.SW.Lev
