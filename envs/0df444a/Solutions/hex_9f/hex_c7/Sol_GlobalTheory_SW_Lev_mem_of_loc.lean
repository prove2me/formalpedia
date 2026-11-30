-- Prove2me | solution 1 for GlobalTheory.SW.Lev.mem_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:23:28.564057+00:00
-- url     : https://prove2.me/submissions/f8a90807-16be-4b9e-8aba-60a33c9535eb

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
theorem _root_.solution {L N : Submodule O M} {v : M} (hv : v ∈ L) (hN : 𝔞 • L ≤ N)
    (h : v ∈ loc 𝔞 N) : v ∈ N := by
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨a, m, hm, e⟩ := cop_iff.1 hs
  rw [← one_smul O v, ← e, add_smul, mul_smul]
  exact add_mem (N.smul_mem _ h) (hN (Submodule.smul_mem_smul hm hv))
end GlobalTheory.SW.Lev
